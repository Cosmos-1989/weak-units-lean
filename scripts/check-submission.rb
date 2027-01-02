#!/usr/bin/env ruby
# Check the release metadata against the independent statements before CI builds them.
# This repository uses only theorem comparisons. Lean checks the types and proofs.
require 'json'
require 'yaml'
require 'find'
require 'digest'

abort 'Usage: ruby scripts/check-submission.rb [main.tex]' if ARGV.size > 1
manuscript = File.expand_path(ARGV.first) unless ARGV.empty?

Dir.chdir(File.expand_path('..', __dir__))
def check(condition, message)
  abort "Submission check failed: #{message}" unless condition
end

def check_yaml(node)
  if node.mapping?
    keys = node.children.each_slice(2).map do |key, _|
      check(key.scalar? && key.value != '<<', 'Expected plain metadata keys without merges')
      key.value
    end
    check(keys.uniq == keys, 'Duplicate YAML key')
  end
  node.children&.each { |child| check_yaml(child) }
end

# The project puts the module header on the first line in all its Lean files.
sources = 0
Find.find('.') do |source|
  Find.prune if %w[.git .lake].include?(File.basename(source))
  next unless source.end_with?('.lean')
  check(!File.symlink?(source) && File.file?(source), "Expected a regular #{source}")
  File.open(source, 'r:UTF-8') do |io|
    check(io.gets&.chomp == 'module', "Expected a module header in #{source}")
    check(io.each_line.count < 10_000, "Over 10,000 lines in #{source}")
  end
  sources += 1
end
check(sources > 0, 'No Lean sources found')
puts "Checked #{sources} Lean headers and line counts."

def check_project(dir, solution)
  file = "#{dir}formalization.yaml"
  check(!File.symlink?(file) && File.file?(file), "Expected a regular #{file}")
  raw = File.read(file, encoding: 'UTF-8')
  check(raw.valid_encoding? && raw.bytesize <= 256 * 1024, "Invalid UTF-8 or oversized #{file}")
  docs = YAML.parse_stream(raw)
  check(docs.children.size == 1 && docs.children.first.root&.mapping?, 'Expected one YAML mapping')
  check_yaml(docs)
  data = YAML.safe_load(raw)
  project = data.fetch('project')
  { 'name' => 300, 'description' => 10_000 }.each do |key, limit|
    value = project.fetch(key)
    check(value.is_a?(String) && !value.strip.empty? && value.size <= limit,
          "project.#{key} must contain 1 to #{limit} characters")
  end
  puts "#{file}: project description #{project['description'].size} characters. Metadata: #{raw.bytesize} bytes."

  paths = ["#{dir}comparator.json"] + Dir["#{dir}comparator/*.json"].sort
  listed = data.fetch('alignment').fetch('statements').map do |entry|
    [entry.fetch('comparator_config'), entry.fetch('lean')]
  end
  selected = []
  larger = []
  paths.each do |path|
    cfg = JSON.parse(File.read(path))
    check(cfg.keys.sort == %w[challenge_module permitted_axioms solution_module theorem_names],
          "Unexpected fields in #{path}")
    check(cfg['solution_module'] == solution, "Unexpected proof module in #{path}")
    check(cfg['permitted_axioms'].sort == %w[Classical.choice Quot.sound propext],
          "Unexpected axiom list in #{path}")
    check(!cfg['theorem_names'].empty?, "No theorems in #{path}")
    cfg['theorem_names'].each { |name| selected << [path, name] }
    mod = cfg.fetch('challenge_module')
    check(/\A[A-Za-z0-9_]*Challenge\z/.match?(mod), "Invalid statement module in #{path}")
    unless dir.empty?
      [solution, mod].each do |name|
        top = name.split('.').first
        check(!File.directory?(top) && !File.exist?("#{top}.lean"),
              "Module #{name} would be shadowed by the parent package")
      end
    end
    source = "#{dir}#{mod}.lean"
    check(!File.symlink?(source) && File.file?(source), "Expected a regular #{source}")
    text = File.read(source, encoding: 'UTF-8')
    holes = text.scan(/\bby\s+sorry\b/).size
    check(holes == cfg['theorem_names'].size && text.scan(/\bsorry\b/).size == holes,
          "Unexpected number of statement holes in #{source}")
    imports = text.scan(/^(?:public )?import (.+)$/).flatten
    permitted = dir.empty? ? (imports == ['Std']) : imports.all? { |name| name == 'Std' || name.start_with?('Mathlib.') }
    check(!imports.empty? && permitted, "Unexpected imports in #{source}")
    lines = text.each_line.count
    bytes = text.bytesize
    check(text.valid_encoding? && lines <= 1000 && bytes <= 100 * 1024,
          "Invalid UTF-8 or oversized #{source} (#{lines} lines, #{bytes} bytes)")
    larger << "#{source}: #{lines} lines, #{bytes} bytes" if lines > 300 || bytes > 32 * 1024
  end
  check(selected.uniq.size == selected.size, 'Duplicate theorem selection in a configuration')
  check(listed.sort == selected.sort, "Metadata and Comparator selections differ in #{file}")
  check(Dir["#{dir}*Challenge.lean"].sort == paths.map { |path|
    "#{dir}#{JSON.parse(File.read(path)).fetch('challenge_module')}.lean"
  }.sort, "Mismatch between statement files and configurations in #{file}")
  check(File.file?("#{dir}#{solution.tr('.', '/')}.lean"), "Missing solution module #{solution}")
  puts "Checked #{paths.size} configurations and #{selected.size} theorem selections."
  unless larger.empty?
    puts "Above the suggested source size (#{larger.size} files):"
    puts larger
  end
end

check_project('', 'Solution')
check_project('Geometry/', 'QuasicategorySolution')

# The comparison table also accounts for the two remarks that share the theorem counter.
def numbered_rows(path)
  File.readlines(path, encoding: 'UTF-8').select { |r| r.start_with?('| ') }.drop(2).map do |row|
    parts = row.chomp.split(' | ')
    check(parts.size == 4 && parts.all? { |s| !s.strip.empty? }, "Malformed row in #{path}")
    parts.first.delete_prefix('| ')
  end
end

expected = numbered_rows('RESULTS.md')
check(expected.size == 37 && expected.uniq == expected, 'Expected the 37 main entries')
expected.insert(expected.index('Lemma 5.2') + 1, 'Remark 5.3')
expected.insert(expected.index('Lemma 9.2') + 1, 'Remark 9.3')
check(numbered_rows('SEMANTICS.md') == expected, 'Semantic comparison differs in numbering or order')
links = File.read('SEMANTICS.md', encoding: 'UTF-8').scan(/\]\(([^)]+)\)/).flatten
links.each do |path|
  next if path.start_with?('https://')
  check(!path.start_with?('/') && !path.include?('..') && File.file?(path), "Broken comparison link #{path}")
end
puts "Checked #{expected.size} entries and #{links.size} links in the semantic comparison."

# Match the source anchors to the actual declarations for each paper number.
check(numbered_rows('PAPER.md') == expected, 'Statement index differs in numbering or order')
source_labels = []
selections = {}
Dir['{,Geometry/}comparator{,/*}.json'].each do |file|
  config = JSON.parse(File.read(file))
  prefix = file.start_with?('Geometry/') ? 'Geometry/' : ''
  key = "#{prefix}#{config['challenge_module']}.lean"
  selections[key] = config['theorem_names'].map { |name| name.split('.').last }
end
File.readlines('PAPER.md', encoding: 'UTF-8').select { |r| r.start_with?('| ') }.drop(2).each do |row|
  label, pair, _, scope = row.chomp.split(' | ')
  tex_label = pair[/\A`([a-z]+:[A-Za-z0-9_-]+)` · /, 1]
  check(tex_label && !source_labels.include?(tex_label), "Missing or repeated source label for #{label}")
  source_labels << tex_label
  number = label.split.last.tr('.', '_')
  anchors = pair.scan(/\[([a-z0-9_]+)\]\((Geometry\/Geometry\/[A-Za-z]+\.lean)#L(\d+)\)/)
  check(anchors.size == 2, "Two source anchors required for #{label}")
  %w[item check].each_with_index do |prefix, i|
    name, path, line = anchors[i]
    check(name == "#{prefix}_#{number}" && line.to_i > 0 && File.file?(path), "Wrong anchor for #{label}")
    start = (i == 0 ? "def #{name} : Prop :=" : "theorem #{name} : item_#{number} :=")
    actual = File.readlines(path, encoding: 'UTF-8')[line.to_i - 1]
    check(actual && actual.start_with?(start), "Stale #{name} anchor in #{path}")
  end
  refs = scope.scan(/\[([A-Za-z0-9_]+)\]\(([^)]+)\)/)
  check(!refs.empty?, "No independent comparison linked for #{label}")
  refs.each do |short, path|
    check(selections.fetch(path, []).include?(short), "Missing comparison selection for #{label}")
  end
end
puts "Checked #{expected.size} pairs of statement and proof anchors and their comparison selections."

# Version 1 numbers all seven kinds of statements with the theorem counter,
# reset by each numbered section. This parser is specific to that TeX source.
if manuscript
  tex = File.read(manuscript, encoding: 'UTF-8').gsub("\r\n", "\n")
  entries = []
  tex.split(/^\s*\\section\{/).drop(1).each_with_index do |section, k|
    pattern = /\\begin\{(theorem|lemma|proposition|corollary|definition|example|remark)\}(.*?)\\end\{\1\}/m
    section.scan(pattern).each_with_index do |(kind, body), j|
      entries << ["#{kind.capitalize} #{k+1}.#{j+1}", body[/\\label\{([^}]+)\}/, 1]]
    end
  end
  check(entries == expected.zip(source_labels), 'TeX numbering or labels differ from PAPER.md')
  check(Digest::SHA256.hexdigest(tex) == 'ddd936bb03d5766595870a947235e8d0fd443ee66d6e95f8465ac9e3cbd03e2e',
        'The TeX content differs from the v1 source used to state the propositions')
  puts "Checked the v1 manuscript digest and all #{entries.size} TeX labels."
end
