#!/usr/bin/env ruby
# Check the release metadata against the independent statements before CI builds them.
# This repository uses only theorem comparisons. Lean checks the types and proofs.
require 'json'
require 'yaml'
require 'find'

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
    permitted = dir.empty? ? (imports == ['Std']) : imports.all? { |name| name.start_with?('Mathlib.') }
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
