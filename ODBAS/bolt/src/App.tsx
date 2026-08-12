import { useState, useEffect } from 'react';
import { supabase, Structure, Property, StructureProperty, Example } from './lib/supabase';
import { SearchBar } from './components/SearchBar';
import { FilterPanel } from './components/FilterPanel';
import { StructureCard } from './components/StructureCard';
import { StructureModal } from './components/StructureModal';
import { Database, Loader2 } from 'lucide-react';

type StructureWithProperties = Structure & {
  structure_properties: Array<StructureProperty & { property: Property }>;
};

function App() {
  const [structures, setStructures] = useState<StructureWithProperties[]>([]);
  const [allTypes, setAllTypes] = useState<string[]>([]);
  const [allCategories, setAllCategories] = useState<string[]>([]);
  const [loading, setLoading] = useState(true);
  const [searchQuery, setSearchQuery] = useState('');
  const [selectedTypes, setSelectedTypes] = useState<string[]>([]);
  const [selectedCategories, setSelectedCategories] = useState<string[]>([]);
  const [selectedStructure, setSelectedStructure] = useState<Structure | null>(null);
  const [selectedExamples, setSelectedExamples] = useState<Example[]>([]);

  useEffect(() => {
    loadData();
  }, []);

  async function loadData() {
    try {
      const [structuresRes, propertiesRes] = await Promise.all([
        supabase
          .from('structures')
          .select(`
            *,
            structure_properties (
              *,
              property:properties (*)
            )
          `)
          .order('name'),
        supabase.from('properties').select('*'),
      ]);

      if (structuresRes.data) {
        setStructures(structuresRes.data as StructureWithProperties[]);

        const types = [...new Set(structuresRes.data.map((s) => s.type))].sort();
        setAllTypes(types);
      }

      if (propertiesRes.data) {
        const categories = [...new Set(propertiesRes.data.map((p) => p.category))].sort();
        setAllCategories(categories);
      }
    } catch (error) {
      console.error('Error loading data:', error);
    } finally {
      setLoading(false);
    }
  }

  async function handleStructureClick(structure: Structure) {
    setSelectedStructure(structure);

    const { data } = await supabase
      .from('examples')
      .select('*')
      .eq('structure_id', structure.id);

    setSelectedExamples(data || []);
  }

  function handleTypeToggle(type: string) {
    setSelectedTypes((prev) =>
      prev.includes(type) ? prev.filter((t) => t !== type) : [...prev, type]
    );
  }

  function handleCategoryToggle(category: string) {
    setSelectedCategories((prev) =>
      prev.includes(category) ? prev.filter((c) => c !== category) : [...prev, category]
    );
  }

  const filteredStructures = structures.filter((structure) => {
    const matchesSearch =
      searchQuery === '' ||
      structure.name.toLowerCase().includes(searchQuery.toLowerCase()) ||
      structure.description.toLowerCase().includes(searchQuery.toLowerCase()) ||
      structure.notation.toLowerCase().includes(searchQuery.toLowerCase());

    const matchesType =
      selectedTypes.length === 0 || selectedTypes.includes(structure.type);

    const matchesCategory =
      selectedCategories.length === 0 ||
      structure.structure_properties.some((sp) =>
        selectedCategories.includes(sp.property.category)
      );

    return matchesSearch && matchesType && matchesCategory;
  });

  if (loading) {
    return (
      <div className="min-h-screen bg-gray-50 flex items-center justify-center">
        <Loader2 className="w-8 h-8 text-gray-400 animate-spin" />
      </div>
    );
  }

  return (
    <div className="min-h-screen bg-gray-50">
      <header className="bg-white border-b border-gray-200">
        <div className="max-w-7xl mx-auto px-4 py-6">
          <div className="flex items-center space-x-3">
            <Database className="w-8 h-8 text-gray-700" />
            <div>
              <h1 className="text-2xl font-bold text-gray-900">
                Algebraic Structures Database
              </h1>
              <p className="text-sm text-gray-600">
                Explore mathematical structures and their properties
              </p>
            </div>
          </div>
        </div>
      </header>

      <main className="max-w-7xl mx-auto px-4 py-8">
        <div className="grid grid-cols-1 lg:grid-cols-4 gap-6">
          <aside className="lg:col-span-1 space-y-4">
            <div>
              <h2 className="text-sm font-semibold text-gray-700 mb-3">Search</h2>
              <SearchBar
                value={searchQuery}
                onChange={setSearchQuery}
                placeholder="Search structures..."
              />
            </div>

            <div>
              <h2 className="text-sm font-semibold text-gray-700 mb-3">Filters</h2>
              <FilterPanel
                types={allTypes}
                selectedTypes={selectedTypes}
                onTypeToggle={handleTypeToggle}
                categories={allCategories}
                selectedCategories={selectedCategories}
                onCategoryToggle={handleCategoryToggle}
              />
            </div>
          </aside>

          <div className="lg:col-span-3">
            <div className="mb-4">
              <p className="text-sm text-gray-600">
                Showing {filteredStructures.length} of {structures.length} structures
              </p>
            </div>

            {filteredStructures.length === 0 ? (
              <div className="text-center py-12">
                <p className="text-gray-500">
                  No structures found. Try adjusting your filters.
                </p>
              </div>
            ) : (
              <div className="grid grid-cols-1 md:grid-cols-2 gap-4">
                {filteredStructures.map((structure) => (
                  <StructureCard
                    key={structure.id}
                    structure={structure}
                    properties={structure.structure_properties}
                    onClick={() => handleStructureClick(structure)}
                  />
                ))}
              </div>
            )}
          </div>
        </div>
      </main>

      {selectedStructure && (
        <StructureModal
          structure={selectedStructure}
          properties={
            structures.find((s) => s.id === selectedStructure.id)?.structure_properties || []
          }
          examples={selectedExamples}
          onClose={() => {
            setSelectedStructure(null);
            setSelectedExamples([]);
          }}
        />
      )}
    </div>
  );
}

export default App;
