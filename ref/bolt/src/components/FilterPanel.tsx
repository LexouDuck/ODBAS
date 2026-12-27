import { useState } from 'react';
import { ChevronDown, ChevronUp } from 'lucide-react';

interface FilterPanelProps {
  types: string[];
  selectedTypes: string[];
  onTypeToggle: (type: string) => void;
  categories: string[];
  selectedCategories: string[];
  onCategoryToggle: (category: string) => void;
}

export function FilterPanel({
  types,
  selectedTypes,
  onTypeToggle,
  categories,
  selectedCategories,
  onCategoryToggle,
}: FilterPanelProps) {
  const [showTypes, setShowTypes] = useState(true);
  const [showCategories, setShowCategories] = useState(true);

  return (
    <div className="space-y-4">
      <div className="border border-gray-200 rounded-md bg-white">
        <button
          onClick={() => setShowTypes(!showTypes)}
          className="w-full px-4 py-3 flex items-center justify-between text-left font-medium text-gray-700 hover:bg-gray-50"
        >
          Structure Types
          {showTypes ? <ChevronUp className="w-5 h-5" /> : <ChevronDown className="w-5 h-5" />}
        </button>
        {showTypes && (
          <div className="px-4 pb-3 space-y-2">
            {types.map((type) => (
              <label key={type} className="flex items-center space-x-2 cursor-pointer">
                <input
                  type="checkbox"
                  checked={selectedTypes.includes(type)}
                  onChange={() => onTypeToggle(type)}
                  className="rounded border-gray-300 text-gray-600 focus:ring-gray-400"
                />
                <span className="text-sm text-gray-700 capitalize">{type}</span>
              </label>
            ))}
          </div>
        )}
      </div>

      <div className="border border-gray-200 rounded-md bg-white">
        <button
          onClick={() => setShowCategories(!showCategories)}
          className="w-full px-4 py-3 flex items-center justify-between text-left font-medium text-gray-700 hover:bg-gray-50"
        >
          Property Categories
          {showCategories ? <ChevronUp className="w-5 h-5" /> : <ChevronDown className="w-5 h-5" />}
        </button>
        {showCategories && (
          <div className="px-4 pb-3 space-y-2">
            {categories.map((category) => (
              <label key={category} className="flex items-center space-x-2 cursor-pointer">
                <input
                  type="checkbox"
                  checked={selectedCategories.includes(category)}
                  onChange={() => onCategoryToggle(category)}
                  className="rounded border-gray-300 text-gray-600 focus:ring-gray-400"
                />
                <span className="text-sm text-gray-700 capitalize">{category}</span>
              </label>
            ))}
          </div>
        )}
      </div>
    </div>
  );
}
