import { X } from 'lucide-react';
import { Structure, Property, StructureProperty, Example } from '../lib/supabase';

interface StructureModalProps {
  structure: Structure;
  properties: Array<StructureProperty & { property: Property }>;
  examples: Example[];
  onClose: () => void;
}

export function StructureModal({ structure, properties, examples, onClose }: StructureModalProps) {
  const groupedProperties = properties.reduce((acc, sp) => {
    if (!acc[sp.property.category]) {
      acc[sp.property.category] = [];
    }
    acc[sp.property.category].push(sp);
    return acc;
  }, {} as Record<string, Array<StructureProperty & { property: Property }>>);

  return (
    <div
      className="fixed inset-0 bg-black bg-opacity-50 flex items-center justify-center p-4 z-50"
      onClick={onClose}
    >
      <div
        className="bg-white rounded-lg max-w-3xl w-full max-h-[90vh] overflow-auto shadow-xl"
        onClick={(e) => e.stopPropagation()}
      >
        <div className="sticky top-0 bg-white border-b border-gray-200 px-6 py-4 flex items-center justify-between">
          <div>
            <h2 className="text-2xl font-bold text-gray-900">{structure.name}</h2>
            <span className="text-sm text-gray-600 capitalize">{structure.type}</span>
          </div>
          <button
            onClick={onClose}
            className="text-gray-400 hover:text-gray-600 transition-colors"
          >
            <X className="w-6 h-6" />
          </button>
        </div>

        <div className="px-6 py-4 space-y-6">
          {structure.notation && (
            <div>
              <h3 className="text-sm font-semibold text-gray-700 mb-2">Notation</h3>
              <div className="font-mono text-gray-900 bg-gray-50 px-3 py-2 rounded border border-gray-200">
                {structure.notation}
              </div>
            </div>
          )}

          {structure.structure_order !== null && (
            <div>
              <h3 className="text-sm font-semibold text-gray-700 mb-2">Order</h3>
              <div className="text-gray-900">{structure.structure_order}</div>
            </div>
          )}

          {structure.description && (
            <div>
              <h3 className="text-sm font-semibold text-gray-700 mb-2">Description</h3>
              <p className="text-gray-700 leading-relaxed">{structure.description}</p>
            </div>
          )}

          {properties.length > 0 && (
            <div>
              <h3 className="text-sm font-semibold text-gray-700 mb-3">Properties</h3>
              <div className="space-y-4">
                {Object.entries(groupedProperties).map(([category, props]) => (
                  <div key={category}>
                    <h4 className="text-xs font-medium text-gray-500 uppercase mb-2">
                      {category}
                    </h4>
                    <div className="space-y-2">
                      {props.map((sp) => (
                        <div
                          key={sp.id}
                          className="flex items-start space-x-2 text-sm"
                        >
                          <span
                            className={`flex-shrink-0 w-5 h-5 rounded-full flex items-center justify-center ${
                              sp.value
                                ? 'bg-green-100 text-green-700'
                                : 'bg-red-100 text-red-700'
                            }`}
                          >
                            {sp.value ? '✓' : '✗'}
                          </span>
                          <div className="flex-1">
                            <span className="font-medium text-gray-900">
                              {sp.property.name}
                            </span>
                            {sp.property.description && (
                              <p className="text-gray-600 text-xs mt-1">
                                {sp.property.description}
                              </p>
                            )}
                            {sp.notes && (
                              <p className="text-gray-500 text-xs mt-1 italic">{sp.notes}</p>
                            )}
                          </div>
                        </div>
                      ))}
                    </div>
                  </div>
                ))}
              </div>
            </div>
          )}

          {examples.length > 0 && (
            <div>
              <h3 className="text-sm font-semibold text-gray-700 mb-3">Examples</h3>
              <div className="space-y-3">
                {examples.map((example) => (
                  <div
                    key={example.id}
                    className="border border-gray-200 rounded-md p-3 bg-gray-50"
                  >
                    <h4 className="font-medium text-gray-900">{example.name}</h4>
                    {example.notation && (
                      <div className="font-mono text-sm text-gray-700 mt-1">
                        {example.notation}
                      </div>
                    )}
                    {example.description && (
                      <p className="text-sm text-gray-600 mt-2">{example.description}</p>
                    )}
                  </div>
                ))}
              </div>
            </div>
          )}
        </div>
      </div>
    </div>
  );
}
