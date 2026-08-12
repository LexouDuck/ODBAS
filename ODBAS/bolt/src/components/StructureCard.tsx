import { Structure, Property, StructureProperty } from '../lib/supabase';

interface StructureCardProps {
  structure: Structure;
  properties: Array<StructureProperty & { property: Property }>;
  onClick: () => void;
}

export function StructureCard({ structure, properties, onClick }: StructureCardProps) {
  const trueProperties = properties.filter((sp) => sp.value);

  return (
    <button
      onClick={onClick}
      className="w-full text-left p-4 border border-gray-200 rounded-md hover:border-gray-400 hover:shadow-md transition-all bg-white"
    >
      <div className="space-y-2">
        <div className="flex items-start justify-between">
          <h3 className="text-lg font-semibold text-gray-900">{structure.name}</h3>
          <span className="text-xs px-2 py-1 bg-gray-100 text-gray-700 rounded capitalize">
            {structure.type}
          </span>
        </div>

        {structure.notation && (
          <div className="text-sm font-mono text-gray-600">{structure.notation}</div>
        )}

        {structure.structure_order !== null && (
          <div className="text-sm text-gray-600">Order: {structure.structure_order}</div>
        )}

        {structure.description && (
          <p className="text-sm text-gray-600 line-clamp-2">{structure.description}</p>
        )}

        {trueProperties.length > 0 && (
          <div className="flex flex-wrap gap-1 pt-2">
            {trueProperties.slice(0, 5).map((sp) => (
              <span
                key={sp.id}
                className="text-xs px-2 py-1 bg-gray-50 text-gray-600 rounded border border-gray-200"
              >
                {sp.property.name}
              </span>
            ))}
            {trueProperties.length > 5 && (
              <span className="text-xs px-2 py-1 text-gray-500">
                +{trueProperties.length - 5} more
              </span>
            )}
          </div>
        )}
      </div>
    </button>
  );
}
