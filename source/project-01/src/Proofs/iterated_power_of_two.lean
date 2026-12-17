import Mathlib

namespace bounded_height_framework_2.E.weak_weight_structure

def is_scalar_tower_map : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ is_scalar_tower_map m n

end bounded_height_framework_2.E.weak_weight_structure
