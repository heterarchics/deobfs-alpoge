import Mathlib

namespace bounded_height_framework.E.weak_weight_structure

def dense_subring_structure_construction : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ dense_subring_structure_construction m n

end bounded_height_framework.E.weak_weight_structure
