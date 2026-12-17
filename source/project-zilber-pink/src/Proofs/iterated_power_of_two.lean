import Mathlib

namespace bounded_height_framework.E.weak_weight_structure

def sub_fin_succ : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ sub_fin_succ m n

end bounded_height_framework.E.weak_weight_structure
