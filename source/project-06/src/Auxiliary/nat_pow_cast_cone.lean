module
public import Auxiliary.fintype_cone_color_sum

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : indexed_function K V → ℝ} {u v w : V}

lemma nat_pow_two_cast_real_cone_color_count_2 (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by simp

end cone_color_count
