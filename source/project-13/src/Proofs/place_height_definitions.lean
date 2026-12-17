import Mathlib

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infinite_place_sup_norm_height_and_lattice_definitions (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finite_place_sup_norm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def generator_assignment (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x

def degree_weight_finsupp (x : Fin n → K) : ℝ := Real.log (generator_assignment x) / (Module.finrank ℚ K : ℝ)

def height_with_unity_prepended (l : Fin n → K) : ℝ := degree_weight_finsupp (Fin.cons 1 l : Fin (n + 1) → K)

def sup_height_over_rows {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, height_with_unity_prepended (L r)

def product_abs_norms_finite_places (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def place_product_bound {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + sup_height_over_rows L + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
