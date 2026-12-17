module
public import Proofs.schmidt_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def log_height_single_element {K : Type} [Field K] [NumberField K] (a : K) : ℝ := height_with_unity_prepended ![a]

def log_height_triple {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := normalized_place_height ![1, u, w]

def normalized_log_height_height_and_lattice_definitions_3 {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def sup_over_range (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def height_normalization_conjecture : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    log_height_single_element a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    degree_weight_finsupp x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def height_subadditivity_conjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    log_height_single_element (a * b) ≤ log_height_single_element a + log_height_single_element b ∧
      log_height_single_element (a + b) ≤ log_height_single_element a + log_height_single_element b + Real.log 2

def height_power_multiplicativity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), log_height_single_element (a ^ i) = |(i : ℝ)| * log_height_single_element a

def height_ratio_bound_height_and_lattice_definitions_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    log_height_single_element (x i / x j) ≤ degree_weight_finsupp x

def height_weaker_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → normalized_log_height_height_and_lattice_definitions_3 a ≤ 2 * log_height_single_element a

def height_properties_bundle_height_and_lattice_definitions : Prop := height_subadditivity_conjecture ∧ height_power_multiplicativity ∧ height_ratio_bound_height_and_lattice_definitions_3 ∧ height_weaker_bound

def height_prop1_from_main : Prop := height_normalization_conjecture → height_subadditivity_conjecture
def height_power_from_main : Prop := height_normalization_conjecture → height_power_multiplicativity
def height_ratio_from_main : Prop := height_normalization_conjecture → height_ratio_bound_height_and_lattice_definitions_3
def height_weaker_from_main : Prop := height_normalization_conjecture → height_weaker_bound

def entropy_bound_from_subadditivity (A : ℕ → ℕ → ℕ → ℕ) : Prop := computable_bound_family A → schmidt_height_property A

def entropy_bound_universal : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, height_function_properties_height_and_lattice_definitions → minimal_zero_sum_subset → entropy_bound_from_subadditivity A

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
