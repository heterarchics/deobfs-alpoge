import Proofs.sieve_data_framework
import Proofs.integer_valued_process

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.structure_lt_m
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def compatible_family_truncated_gauge_approximation (S : chain_threshold_structure d n) (Z : σ → integer_valued_function) (p m : ℝ) : Prop :=
  S.weight_exception_sum_bound m fun P => ∃ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p

abbrev modular_family_condition (A : matroid_structure_entropy_decomposition_determinant_3) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → saturation_set → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def cone_group_action_compat (S : chain_threshold_structure d n) (w : modular_family_condition A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : exists_renaming_subgroup), proper_analytic_action_data (fun ω α => E α ω) → g • w P E = w P fun α => loc_action g (E α)

def approximation_bound_condition_sieve_approximation_implications (S : chain_threshold_structure d n) (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.weight_exception_sum_bound m fun P => ∀ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p → dist (A.field_map P y) (w P E) ≤ e

def multiplicative_homomorphism_structure (S : chain_threshold_structure d n) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  approximation_bound_condition_sieve_approximation_implications S Z (fun P E => S.ζ P E a) y e p m

def atom_collection (S : chain_threshold_structure d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * inner_product_of_Z_up σ n S.κ x y * b y

def h_mu_property (S : chain_threshold_structure d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(atom_collection S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def weighted_sum_bound_sieve_approximation_implications (S : chain_threshold_structure d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.false_paired_element_from_galois) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2)

end bounded_height_framework.E.structure_lt_m
