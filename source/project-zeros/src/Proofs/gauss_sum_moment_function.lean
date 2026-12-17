module

public import Proofs.binomial_cone_transform
public import Proofs.probabilistic_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

structure bounded_support_function (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  support_outside_range : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  h_support_subset_4 : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ open_interval_one_to_p p

def of_submodule (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def scaled_indicator_tuple {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : mono_data m := fun i => c i • of_submodule f

def three_point_finset (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {option_int_type.mk_word p (some (-1)), option_int_type.mk_word p (some (-2)), option_int_type.mk_word p none}

def three_branch_moment_function (S : zeta_measure_structure D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : mono_data q) (Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = option_int_type.mk_word p none then cone_family_by_option_int S n t₃ Z none
    else if v = option_int_type.mk_word p (some (-2)) then cone_family_by_option_int S n t₂ Z (some (-2)) else cone_family_by_option_int S n t₁ Z (some (-1))

def weighted_average_moment_function (S : zeta_measure_structure D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : product_finite_type → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • fibonacci_map_zmod_p p (three_point_finset p)
    (three_branch_moment_function S n (ϖ • scaled_indicator_tuple (fun i => 3 * (m - i)) f) (ϖ • scaled_indicator_tuple (fun i => 3 * (m - i)) f)
      (ϖ • scaled_indicator_tuple (fun i => 4 * (m - i + k)) f) Z) (option_int_type.mk_word p (some 0))

def shifted_threshold_coefficient (r m k : ℕ) (f : ℝ → ℕ) : mono_data m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def taylor_coefficient_matrix (r : ℕ) (f : ℝ → ℕ) : mono_data r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def index_shift_operator (r k : ℕ) {m : ℕ} (a : mono_data m) : mono_data r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def sup_over_shifted_coefficients (r k : ℕ) (f : ℝ → ℕ) : mono_data r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => index_shift_operator r k' (shifted_threshold_coefficient r (r - k') k' f) i j μ

def comp_2 (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end spectral_character_approximation.truncation_cone_approximation
