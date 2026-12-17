module
public import Proofs.cone_integral_bounds
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

abbrev mono_data (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def binomial_lower_triangular_matrix {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def binomial_power_matrix {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (binomial_lower_triangular_matrix r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def cone_with_integer_shift {r : ℕ} (S : zeta_measure_structure D) (n : ℕ) (a : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  additive_combinatorics_sieve.Cone.cone_module_from_family S n a fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω)

def cone_reversed_coefficients {r : ℕ} (S : zeta_measure_structure D) (n : ℕ) (a : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) Z

abbrev option_int_type : Type := Option ℤ

def option_int_type.mk_word (p : ℕ) : option_int_type → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def cone_family_by_option_int {r : ℕ} (S : zeta_measure_structure D) (n : ℕ) (a : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) : option_int_type → W.M.F
  | none => cone_reversed_coefficients S n a Z
  | some v => cone_with_integer_shift S n a Z v

def all_satisfy_predicate {r : ℕ} (n : ℕ) (a : mono_data r) : Prop := ∀ i, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a i)

def modulus_growth_condition_sieve_constructions (p : ℕ) {r : ℕ} (a : mono_data r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ open_interval_one_to_p p, a i.succ j μ ≤ a i.castSucc j μ

def nonincreasing_in_index (p : ℕ) {r : ℕ} (a : mono_data r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ open_interval_one_to_p p, a i.castSucc j μ ≤ a i.succ j μ

def nondecreasing_with_shifted_j (p : ℕ) {r : ℕ} (a : mono_data r) : Prop :=
  modulus_growth_condition_sieve_constructions p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ open_interval_one_to_p p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def approximate_nondecreasing (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : mono_data r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ open_interval_one_to_p p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def cone_pairing_sum (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : mono_data r) : ℝ := ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a i) (b i)

def cone_pairing_sum_reversed (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : mono_data r) : ℝ := cone_pairing_sum p n a (b ∘ Fin.rev)

def cone_self_pairing_sum (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : mono_data r) : ℝ := ∑ i, additive_combinatorics_sieve.Cone.top_val p n (a i)

def density_x (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def weighted_cone_sum_cone_evaluation_bounds_3 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : mono_data r) : ℝ :=
  2 * ∑ i, density_x r i * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal)

def decreasing_scalar_cone_sequence (r n : ℕ) (γ : ℝ → ℝ≥0) : mono_data r := fun i => (r - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j n γ

def constant_scalar_cone_sequence (r n : ℕ) (γ : ℝ → ℝ≥0) : mono_data r := fun _ => r • additive_combinatorics_sieve.Cone.truncate_at_j n γ

def antitone_finitely_supported {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def scalar_multiple_of_set_sequence {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : mono_data r := fun i j => c i j • entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U

def core_morphism_map {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end spectral_character_approximation.cone_evaluation_bounds

