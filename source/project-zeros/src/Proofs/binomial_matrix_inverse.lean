module

public import Proofs.sieve_cone_construction
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_bounds
public import Proofs.binomial_triangular_matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inverse_pair_left {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix (-a) (cone_evaluation_bounds.binomial_power_matrix a v) = v := by
  simp only [cone_evaluation_bounds.binomial_power_matrix, Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, neg_add_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

theorem inverse_pair_right {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix a (cone_evaluation_bounds.binomial_power_matrix (-a) v) = v := by
  simp only [cone_evaluation_bounds.binomial_power_matrix, Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, add_neg_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

def pair_inverse_equiv {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := cone_evaluation_bounds.binomial_power_matrix (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := cone_evaluation_bounds.binomial_power_matrix (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (inverse_pair_left (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (inverse_pair_right (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem preservation_of_under_transform {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable (fun o i => E i o)) :
    uniform_random_variable (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      cone_evaluation_bounds.binomial_power_matrix (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  independent_family_measure.indep_equiv_map hE (pair_inverse_equiv s)

set_option maxHeartbeats 800000 in
open Classical in
theorem smul_linear_binomial_matrix_interpolation_properties (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, decreasing_truncated_sequence_prop n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable (fun o i => E i o)) :
    construct_modular_element w P n (fun β i => t • A β i) s E = t • construct_modular_element w P n A s E := by
  have h := w.omega_is_good.smul_rational_approximation_construction P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (preservation_of_under_transform s E hE)
  unfold construct_modular_element
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem vanishing_binomial_matrix_interpolation_properties (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, decreasing_truncated_sequence_prop n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable (fun o i => E i o)) :
    (construct_modular_element w P n A s E).step_mean = 0 := by
  have h := w.omega_is_good.has_zero_mean P h7 (fun ν => hA ν.1.1 ν.1.2) (preservation_of_under_transform s E hE)
  unfold construct_modular_element
  exact h

theorem dist_smul_same_inner_product_identities_2_3 {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal t x y

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
