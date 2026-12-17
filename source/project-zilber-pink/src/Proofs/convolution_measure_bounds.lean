module
public import Proofs.sieve_parameter_context
public import Proofs.rational_approximation
public import Proofs.cone_evaluation_decomposition
public import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem monotone_additive_combinatorics_sieve_4 {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem main_construction_data_additive_combinatorics_sieve.convolution_shift_invariance_additive_combinatorics_sieve {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : saturation_set → Δ} (hV : Loc V) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.span_membership_set P n a (fun ω => E ω + κ (V ω)) ⊞₂ gamma_condition (w.A.res P) V = w.span_membership_set P n a E ⊞₂ gamma_condition (w.A.res P) V := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  split_ifs with h7
  · rw [← (w.core P).localized_construction hV, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
    congr 1
    have h := Cone.cone_independent_shift_invariance (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => imaginary_part_inequality 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem main_construction_data_additive_combinatorics_sieve.dist_bound_modular_sum {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : prime_weight_structure) :
    ω.weight_exception_sum_bound ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.field_map P (x ⊞₂ x')) (w.A.field_map P x ⊞₂ w.A.field_map P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, h_ae_nonsingular⟩ := w.sum_approximation_with_local_control hx hx' hδ hS hS'
  refine (h_ae_nonsingular ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.field_map P (x ⊞₂ x')) (w.A.field_map P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.dist_nonexpanding_under P _ _).trans ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.field_map P (y ⊞₂ z)) (w.A.field_map P y ⊞₂ w.A.field_map P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.field_map P y ⊞₂ w.A.field_map P z) (w.A.field_map P x ⊞₂ w.A.field_map P x') ≤ e + e' + 4 * δ := by
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    have := w.dist_nonexpanding_under P y x
    have := w.dist_nonexpanding_under P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.field_map P (y ⊞₂ z)) (w.A.field_map P y ⊞₂ w.A.field_map P z) _
    _ ≤ _ := by linarith

theorem ratio_upper_bound_additive_combinatorics_sieve {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have h_log_height_nonneg_3 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (pow_pos h_log_height_nonneg_3 20) hΛ
  have hd_one_one : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ h_norm_nonzero]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right hd_one_one (by positivity)
      _ = X ^ 20 := by ring
  linarith

end additive_combinatorics_sieve
