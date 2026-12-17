import Proofs.shear_matrix_convolution
import Proofs.schanuel_growth_parameters
import Proofs.sieve_approximation_bounds_5
import Proofs.diophantine_lattice_approximation

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.bounded_height_framework.schanuel_constants_2.diophantine_approximation_bound_sieve_approximation_bounds_2_4 (hA : good_curve_structure d C) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ {k : ℕ} (E : adelic_structure.bounded_matrix_family A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.degree_shifted_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.support_pair (int_pair_to_rat_pair (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_from_origin (E.support_pair (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean * (∑ v, norm_from_origin (E.z v).shift_by_neg_mean - norm_from_origin (E.support_pair (int_pair_to_rat_pair (Q, 1))).shift_by_neg_mean)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.lam_dominates_constant (8 * C) (bounded_height_framework.schanuel_constants_2.eight_x_le_threshold_T C),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (height_inequality_for_lattice hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ error_term_polynomial C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold error_term_polynomial
    positivity
  calc (k + 1) * error_term_polynomial C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact polynomial_bound_sieve_approximation_bounds_2 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.nondivisibility_pairs (C₁ : ℝ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₁ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.prime_count_lower_bound_eventually h₀,
    bounded_height_framework.schanuel_constants_2.J_dominates_constant (2 * C₁ + 2) (bounded_height_framework.schanuel_constants_2.two_x_plus_two_le_T C₁),
    bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_two_le_t_le_lam_le_J] with s hn hC h2 ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ k Q hQ hk nonvanishing_log_representation
  have hl : 0 < s.lam := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, almost_every_def (s.sc_inv_lam_pow_c 2) fun p : divisibility_constraints_full C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine almost_every_def.almost_every_non_divisor (by omega) ?_
    have boolean_component_weight : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_compat_2)
    have cons_le_sum_pairs : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.sc_inv_lam_pow_c 2 * s.J ^ 9 := by
      rw [Sc.sc_inv_lam_pow_c, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num)
    have h₃ : 0 ≤ s.sc_inv_lam_pow_c 2 := by unfold Sc.sc_inv_lam_pow_c; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.sc_inv_lam_pow_c 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (almost_every_def.almost_every_finite_intersection one).mono ?_ fun _ h => h
  calc k * s.sc_inv_lam_pow_c 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.sc_inv_lam_pow_c; gcongr
    _ = s.sc_inv_lam_pow_c 1 := by unfold Sc.sc_inv_lam_pow_c; field_simp
include hA
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
