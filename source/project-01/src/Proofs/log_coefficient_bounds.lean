module
public import Proofs.height_bound_derivations
public import Proofs.size_tower_growth_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

namespace logarithmic_coefficient_bounds

theorem multivariate_polynomial_support_card_bound {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases ratio_le_sum_cross : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) ratio_le_sum_cross
      · simp [Finsupp.notMem_support_iff.mp ratio_le_sum_cross]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ card ι := by simp

theorem mv_poly_coeff_exp_bound {ι : Type} [Fintype ι] {D : ℕ} {t : ℝ} (P : MvPolynomial ι ℤ)
    (hD : P.totalDegree ≤ D) (ht : ∀ e, bounded_height_framework_2.iterate_F_R (P.coeff e) ≤ t) :
    (mv_polynomial_coefficient_sum_abs P : ℝ) ≤ (((D + 1) ^ card ι : ℕ) : ℝ) * Real.exp t := by
  have hc : ∀ e, (((P.coeff e).natAbs : ℕ) : ℝ) ≤ Real.exp t := by
    intro e
    have h1 : (((P.coeff e).natAbs : ℕ) : ℝ) ≤ max 1 |((P.coeff e : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_right _ _
    refine h1.trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.2 (ht e)
  unfold mv_polynomial_coefficient_sum_abs
  rw [Nat.cast_sum]
  calc (∑ e ∈ P.support, (((P.coeff e).natAbs : ℕ) : ℝ)) ≤ ∑ _e ∈ P.support, Real.exp t :=
        Finset.sum_le_sum fun e _ => hc e
    _ = (P.support.card : ℝ) * Real.exp t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast multivariate_polynomial_support_card_bound P hD

theorem log_abs_int_bound {c : ℤ} {Y S : ℕ} (hY : 1 ≤ Y) (hc : c.natAbs ≤ Y ^ S) :
    bounded_height_framework_2.iterate_F_R c ≤ S * Real.log Y := by
  unfold bounded_height_framework_2.iterate_F_R
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le
  · exact one_le_pow₀ (by exact_mod_cast hY)
  · have h : (((c.natAbs : ℕ) : ℝ)) ≤ ((Y ^ S : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    push_cast at h
    exact h

theorem log_size_bound (n : ℕ) : Real.log ((size n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
  have h0 : size n + 1 ≤ 2 ^ (2 ^ n + 1) := by
    unfold size; rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ n); omega
  have h1 : (size n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ n + 1) := by exact_mod_cast h0
  have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  calc Real.log ((size n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 ^ n + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = ((2 ^ n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 ^ (n + 1) := by rw [mul_one]; exact_mod_cast h2

theorem log_div_bound {c : ℤ} {Q : ℕ} {J : ℝ} (hQ : 0 < Q) (h : (Q : ℝ) * bounded_height_framework_2.iterate_F_R c ≤ J) :
    bounded_height_framework_2.iterate_F_R c ≤ J / Q := by
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  linarith

theorem combined_log_bound_logarithmic_coefficient_bounds {m S X N a n k : ℕ} {J : ℝ} {c : ℤ} (hX : 2 ≤ X) (hS : (0 : ℝ) < S)
    (hk : k ≤ a) (hc : c.natAbs ≤ max X N ^ S)
    (hN : (N : ℝ) ≤ (((size n + 1) ^ k : ℕ) : ℝ) * Real.exp (J / ((2 * (m + 1) * S : ℕ) : ℝ)))
    (left_kernel_of_one_minus_eps : ((m * S : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2) :
    (m : ℝ) * bounded_height_framework_2.iterate_F_R c ≤ J := by
  push_cast at hN left_kernel_of_one_minus_eps
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_log_x_ge_one : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have j_squared_eq_neg_one : 0 ≤ J := by
    have : 0 ≤ (m : ℝ) * S * (Real.log X + a * 2 ^ (n + 1)) := by positivity
    linarith
  set t : ℝ := J / (2 * (m + 1) * S) with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  set B : ℝ := ((size n : ℝ) + 1) ^ k * Real.exp t with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ size n)])) (Real.one_le_exp height_of_finite_family_nonneg)
  have h_max_bound_3 : ((max X N : ℕ) : ℝ) ≤ X * B := by
    rw [Nat.cast_max]
    apply max_le <;> nlinarith
  have h_log_max_bound : Real.log (max X N : ℕ) ≤ Real.log X + a * 2 ^ (n + 1) + t := by
    have h_pos_x : (0 : ℝ) < X := by linarith
    have h3 : 0 ≤ Real.log ((size n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ size n)])
    have h1 := log_size_bound n
    have h2 : (k : ℝ) ≤ a := by exact_mod_cast hk
    calc Real.log (max X N : ℕ) ≤ Real.log (X * B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < max X N)) h_max_bound_3
      _ = Real.log X + k * Real.log ((size n : ℝ) + 1) + t := by
          rw [hB, Real.log_mul h_pos_x.ne' (by positivity), Real.log_mul (by positivity)
            (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring
      _ ≤ Real.log X + a * 2 ^ (n + 1) + t := by
          have : (k : ℝ) * Real.log ((size n : ℝ) + 1) ≤ a * 2 ^ (n + 1) :=
            mul_le_mul h2 h1 h3 (by positivity)
          linarith
  have ring_equiv_mul_div_identity := log_abs_int_bound (by omega : 1 ≤ max X N) hc
  have mst_le_j_half : (m : ℝ) * S * t ≤ J / 2 := by
    rw [ht, show (m : ℝ) * S * (J / (2 * (m + 1) * S)) = m * J / (2 * (m + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * bounded_height_framework_2.iterate_F_R c ≤ m * (S * Real.log (max X N : ℕ)) :=
        mul_le_mul_of_nonneg_left ring_equiv_mul_div_identity hm0
    _ ≤ m * (S * (Real.log X + a * 2 ^ (n + 1) + t)) := by gcongr
    _ = m * S * (Real.log X + a * 2 ^ (n + 1)) + m * S * t := by ring
    _ ≤ J / 2 + J / 2 := add_le_add left_kernel_of_one_minus_eps mst_le_j_half
    _ = J := by ring

end logarithmic_coefficient_bounds

open logarithmic_coefficient_bounds in
theorem germ_polynomial_height_transfer_instance : logarithmic_coefficient_bounds := by
  intro hR h_local_bound_2 𝒢 a X L n L' m J β _ y H hs hβ h_a_le_l struct_factor_bound_def hn hX hy hind hH height_and_eval_zero complex_sign_to_zmod2 left_kernel_of_one_minus_eps
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = size (n + threshold_power a 1) := ⟨_, rfl⟩
  rw [← hS] at height_and_eval_zero left_kernel_of_one_minus_eps
  set X' := max X (mv_polynomial_coefficient_sum_abs H) with hX'
  have two_le_x_prime : 2 ≤ X' := le_max_of_le_left hX
  have h_j_bound_4 : choice_admissibility X' (size n) H :=
    ⟨height_and_eval_zero.1, (le_max_right _ _).trans (Nat.le_self_pow (sz_pos n).ne' _)⟩
  have h_y_pow_ne_zero : ∀ b, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X' n (y b) := fun b =>
    𝒢.germ_monotone_in_L (by omega) (le_max_left _ _) struct_factor_bound_def (hy b)
  have hg : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X' (n + threshold_power a 1) (aeval y H) :=
    (hR ℚ 𝒢 a X' n).2.2.2.1 β y H hs (h_a_le_l.trans struct_factor_bound_def) two_le_x_prime (leq_two_pow hβ) h_y_pow_ne_zero h_j_bound_4
  have hg0 : aeval y H ≠ 0 := by
    intro h0
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply hind
      rw [map_zero, MvPolynomial.aeval_map_algebraMap]
      exact h0
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_zero]))
  obtain ⟨hgA, coeff_eval_eq⟩ := val_phi_aeval 𝒢.z y (fun b => (hy b).1) H
  obtain ⟨p, hp0, hpdeg, hpc, h_selector_def⟩ :=
    h_local_bound_2 ℚ 𝒢 X' (n + threshold_power a 1) (aeval y H) hgA hg0 (coeff_eval_eq.trans complex_sign_to_zmod2) hg.2
  rw [← hS] at hpdeg hpc
  refine ⟨p, hp0, ⟨hpdeg.trans (by rw [hS]; exact size_monotone_inductive_step_arithmetic hn), fun e => ?_⟩, h_selector_def⟩
  have h_u_pos : (0 : ℝ) < S := by rw [hS]; exact_mod_cast sz_pos _
  have hQ : 0 < 2 * (m + 1) * S := by rw [hS]; exact Nat.mul_pos (by omega) (sz_pos _)
  exact combined_log_bound_logarithmic_coefficient_bounds hX h_u_pos hβ (hpc e)
    (mv_poly_coeff_exp_bound H height_and_eval_zero.1 fun e' => log_div_bound hQ (height_and_eval_zero.2 e')) left_kernel_of_one_minus_eps

end bounded_height_framework_2.V.height_bound_roth_theorem
