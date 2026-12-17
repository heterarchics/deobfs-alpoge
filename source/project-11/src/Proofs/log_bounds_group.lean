import Proofs.variable_index_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma log_le_two_sqrt_bounds_group {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma linear_factor_positive (hk : 1 ≤ k) : (0 : ℝ) < linear_factor_bounds_group k := by
  unfold linear_factor_bounds_group; exact_mod_cast (show 0 < 4 * k by omega)

private lemma scaling_factor_positive_bounds_group (hk : 1 ≤ k) : (0 : ℝ) < scaling_factor_bounds_group n k := by
  unfold scaling_factor_bounds_group; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma log_q_bounds_bounds_group {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (left_kernel_of_one_minus_eps : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_extra_14 : (q : ℝ) ≤ 2 * (linear_factor_bounds_group k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ small_error_bound_bounds_group k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at left_kernel_of_one_minus_eps; linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have truncated_lemma : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ from_membership
  have k_pow_ineq : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ from_membership (by norm_num)
  have h_k_sq_le_k8 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ from_membership (by norm_num)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_m_ne_zero_2 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have main_conjunction_third_group_holds : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left h_k_sq_le_k8 h_log_height_nonneg_2]
  have hm1 : 1 ≤ m := by nlinarith
  have h_in_restrict_support : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have main_implication : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (linear_factor_bounds_group k : ℝ) = 4 * k := by unfold linear_factor_bounds_group; push_cast; ring
  have h_w_nonneg : 0 < (linear_factor_bounds_group k : ℝ) * J := mul_pos (linear_factor_positive hk) (by linarith)
  have hW : (linear_factor_bounds_group k : ℝ) * J ≤ J * J := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((linear_factor_bounds_group k : ℝ) * J) ^ 10) := Real.log_le_log zero_character_bounded_denominator h_extra_14
      _ = Real.log 2 + 10 * Real.log ((linear_factor_bounds_group k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_w_nonneg.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_two_sqrt_bounds_group (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have reduction_coordinate_height_dichotomy : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * main_implication
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [small_error_bound_bounds_group, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma log_bounds {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hr : (0 : ℝ) < scaling_factor_bounds_group n k) :
    J / scaling_factor_bounds_group n k ≤ logarithmic_threshold_count n k q J * Real.log q ∧
      (logarithmic_threshold_count n k q J : ℝ) * Real.log q ≤ J / scaling_factor_bounds_group n k + Real.log q := by
  have h0 : 0 ≤ J / ((scaling_factor_bounds_group n k : ℝ) * Real.log q) := by positivity
  have he : J / ((scaling_factor_bounds_group n k : ℝ) * Real.log q) * Real.log q = J / scaling_factor_bounds_group n k := by
    field_simp
  unfold logarithmic_threshold_count
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((scaling_factor_bounds_group n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / scaling_factor_bounds_group n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma abs_le_exp_log (x : ℤ) : |(x : ℝ)| ≤ Real.exp (bounded_height_framework.negation_vector x) := by
  rw [bounded_height_framework.negation_vector, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma log_eq_for_positive {U : ℤ} (h : 0 < U) : bounded_height_framework.negation_vector U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [bounded_height_framework.negation_vector, abs_of_pos (by linarith), max_eq_right h1]

private lemma log_power_bound_bounds_group {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ bounded_height_framework.negation_vector U := by
  rw [bounded_height_framework.negation_vector, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma abs_power_log_bound {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    bounded_height_framework.negation_vector y ≤ i * Real.log q := by
  rw [bounded_height_framework.negation_vector, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma nat_log_characterization {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma support_card_bound_bounds_group (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma eval_bound_via_coefficient_and_weight (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {diophantine_condition : ℕ} {J : ℝ} (one_minus_eps_commutes_with_ad : 0 < diophantine_condition)
    (hc : ∀ a, (diophantine_condition : ℝ) * bounded_height_framework.negation_vector (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / diophantine_condition) * B ^ max_weight w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : bounded_height_framework.negation_vector (U.coeff d) ≤ J / diophantine_condition := by
    rw [le_div_iff₀ (by exact_mod_cast one_minus_eps_commutes_with_ad)]; linarith [hc d]
  refine mul_le_mul ((abs_le_exp_log _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ max_weight w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma log_rounded_bound {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hr : (0 : ℝ) < scaling_factor_bounds_group n k) {x : ℤ} {t : ℝ} (h : bounded_height_framework.negation_vector x ≤ t * J) :
    bounded_height_framework.negation_vector x ≤ ((logarithmic_threshold_count n k q J * ⌈(scaling_factor_bounds_group n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (log_bounds (n := n) (k := k) (q := q) hL left_kernel_of_one_minus_eps hr).1
  calc bounded_height_framework.negation_vector x ≤ t * J := h
    _ = ((scaling_factor_bounds_group n k : ℝ) * t) * (J / scaling_factor_bounds_group n k) := by field_simp
    _ ≤ (⌈(scaling_factor_bounds_group n k : ℝ) * t⌉₊ : ℝ) * (logarithmic_threshold_count n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma cancel_scalar_multiplication_pair (hk : 1 ≤ k) (x J : ℝ) :
    x / linear_factor_bounds_group k * (linear_factor_bounds_group k * J) = x * J ∧
      1 / (4 * (linear_factor_bounds_group k : ℝ)) * (linear_factor_bounds_group k * J) = J / 4 := by
  have := linear_factor_positive hk
  constructor <;> field_simp

private lemma nonneg_J_le_scaled_J (hk : 1 ≤ k) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) : J ≤ linear_factor_bounds_group k * J :=
  le_mul_of_one_le_left left_kernel_of_one_minus_eps (by unfold linear_factor_bounds_group; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma neg_diff_le_scaled_J {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ linear_factor_bounds_group k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (left_kernel_of_one_minus_eps.trans (nonneg_J_le_scaled_J hk left_kernel_of_one_minus_eps))

private lemma scale_nat_ineq_mul {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma log_threshold_count_times_log_q_bound {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (left_kernel_of_one_minus_eps : 0 ≤ J) (hr : (0 : ℝ) < scaling_factor_bounds_group n k) (hη : Real.log q ≤ small_error_bound_bounds_group k * J) :
    (logarithmic_threshold_count n k q J : ℝ) * Real.log q ≤ normalized_bound n k * (linear_factor_bounds_group k * J) := by
  have h := (log_bounds (n := n) (k := k) (q := q) hL left_kernel_of_one_minus_eps hr).2
  rw [normalized_bound, (cancel_scalar_multiplication_pair hk _ _).1]
  linarith [show (1 / (scaling_factor_bounds_group n k : ℝ) + small_error_bound_bounds_group k) * J =
    J / scaling_factor_bounds_group n k + small_error_bound_bounds_group k * J by ring]

private lemma log_bound_and_remainder {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (fractal_witness : bounded_height_framework.negation_vector U ≤ J / 4) (lattice_eq : Q' * Real.log q ≤ J) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (linear_factor_bounds_group k : ℝ)) * (linear_factor_bounds_group k * J) ∧
      (Q' : ℝ) * (bounded_height_framework.negation_vector U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ linear_factor_bounds_group k * J := by
  obtain ⟨h1, h2⟩ := nat_log_characterization hq hU
  have a1 := log_power_bound_bounds_group (by omega) h1
  have a2 := abs_power_log_bound (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(cancel_scalar_multiplication_pair hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (bounded_height_framework.negation_vector U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := lattice_eq
    _ ≤ linear_factor_bounds_group k * J := nonneg_J_le_scaled_J hk left_kernel_of_one_minus_eps

private lemma log_bound_plus_one_remainder {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (fractal_witness : bounded_height_framework.negation_vector U ≤ J / 4) (hη : Real.log q ≤ small_error_bound_bounds_group k * J) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + small_error_bound_bounds_group k) / linear_factor_bounds_group k * (linear_factor_bounds_group k * J) ∧
      (Q' : ℝ) * (bounded_height_framework.negation_vector (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ linear_factor_bounds_group k * J := by
  obtain ⟨h1, h2⟩ := nat_log_characterization hq hU
  have a1 := log_power_bound_bounds_group (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, neg_diff_le_scaled_J hk left_kernel_of_one_minus_eps
    (abs_power_log_bound (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(cancel_scalar_multiplication_pair hk _ _).1]
  push_cast
  linarith [show (1 / 4 + small_error_bound_bounds_group k) * J = J / 4 + small_error_bound_bounds_group k * J by ring]

private lemma abs_mod_div_bound {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma log_bound_plus_one_with_mod {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (left_kernel_of_one_minus_eps : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < scaling_factor_bounds_group n k)
    (hη : Real.log q ≤ small_error_bound_bounds_group k * J) :
    ((logarithmic_threshold_count n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (scaling_factor_bounds_group n k : ℝ) + 2 * small_error_bound_bounds_group k) / linear_factor_bounds_group k * (linear_factor_bounds_group k * J) ∧
      (Q' : ℝ) * (bounded_height_framework.negation_vector (((q : ℤ) ^ logarithmic_threshold_count n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ logarithmic_threshold_count n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((logarithmic_threshold_count n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ linear_factor_bounds_group k * J := by
  obtain ⟨h1, -⟩ := nat_log_characterization hq hU
  have h2 := (log_bounds (n := n) (k := k) (q := q) hL left_kernel_of_one_minus_eps hr).2
  refine ⟨?_, neg_diff_le_scaled_J hk left_kernel_of_one_minus_eps
    (abs_power_log_bound (by omega) (abs_mod_div_bound hU _ _ h1))⟩
  rw [(cancel_scalar_multiplication_pair hk _ _).1]
  push_cast
  linarith [show (1 / (scaling_factor_bounds_group n k : ℝ) + 2 * small_error_bound_bounds_group k) * J =
    J / scaling_factor_bounds_group n k + 2 * (small_error_bound_bounds_group k * J) by ring]

private lemma multivar_log_bound {Q' diophantine_condition q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hr : (0 : ℝ) < scaling_factor_bounds_group n k)
    (hI : (logarithmic_threshold_count n k q J : ℝ) * Real.log q ≤ normalized_bound n k * (linear_factor_bounds_group k * J))
    (h_top_le_preimage : (Q' : ℝ) * k ^ 2 ≤ J) (h_transpose_mul_inv : Q' + 1 ≤ diophantine_condition) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, bounded_height_framework.negation_vector (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (height_and_eval_zero : bounded_height_framework.height_bound_algebraic_independence k diophantine_condition J U)
    (hU : 0 < eval z U) :
    ((logarithmic_threshold_count n k q J * max_weight (ceiling_weighted_value n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (max_weight (ceiling_weighted_value n k τ) U : ℝ) * normalized_bound n k * (linear_factor_bounds_group k * J) ∧
      (Q' : ℝ) * (bounded_height_framework.negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((logarithmic_threshold_count n k q J * max_weight (ceiling_weighted_value n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        linear_factor_bounds_group k * J := by
  refine ⟨scale_nat_ineq_mul hI, ?_⟩
  set I := logarithmic_threshold_count n k q J
  set E := max_weight (ceiling_weighted_value n k τ) U
  have zero_character_bounded_denominator : 0 < q := by omega
  have q_ne_zero_x : (0 : ℝ) < q := by exact_mod_cast zero_character_bounded_denominator
  have one_minus_eps_commutes_with_ad : 0 < diophantine_condition := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have h_indexed_eq : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ ceiling_weighted_value n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos q_ne_zero_x _), Real.log_pow]
    exact (abs_le_exp_log _).trans (Real.exp_le_exp.2 (log_rounded_bound hL left_kernel_of_one_minus_eps hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (support_card_bound_bounds_group U height_and_eval_zero.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have h_subset_closure : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / diophantine_condition) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / diophantine_condition) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((eval_bound_via_coefficient_and_weight U z _ hB h_indexed_eq one_minus_eps_commutes_with_ad height_and_eval_zero.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / diophantine_condition + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / diophantine_condition) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log h_subset_closure h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := log_power_bound_bounds_group zero_character_bounded_denominator (nat_log_characterization hq hU).1
  rw [log_eq_for_positive hU] at h5
  have reduction_coordinate_height_dichotomy : bounded_height_framework.negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    abs_power_log_bound zero_character_bounded_denominator (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have z_sub_x_ne_zero : (Q' : ℝ) * (J / diophantine_condition) ≤ J := by
    have diophantine_condition_pos : (0 : ℝ) < diophantine_condition := by exact_mod_cast one_minus_eps_commutes_with_ad
    calc (Q' : ℝ) * (J / diophantine_condition) ≤ diophantine_condition * (J / diophantine_condition) := by gcongr; exact_mod_cast (by omega : Q' ≤ diophantine_condition)
      _ = J := by field_simp
  have h_sub_ne_zero : bounded_height_framework.negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / diophantine_condition := by
    rw [sq]; linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / diophantine_condition) := mul_le_mul_of_nonneg_left h_sub_ne_zero (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add h_top_le_preimage z_sub_x_ne_zero
    _ ≤ linear_factor_bounds_group k * J := by unfold linear_factor_bounds_group; push_cast; nlinarith

theorem main_log_remainder_theorem (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {diophantine_condition Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (left_kernel_of_one_minus_eps : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ diophantine_condition) (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (hq : q.Prime)
    (h_extra_14 : (q : ℝ) ≤ 2 * (linear_factor_bounds_group k * J) ^ 10) (l : variable_index_type_bounds_group ι φ s) :
    natural_degree_map n k q J τ z u l * Real.log q ≤ real_evaluation_map n k τ u l * (linear_factor_bounds_group k * J) ∧
      Q' * (bounded_height_framework.negation_vector (integer_encoding_map n k q J z u l) - natural_degree_map n k q J τ z u l * Real.log q) ≤
        linear_factor_bounds_group k * J := by
  have hk : 1 ≤ k := by omega
  have integral_valued_implies_bounded_denominator := hq.one_lt
  obtain ⟨hL, hη, lattice_eq, h_top_le_preimage, j_squared_eq_neg_one⟩ := log_q_bounds_bounds_group hk left_kernel_of_one_minus_eps integral_valued_implies_bounded_denominator h_extra_14
  have hr : (0 : ℝ) < scaling_factor_bounds_group n k := scaling_factor_positive_bounds_group hk
  have hI := log_threshold_count_times_log_q_bound (n := n) hk hL j_squared_eq_neg_one.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨scale_nat_ineq_mul hI,
      neg_diff_le_scaled_J hk j_squared_eq_neg_one.le (log_rounded_bound hL j_squared_eq_neg_one.le hr (hz l).1)⟩
  · refine ⟨hI, neg_diff_le_scaled_J hk j_squared_eq_neg_one.le ?_⟩
    simp only [integer_encoding_map, bounded_height_framework.negation_vector, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨height_and_eval_zero, -, hpos, fractal_witness⟩ := (hu j j.2).1 f
    fin_cases a
    · exact log_bound_and_remainder hk integral_valued_implies_bounded_denominator hpos fractal_witness lattice_eq j_squared_eq_neg_one.le
    · exact multivar_log_bound hk integral_valued_implies_bounded_denominator hι hL j_squared_eq_neg_one.le hr hI h_top_le_preimage hQ (fun l => (hz l).1) height_and_eval_zero hpos
    · exact log_bound_plus_one_remainder hk integral_valued_implies_bounded_denominator hpos fractal_witness hη j_squared_eq_neg_one.le _
    · exact log_bound_plus_one_with_mod hk integral_valued_implies_bounded_denominator hpos j_squared_eq_neg_one.le hL hr hη

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
