import Proofs.diophantine_p_adic_properties

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant MvPolynomial

theorem log_le_two_sqrt_witt_vector_weight_filtration {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem log_q_bounds_witt_vector_weight_filtration {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (left_kernel_of_one_minus_eps : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_extra_27 : (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ decay_rate_formula k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at left_kernel_of_one_minus_eps; norm_num at left_kernel_of_one_minus_eps ⊢; linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have truncated_lemma : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ from_membership
  have k_pow_ineq : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ from_membership (by norm_num)
  have h_k_sq_le_k8 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ from_membership (by norm_num)
  have k_pow_bound : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ from_membership (show 1 ≤ 8 by norm_num)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have h_m_ne_zero_2 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have main_conjunction_third_group_holds : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left h_k_sq_le_k8 h_log_height_nonneg_2]
  have hm0 : 1 ≤ m := by linarith
  have h_in_restrict_support : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have main_implication_4 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (four_times_k k : ℝ) = 4 * k := by unfold four_times_k; push_cast; ring
  have h_w_nonneg : 0 < (four_times_k k : ℝ) * J := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact mul_pos (by linarith) (by linarith)
  have hW : (four_times_k k : ℝ) * J ≤ J * J := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((four_times_k k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((four_times_k k : ℝ) * J) ^ 10) := Real.log_le_log zero_character_bounded_denominator h_extra_27
      _ = Real.log 2 + 10 * Real.log ((four_times_k k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_w_nonneg.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((four_times_k k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((four_times_k k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log h_w_nonneg hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := log_le_two_sqrt_witt_vector_weight_filtration (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have reduction_coordinate_height_dichotomy : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [main_implication_4]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right h7 hL.le
    unfold decay_rate_formula
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem ratio_log_q_sandwich {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hr : (0 : ℝ) < count_bound_formula n k) :
    J / count_bound_formula n k ≤ log_scaled_ceil_bound n k q J * Real.log q ∧ (log_scaled_ceil_bound n k q J : ℝ) * Real.log q ≤ J / count_bound_formula n k + Real.log q := by
  have h0 : 0 ≤ J / ((count_bound_formula n k : ℝ) * Real.log q) := div_nonneg left_kernel_of_one_minus_eps (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((count_bound_formula n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((count_bound_formula n k : ℝ) * Real.log q) * Real.log q = J / count_bound_formula n k := by
    field_simp
  unfold log_scaled_ceil_bound
  constructor
  · calc J / count_bound_formula n k = J / ((count_bound_formula n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((count_bound_formula n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((count_bound_formula n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / count_bound_formula n k + Real.log q := by rw [add_mul, he, one_mul]

theorem cancel_constant_mul {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / four_times_k k * (four_times_k k * J) = x * J := by
  have : (0 : ℝ) < four_times_k k := by unfold four_times_k; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem cancel_constant_div_four {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (four_times_k k : ℝ)) * (four_times_k k * J) = J / 4 := by
  have : (0 : ℝ) < four_times_k k := by unfold four_times_k; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem le_constant_mul_J {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) : J ≤ four_times_k k * J :=
  le_mul_of_one_le_left left_kernel_of_one_minus_eps (by unfold four_times_k; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem eq_log_for_pos_int_witt_vector_weight_filtration {U : ℤ} (h : 0 < U) : negation_vector U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [negation_vector, abs_of_pos (by linarith), max_eq_right h1]

theorem log_lower_bound_witt_vector_weight_filtration {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ negation_vector U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [negation_vector, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem upper_bound_witt_vector_weight_filtration {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    negation_vector y ≤ i * Real.log q := by
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le integral_valued_implies_bounded_denominator (by exact_mod_cast h)
  rw [negation_vector, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem implies_abs_bound {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : negation_vector x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (negation_vector x) := by
    rw [negation_vector, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos zero_character_bounded_denominator _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (negation_vector x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem exp_bound_from {c : ℤ} {diophantine_condition : ℕ} {J : ℝ} (one_minus_eps_commutes_with_ad : 0 < diophantine_condition) (h : (diophantine_condition : ℝ) * negation_vector c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / diophantine_condition) := by
  have h1 : negation_vector c ≤ J / diophantine_condition := by
    rw [le_div_iff₀ (by exact_mod_cast one_minus_eps_commutes_with_ad)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (negation_vector c) := by
    rw [negation_vector, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (negation_vector c) := h2
    _ ≤ Real.exp (J / diophantine_condition) := Real.exp_le_exp.2 h1

theorem mv_poly_support_card_bound_witt_vector_weight_filtration {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem eval_multivariate_poly_bound {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {diophantine_condition : ℕ} {J : ℝ} (one_minus_eps_commutes_with_ad : 0 < diophantine_condition)
    (hc : ∀ a, (diophantine_condition : ℝ) * negation_vector (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / diophantine_condition) * B ^ max_poly_weight w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (exp_bound_from one_minus_eps_commutes_with_ad (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ max_poly_weight w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem nat_log_bounds {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem scaled_difference_bound_witt_vector_weight_filtration {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ four_times_k k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (left_kernel_of_one_minus_eps.trans (le_constant_mul_J hk left_kernel_of_one_minus_eps))

theorem scale_inequality_nat {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem log_times_count_bound {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hr : (0 : ℝ) < count_bound_formula n k) (hη : Real.log q ≤ decay_rate_formula k * J) :
    (log_scaled_ceil_bound n k q J : ℝ) * Real.log q ≤ node_scale_map n k * (four_times_k k * J) := by
  have h := (ratio_log_q_sandwich (n := n) (k := k) (q := q) hL left_kernel_of_one_minus_eps hr).2
  rw [node_scale_map, cancel_constant_mul hk]
  have : (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * J = J / count_bound_formula n k + decay_rate_formula k * J := by ring
  linarith

theorem valuation_upper_bound_witt_vector_weight_filtration {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hr : (0 : ℝ) < count_bound_formula n k) {x : ℤ} {t : ℝ} (h : negation_vector x ≤ t * J) :
    negation_vector x ≤ ((log_scaled_ceil_bound n k q J * ⌈(count_bound_formula n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (count_bound_formula n k : ℝ) * t ≤ ⌈(count_bound_formula n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (ratio_log_q_sandwich (n := n) (k := k) (q := q) hL left_kernel_of_one_minus_eps hr).1
  have h3 : t * J = ((count_bound_formula n k : ℝ) * t) * (J / count_bound_formula n k) := by field_simp
  calc negation_vector x ≤ t * J := h
    _ = ((count_bound_formula n k : ℝ) * t) * (J / count_bound_formula n k) := h3
    _ ≤ (⌈(count_bound_formula n k : ℝ) * t⌉₊ : ℝ) * (J / count_bound_formula n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg left_kernel_of_one_minus_eps hr.le)
    _ ≤ (⌈(count_bound_formula n k : ℝ) * t⌉₊ : ℝ) * (log_scaled_ceil_bound n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((log_scaled_ceil_bound n k q J * ⌈(count_bound_formula n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem log_valuation_pair_bound {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (fractal_witness : negation_vector U ≤ J / 4) (lattice_eq : Q' * Real.log q ≤ J) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (four_times_k k : ℝ)) * (four_times_k k * J) ∧
    (Q' : ℝ) * (negation_vector U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ four_times_k k * J := by
  obtain ⟨h1, h2⟩ := nat_log_bounds hq hU
  have a1 := log_lower_bound_witt_vector_weight_filtration (by omega) h1
  have a2 := upper_bound_witt_vector_weight_filtration (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [cancel_constant_div_four hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (negation_vector U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := lattice_eq
    _ ≤ four_times_k k * J := le_constant_mul_J hk left_kernel_of_one_minus_eps

theorem shifted_log_valuation_bound {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (fractal_witness : negation_vector U ≤ J / 4) (hη : Real.log q ≤ decay_rate_formula k * J) (left_kernel_of_one_minus_eps : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + decay_rate_formula k) / four_times_k k * (four_times_k k * J) ∧
    (Q' : ℝ) * (negation_vector (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ four_times_k k * J := by
  obtain ⟨h1, h2⟩ := nat_log_bounds hq hU
  have a1 := log_lower_bound_witt_vector_weight_filtration (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, scaled_difference_bound_witt_vector_weight_filtration hk left_kernel_of_one_minus_eps
    (upper_bound_witt_vector_weight_filtration (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [cancel_constant_mul hk]
  push_cast
  have : (1 / 4 + decay_rate_formula k) * J = J / 4 + decay_rate_formula k * J := by ring
  linarith

theorem power_mod_division_bound {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have valuation_bound_submodule_2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg valuation_bound_submodule_2 hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem combined_log_valuation_bound {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (left_kernel_of_one_minus_eps : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < count_bound_formula n k) (hη : Real.log q ≤ decay_rate_formula k * J) :
    ((log_scaled_ceil_bound n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) / four_times_k k * (four_times_k k * J) ∧
    (Q' : ℝ) * (negation_vector (((q : ℤ) ^ log_scaled_ceil_bound n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ log_scaled_ceil_bound n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((log_scaled_ceil_bound n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ four_times_k k * J := by
  obtain ⟨h1, -⟩ := nat_log_bounds hq hU
  have h2 := (ratio_log_q_sandwich (n := n) (k := k) (q := q) hL left_kernel_of_one_minus_eps hr).2
  refine ⟨?_, scaled_difference_bound_witt_vector_weight_filtration hk left_kernel_of_one_minus_eps
    (upper_bound_witt_vector_weight_filtration (by omega) (power_mod_division_bound (by omega) hU _ _ h1))⟩
  rw [cancel_constant_mul hk]
  push_cast
  have : (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) * J = J / count_bound_formula n k + 2 * (decay_rate_formula k * J) := by ring
  linarith

theorem multivariate_eval_log_valuation_bound {ι : Type} [Fintype ι] {n k Q' diophantine_condition q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (left_kernel_of_one_minus_eps : 0 ≤ J) (hr : (0 : ℝ) < count_bound_formula n k)
    (hIQ : (log_scaled_ceil_bound n k q J : ℝ) * Real.log q ≤ node_scale_map n k * (four_times_k k * J))
    (h_top_le_preimage : (Q' : ℝ) * k ^ 2 ≤ J) (h_transpose_mul_inv : Q' + 1 ≤ diophantine_condition) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, negation_vector (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (height_and_eval_zero : height_bound_algebraic_independence k diophantine_condition J U) (hU : 0 < eval z U) :
    ((log_scaled_ceil_bound n k q J * max_poly_weight (node_ceil_bound n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (max_poly_weight (node_ceil_bound n k τ) U : ℝ) * node_scale_map n k * (four_times_k k * J) ∧
    (Q' : ℝ) * (negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((log_scaled_ceil_bound n k q J * max_poly_weight (node_ceil_bound n k τ) U : ℕ) : ℝ) * Real.log q) ≤ four_times_k k * J := by
  refine ⟨scale_inequality_nat hIQ, ?_⟩
  have zero_character_bounded_denominator : 0 < q := by omega
  have q_ne_zero_x : (0 : ℝ) < q := by exact_mod_cast zero_character_bounded_denominator
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have one_minus_eps_commutes_with_ad : 0 < diophantine_condition := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ log_scaled_ceil_bound n k q J := one_le_pow₀ (by exact_mod_cast zero_character_bounded_denominator)
  have h_indexed_eq : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ log_scaled_ceil_bound n k q J) ^ node_ceil_bound n k τ l := by
    intro l
    rw [← pow_mul]
    exact implies_abs_bound zero_character_bounded_denominator (valuation_upper_bound_witt_vector_weight_filtration hL left_kernel_of_one_minus_eps hr (hz l))
  have h1 := eval_multivariate_poly_bound U z (node_ceil_bound n k τ) hB h_indexed_eq one_minus_eps_commutes_with_ad height_and_eval_zero.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (mv_poly_support_card_bound_witt_vector_weight_filtration U height_and_eval_zero.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have h_subset_closure : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / diophantine_condition) * ((q : ℝ) ^ log_scaled_ceil_bound n k q J) ^ max_poly_weight (node_ceil_bound n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos q_ne_zero_x _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / diophantine_condition) * ((q : ℝ) ^ log_scaled_ceil_bound n k q J) ^ max_poly_weight (node_ceil_bound n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / diophantine_condition + ((log_scaled_ceil_bound n k q J * max_poly_weight (node_ceil_bound n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / diophantine_condition) * ((q : ℝ) ^ log_scaled_ceil_bound n k q J) ^ max_poly_weight (node_ceil_bound n k τ) U)) := Real.log_le_log h_subset_closure h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / diophantine_condition + ((log_scaled_ceil_bound n k q J * max_poly_weight (node_ceil_bound n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos q_ne_zero_x _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := nat_log_bounds hq hU
  have h5 := log_lower_bound_witt_vector_weight_filtration zero_character_bounded_denominator h4
  rw [eq_log_for_pos_int_witt_vector_weight_filtration hU] at h5
  have reduction_coordinate_height_dichotomy : negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    upper_bound_witt_vector_weight_filtration zero_character_bounded_denominator (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have mul_le_scaled_3 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have z_sub_x_ne_zero : (Q' : ℝ) * (J / diophantine_condition) ≤ J := by
    have diophantine_condition_pos : (0 : ℝ) < diophantine_condition := by exact_mod_cast one_minus_eps_commutes_with_ad
    have : (Q' : ℝ) ≤ diophantine_condition := by exact_mod_cast (show Q' ≤ diophantine_condition by omega)
    calc (Q' : ℝ) * (J / diophantine_condition) ≤ diophantine_condition * (J / diophantine_condition) := mul_le_mul_of_nonneg_right this (div_nonneg left_kernel_of_one_minus_eps diophantine_condition_pos.le)
      _ = J := by field_simp
  have h_sub_ne_zero : negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((log_scaled_ceil_bound n k q J * max_poly_weight (node_ceil_bound n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / diophantine_condition := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (negation_vector ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((log_scaled_ceil_bound n k q J * max_poly_weight (node_ceil_bound n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / diophantine_condition) :=
        mul_le_mul_of_nonneg_left h_sub_ne_zero (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / diophantine_condition) := by ring
    _ ≤ J + J := add_le_add h_top_le_preimage z_sub_x_ne_zero
    _ ≤ four_times_k k * J := by unfold four_times_k; push_cast; nlinarith

theorem main_result_instance_witt_vector_weight_filtration : log_bound_property_witt_vector_weight_filtration := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ diophantine_condition Q' J z ρ u g τ γ q left_kernel_of_one_minus_eps hQ hC hq h_extra_27 l
  have hk : 1 ≤ k := by omega
  have integral_valued_implies_bounded_denominator := hq.one_lt
  obtain ⟨hL, hη, lattice_eq, h_top_le_preimage, j_squared_eq_neg_one⟩ := log_q_bounds_witt_vector_weight_filtration hk left_kernel_of_one_minus_eps integral_valued_implies_bounded_denominator h_extra_27
  have hr : (0 : ℝ) < count_bound_formula n k := by
    unfold count_bound_formula; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := log_times_count_bound (n := n) hk hL j_squared_eq_neg_one.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨scale_inequality_nat (a := log_scaled_ceil_bound n k q J) (b := node_ceil_bound n k τ l) hIQ,
      scaled_difference_bound_witt_vector_weight_filtration hk j_squared_eq_neg_one.le (valuation_upper_bound_witt_vector_weight_filtration hL j_squared_eq_neg_one.le hr (hz l).1)⟩
  · refine ⟨hIQ, scaled_difference_bound_witt_vector_weight_filtration hk j_squared_eq_neg_one.le ?_⟩
    show negation_vector 1 ≤ (log_scaled_ceil_bound n k q J : ℝ) * Real.log q
    have : negation_vector 1 = 0 := by simp [negation_vector]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨height_and_eval_zero, -, hpos, fractal_witness⟩ := hU f
    fin_cases a
    · exact log_valuation_pair_bound (U := eval z (u j f)) hk integral_valued_implies_bounded_denominator hpos fractal_witness lattice_eq j_squared_eq_neg_one.le
    · exact multivariate_eval_log_valuation_bound (U := u j f) hk integral_valued_implies_bounded_denominator hι hL j_squared_eq_neg_one.le hr hIQ h_top_le_preimage hQ (fun l => (hz l).1) height_and_eval_zero hpos
    · exact shifted_log_valuation_bound (U := eval z (u j f)) hk integral_valued_implies_bounded_denominator hpos fractal_witness hη j_squared_eq_neg_one.le (log_scaled_ceil_bound n k q J)
    · exact combined_log_valuation_bound (U := eval z (u j f)) hk integral_valued_implies_bounded_denominator hpos j_squared_eq_neg_one.le hL hr hη

end bounded_height_framework.E.diophantine_approximation_main_5
