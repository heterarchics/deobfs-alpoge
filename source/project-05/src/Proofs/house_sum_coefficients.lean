import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

variable {F : Type} [Field F] [NumberField F]

private theorem house_zero_root_height_bounds_3_3 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def total_house (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem house_norm_nonneg_root_height_bounds_3 (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ total_house P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem house_norm_eq_sum_over_support (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : total_house P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact house_zero_root_height_bounds_3_3

private theorem house_coeff_le_house_norm (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ total_house P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, house_zero_root_height_bounds_3_3]
    exact house_norm_nonneg_root_height_bounds_3 P

private theorem house_norm_add_le_root_height_bounds_3 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    total_house (P + Q) ≤ total_house P + total_house Q := by
  classical
  rw [house_norm_eq_sum_over_support (P + Q) (support_add (p := P) (q := Q)),
    house_norm_eq_sum_over_support P Finset.subset_union_left, house_norm_eq_sum_over_support Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem house_sum_finset_le {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    total_house (∑ i ∈ s, P i) ≤ ∑ i ∈ s, total_house (P i) :=
  Finset.le_sum_of_subadditive total_house (by simp [total_house]) house_norm_add_le_root_height_bounds_3 s P

private theorem house_sum_monomial_le (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    total_house (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [house_norm_eq_sum_over_support _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem house_norm_mul_le_root_height_bounds_3 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    total_house (P * Q) ≤ total_house P * total_house Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : total_house P * total_house Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold total_house
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (house_sum_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (house_sum_finset_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (house_sum_monomial_le _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem house_norm_one_le_one : total_house (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (house_sum_monomial_le 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem norm_le_pow_of_pow (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    total_house (P ^ n) ≤ total_house P ^ n := by
  induction n with
  | zero => simpa using house_norm_one_le_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (house_norm_mul_le_root_height_bounds_3 _ _).trans
      (mul_le_mul_of_nonneg_right ih (house_norm_nonneg_root_height_bounds_3 P))

private theorem house_of_integer_cast_height_bound_framework_4 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem norm_X_one_le_one : total_house (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (house_sum_monomial_le _ 1).trans ?_
  have := house_of_integer_cast_height_bound_framework_4 (F := F) 1
  push_cast at this
  simp [this]

private theorem norm_linear_binomial_le (j : ℕ) :
    total_house (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1) ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (house_norm_add_le_root_height_bounds_3 _ _).trans ?_
  refine (add_le_add (house_sum_monomial_le _ _) (house_sum_monomial_le _ _)).trans ?_
  rw [house_of_integer_cast_height_bound_framework_4, house_of_integer_cast_height_bound_framework_4]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem eval_expand_sum (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    eval_succ_poly j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [eval_succ_poly, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem homogeneous_degree_sum_root_height_bounds_3 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_) (fun d hd e he hde => ?_)
        · have := homogeneous_degree_sum_root_height_bounds_3 hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := homogeneous_degree_sum_root_height_bounds_3 hG hd
          have h2 := homogeneous_degree_sum_root_height_bounds_3 hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem house_bound_by_exp (c : 𝓞 F) {B : ℝ} (h : log_house c ≤ B) : house ((c : 𝓞 F) : F) ≤ Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (log_house c) := by
    unfold log_house
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (log_house c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem norm_substituted_homogeneous_bound {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, log_house (G.coeff i) ≤ B) :
    total_house (eval_succ_poly (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [eval_expand_sum]
  refine (house_sum_finset_le _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have log_height_bound : ∀ d ∈ G.support, total_house (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := homogeneous_degree_sum_root_height_bounds_3 hG hd; omega
    calc _ ≤ total_house (C (G.coeff d)) * total_house ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          house_norm_mul_le_root_height_bounds_3 _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (house_norm_nonneg_root_height_bounds_3 _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (house_sum_monomial_le 0 _).trans (house_bound_by_exp _ (hc d))
          · refine (house_norm_mul_le_root_height_bounds_3 _ _).trans (mul_le_mul ?_ ?_ (house_norm_nonneg_root_height_bounds_3 _) (by positivity))
            · exact (norm_le_pow_of_pow _ _).trans (pow_le_pow_left₀ (house_norm_nonneg_root_height_bounds_3 _) (norm_linear_binomial_le j) _)
            · exact (norm_le_pow_of_pow _ _).trans (pow_le_one₀ (house_norm_nonneg_root_height_bounds_3 _) norm_X_one_le_one)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, total_house (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum log_height_bound
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast mv_poly_support_card_bound_height_and_support_cardinality_bounds hG) (by positivity)

theorem main_result_height_bound_framework_4 : substituted_coefficient_height_bound := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have analytic_approx : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB) (one_le_pow₀ hj))
  have h_coeff_bound_2 : house ((((eval_succ_poly (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (house_coeff_le_house_norm _ _).trans (norm_substituted_homogeneous_bound j hG hc)
  have nonvanishing_log_representation : log_house ((eval_succ_poly (j : 𝓞 F) G).coeff i) ≤ Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold log_house
    exact Real.log_le_log (by positivity) (max_le analytic_approx h_coeff_bound_2)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end bounded_height_framework.height_bound_framework
