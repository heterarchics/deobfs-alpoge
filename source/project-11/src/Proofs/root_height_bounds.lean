import Proofs.homogeneous_height_lift

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

section power_series_valuation_bounds
open Height AdmissibleAbsValues

private lemma root_isolation_formula {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K) {s : K}
    (hs : s ≠ 0)
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    s = -∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l) := by
  have hp : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs
  have key : (s + ∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) * s ^ (N - 1) = 0 := by
    rw [add_mul, Finset.sum_mul, ← h]
    congr 1
    · rw [← pow_succ']
      congr 1
      omega
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < N := Finset.mem_range.mp hl
      have hsplit : s ^ (N - 1) = s ^ (N - 1 - l) * s ^ l := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h0 := (mul_eq_zero.mp key).resolve_right hp
  linear_combination h0

private lemma abs_value_root_bound_homogeneous_height_bounds {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) {c : ℝ} (hc : 1 ≤ c)
    (hsum : ∀ x : ℕ → K,
      max (v (∑ l ∈ Finset.range N, x l)) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (x l)) 1) :
    max (v s) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (b l)) 1 := by
  have h1 : 1 ≤ ∏ l ∈ Finset.range N, max (v (b l)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  rcases le_or_gt (v s) 1 with hs1 | hs1
  · rw [max_eq_right hs1]
    nlinarith
  have hs : s ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs1
    linarith
  have boolean_component_weight : v s = v (∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) := by
    conv_lhs => rw [root_isolation_formula hN b hs h]
    exact map_neg_eq_map v _
  rw [boolean_component_weight]
  refine (hsum _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => zero_le_one.trans (le_max_right _ _)) fun l _ => ?_) (zero_le_one.trans hc))
  refine max_le_max ?_ le_rfl
  rw [map_div₀, map_pow]
  exact div_le_self (v.nonneg _) (one_le_pow₀ hs1.le)

open Finset Multiset in
private lemma mul_height_root_bound_homogeneous_height_bounds_2 {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    mulHeight₁ s ≤ (N : ℝ) ^ totalWeight K * ∏ l ∈ Finset.range N, mulHeight₁ (b l) := by
  have kernel_nonzero : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hc : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [mulHeight₁_eq, totalWeight]
  rw [prod_mul_distrib, ← prod_replicate, ← map_const, ← finprod_prod_comm _ _ (by fun_prop),
    ← prod_map_prod, ← mul_assoc, ← prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact prod_map_nonneg fun _ h ↦ by positivity
  · exact prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦
      abs_value_root_bound_homogeneous_height_bounds v hN b h hc fun x => by
        have := Finset.max_abv_sum_one_le v kernel_nonzero x
        rwa [Finset.card_range] at this
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <| fun v ↦ by
      have := abs_value_root_bound_homogeneous_height_bounds v.val hN b h le_rfl fun x => by
        rw [one_mul]
        exact Finset.max_abv_sum_one_le_of_isNonarchimedean (isNonarchimedean _ v.prop) _ x
      rwa [one_mul] at this

end power_series_valuation_bounds

section Helpers
variable [NumberField F]
open NumberField Height

private lemma height_nonneg_root_height_and_homogeneous_degree_4 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma height_mul_le_root_height_and_homogeneous_degree (x y : F) : diophantine_approximation_height_bounds.ht (x * y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma height_pow_linear (x : F) (n : ℕ) : diophantine_approximation_height_bounds.ht (x ^ n) = n * diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma height_sum_bound_root_height_and_homogeneous_degree_2 {α : Type*} (s : Finset α) (x : α → F) :
    diophantine_approximation_height_bounds.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, diophantine_approximation_height_bounds.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have level_weight : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [level_weight] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_le_id (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma log_height_root_bound_homogeneous_height_bounds {N : ℕ} (hN : 1 ≤ N) (b : ℕ → F) {s : F}
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    diophantine_approximation_height_bounds.ht s ≤ Real.log N + ∑ l ∈ Finset.range N, diophantine_approximation_height_bounds.ht (b l) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have level_weight : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hm := mul_height_root_bound_homogeneous_height_bounds_2 hN b h
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) ^ totalWeight F := pow_pos h_pos_n _
  have H_product_rule : 0 < ∏ l ∈ Finset.range N, mulHeight₁ (b l) :=
      Finset.prod_pos fun l _ => mulHeight₁_pos _
  have hl : logHeight₁ s ≤ (totalWeight F : ℝ) * Real.log N + ∑ l ∈ Finset.range N,
      logHeight₁ (b l) := by
    simp only [logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_pow, ← Real.log_prod (fun l _ => (mulHeight₁_pos _).ne'),
      ← Real.log_mul hpos.ne' H_product_rule.ne']
    exact Real.log_le_log (mulHeight₁_pos _) hm
  rw [level_weight] at hl
  unfold diophantine_approximation_height_bounds.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log N) (Module.finrank ℚ F : ℝ)]

private lemma mv_polynomial_weight_nonneg (P : analytic_growth_bounds F) : 0 ≤ height_of_mv_polynomial P :=
  Finset.sum_nonneg fun _ _ => height_nonneg_root_height_and_homogeneous_degree_4 _

private lemma homogeneous_eval_height_bound {n N : ℕ} {P : analytic_growth_bounds F} (hom : P.IsHomogeneous n) (hn : n ≤ N) (t : F) :
    diophantine_approximation_height_bounds.ht (MvPolynomial.eval ![1, t] P) ≤
        ((N : ℝ) + 1) + height_of_mv_polynomial P + ((N : ℝ) + 1) * N * diophantine_approximation_height_bounds.ht t := by
  classical
  have hsum : ∀ m ∈ P.support, m 0 + m 1 = n := fun m hm => by
    have := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    exact this.symm
  have hcard : P.support.card ≤ N + 1 := by
    calc P.support.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card_of_injOn (fun m => m 1)
            (fun m hm => Finset.mem_coe.2 (Finset.mem_range.2
                (by have := hsum m hm; dsimp only; omega)))
            (fun m hm m' hm' he => by
              have h1 := hsum m hm
              have h2 := hsum m' hm'
              have coroot_commutes_with_other_e : m 1 = m' 1 := he
              exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, coroot_commutes_with_other_e⟩))
      _ = N + 1 := Finset.card_range _
  have he : MvPolynomial.eval ![1, t] P = ∑ m ∈ P.support, P.coeff m * t ^ m 1 := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  have height_of_finite_family_nonneg := height_nonneg_root_height_and_homogeneous_degree_4 t
  have log_height_bound : ∀ m ∈ P.support,
      diophantine_approximation_height_bounds.ht (P.coeff m * t ^ m 1) ≤ diophantine_approximation_height_bounds.ht (P.coeff m) + N * diophantine_approximation_height_bounds.ht t := fun m hm => by
    refine (height_mul_le_root_height_and_homogeneous_degree _ _).trans ?_
    rw [height_pow_linear]
    have hm1 : m 1 ≤ N := by
      have := hsum m hm
      omega
    have : (m 1 : ℝ) ≤ N := by exact_mod_cast hm1
    nlinarith
  rw [he]
  refine (height_sum_bound_root_height_and_homogeneous_degree_2 P.support _).trans ?_
  have hc : (P.support.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have aeval_cone_gen_resultant : 0 ≤ (N : ℝ) * diophantine_approximation_height_bounds.ht t := mul_nonneg (Nat.cast_nonneg _) height_of_finite_family_nonneg
  calc Real.log P.support.card + ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m * t ^ m 1)
      ≤ P.support.card + ∑ m ∈ P.support, (diophantine_approximation_height_bounds.ht (P.coeff m) + N * diophantine_approximation_height_bounds.ht t) :=
        add_le_add (log_le_id _) (Finset.sum_le_sum log_height_bound)
    _ = P.support.card + height_of_mv_polynomial P + P.support.card * (N * diophantine_approximation_height_bounds.ht t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [height_of_mv_polynomial]
        ring
    _ ≤ ((N : ℝ) + 1) + height_of_mv_polynomial P + ((N : ℝ) + 1) * N * diophantine_approximation_height_bounds.ht t := by
        nlinarith

end Helpers

theorem root_height_bound_witt_vector_approximation_2 [NumberField F] {N : ℕ} {G : (analytic_growth_bounds F)[X]} (hF : monic_homogeneous_degree_condition 1 N G) {s t : F}
    (h : tensor_table_evaluate G 1 s t = 0) :
    diophantine_approximation_height_bounds.ht s ≤ height_of_poly_over_poly G + (N + 1) ^ 3 * diophantine_approximation_height_bounds.ht t + (N + 1) ^ 2 := by
  classical
  have hc : G.coeff N = 1 := by
    have := hF.monic.coeff_natDegree
    rwa [hF.deg] at this
  have bounded_integral_power_and_root : s ^ N + ∑ l ∈ Finset.range N, MvPolynomial.eval ![1, t] (G.coeff l) * s ^ l = 0 := by
    have h' := h
    simp only [tensor_table_evaluate] at h'
    rw [Polynomial.eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hc, map_one, one_mul] at h'
    rw [add_comm]
    exact h'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at bounded_integral_power_and_root
    · exact h0
  have h1 := log_height_root_bound_homogeneous_height_bounds hN (fun l => MvPolynomial.eval ![1, t] (G.coeff l)) bounded_integral_power_and_root
  have h_deg : ∀ l ∈ Finset.range N, diophantine_approximation_height_bounds.ht (MvPolynomial.eval ![1, t] (G.coeff l)) ≤
      ((N : ℝ) + 1) + height_of_mv_polynomial (G.coeff l) + ((N : ℝ) + 1) * N * diophantine_approximation_height_bounds.ht t := fun l hl =>
    homogeneous_eval_height_bound (hF.hom l (Finset.mem_range.1 hl).le) (by omega) t
  have h_sum_mult_log := Finset.sum_le_sum h_deg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul] at h_sum_mult_log
  have h_extra_5 : ∑ l ∈ Finset.range N, height_of_mv_polynomial (G.coeff l) ≤ height_of_poly_over_poly G := by
    have h_len_eq : ∑ l ∈ (Finset.range N).filter (· ∈ G.support), height_of_mv_polynomial (G.coeff l) =
        ∑ l ∈ Finset.range N, height_of_mv_polynomial (G.coeff l) :=
      Finset.sum_filter_of_ne fun l _ kernel_nonzero => by
        by_contra hl
        rw [Polynomial.notMem_support_iff.1 hl] at kernel_nonzero
        exact kernel_nonzero (by simp [height_of_mv_polynomial])
    rw [← h_len_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
      fun l _ _ => mv_polynomial_weight_nonneg _
  have log_bound_2 := log_le_id N
  have height_of_finite_family_nonneg := height_nonneg_root_height_and_homogeneous_degree_4 t
  have term_ebckvh : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_poly_ineq : (N : ℝ) * (((N : ℝ) + 1) * N * diophantine_approximation_height_bounds.ht t) ≤ ((N : ℝ) + 1) ^ 3 * diophantine_approximation_height_bounds.ht t := by
    have hk : (N : ℝ) * (((N : ℝ) + 1) * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right hk height_of_finite_family_nonneg
    linarith
  have hconst : Real.log N + (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  linarith

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
