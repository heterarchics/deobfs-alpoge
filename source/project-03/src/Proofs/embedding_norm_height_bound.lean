module
public import Proofs.root_of_unity_height_approx
public import Proofs.number_field_embedding_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem embedding_norm_bound (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * log_height_single_element x) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, norm_zero]
    exact (Real.exp_pos _).le
  set z : Fin (1 + 1) → K := Fin.cons 1 ![x]
  set w₀ : InfinitePlace K := InfinitePlace.mk σ
  have ha : w₀ x = ‖σ x‖ := InfinitePlace.apply σ x
  have limit_of_frobenius_twists : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w z = max 1 (w x) := fun w => by
    have h := fin_two_sup_equals_max (fun y => w y) x
    rw [show w 1 = 1 by simp] at h
    exact h
  have evaluate_at_onepoint : ∀ v : FinitePlace K, finite_place_sup_norm v z = max 1 (v x) := fun v => by
    have h := fin_two_sup_equals_max (fun y => v y) x
    rw [show v 1 = 1 by simp] at h
    exact h
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace K, finite_place_sup_norm v z := by
    simp_rw [evaluate_at_onepoint]
    have hg : (Function.mulSupport fun v : FinitePlace K => max 1 (v x)).Finite := by
      refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v boolean_component_weight => ?_
      simp only [Function.mem_mulSupport] at boolean_component_weight ⊢
      intro h
      exact boolean_component_weight (by rw [h, max_self])
    calc (1 : ℝ) = ∏ᶠ _ : FinitePlace K, (1 : ℝ) := finprod_one.symm
      _ ≤ ∏ᶠ v : FinitePlace K, max 1 (v x) :=
        finprod_le_finprod₀ (by fun_prop) (fun _ => zero_le_one) hg (fun v => le_max_left _ _)
  have hinf : ‖σ x‖ ≤ ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w z ^ w.mult := by
    simp_rw [limit_of_frobenius_twists]
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace K => max 1 (w x) ^ w.mult)
      (Finset.mem_univ w₀)]
    have h1 : ‖σ x‖ ≤ max 1 (w₀ x) ^ w₀.mult := by
      rw [← ha]
      exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) InfinitePlace.mult_ne_zero)
    have h2 : 1 ≤ ∏ w ∈ Finset.univ.erase w₀, max 1 (w x) ^ w.mult :=
      calc (1 : ℝ) = ∏ w ∈ Finset.univ.erase w₀, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun w _ => one_le_pow₀ (le_max_left _ _))
    exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
  have hR : ‖σ x‖ ≤ height_product_height_and_lattice_definitions z := by
    rw [height_product_height_and_lattice_definitions]
    exact hinf.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hinf) hfin)
  have hpos : 0 < height_product_height_and_lattice_definitions z := (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)).trans_le hR
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hh : (Module.finrank ℚ K : ℝ) * log_height_single_element x = Real.log (height_product_height_and_lattice_definitions z) := by
    rw [log_height_single_element, height_with_unity_prepended, degree_weight_finsupp]
    field_simp
    rfl
  rw [hh, Real.exp_log hpos]
  exact hR

private theorem exp_le_three_pow_exponential_and_computability_lemmas (D : ℕ) : Real.exp D ≤ (3 : ℝ) ^ D := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le D

private theorem embedding_norm_bound_by_height (σ : K →+* ℂ) (x : K) (h : ℕ) (hx : log_height_single_element x ≤ h) :
    ‖σ x‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
  refine (embedding_norm_bound σ x).trans ?_
  refine le_trans ?_ (exp_le_three_pow_exponential_and_computability_lemmas _)
  rw [Real.exp_le_exp]
  push_cast
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

private theorem embedding_norm_lower_bound (σ : K →+* ℂ) (x : K) (h : ℕ) (hx0 : x ≠ 0)
    (hx : log_height_single_element x ≤ h) : 1 / (3 : ℝ) ^ (Module.finrank ℚ K * h) ≤ ‖σ x‖ := by
  refine le_trans ?_ (number_field_embedding_lower_bound_instance K σ x hx0)
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos _) (le_trans ?_ (exp_le_three_pow_exponential_and_computability_lemmas _))
  rw [Real.exp_le_exp]
  push_cast
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem root_separation_bound_instance : root_separation_bound_height_and_lattice_definitions := by
  classical
  intro K _ _ σ p h hp hh y hy bounded_integral_power_and_root
  set d := Module.finrank ℚ K
  set N := p.natDegree
  set l := p.natTrailingDegree
  set B : ℝ := (3 : ℝ) ^ (d * h) with b_def
  have hB : 0 < B := by positivity
  have bound_monotone_exponent : ∀ i, ‖σ (p.coeff i)‖ ≤ B := fun i => embedding_norm_bound_by_height σ _ h (hh i)
  have h_last_bound : p.coeff l ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hp
  have ideal_restriction_norm_bound : 1 / B ≤ ‖σ (p.coeff l)‖ := embedding_norm_lower_bound σ _ h h_last_bound (hh l)
  have h3 : (3 : ℝ) ^ (2 * d * h) = B * B := by
    rw [b_def, ← pow_add]
    congr 1
    ring
  rw [h3]
  have h_y_pow_ne_zero : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hy1 : 1 ≤ ‖y‖
  · refine le_trans ?_ hy1
    rw [div_le_one (by positivity)]
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_le_mul hB1 hB1 zero_le_one hB.le]
  rw [not_le] at hy1
  have hsum : ∑ i ∈ Finset.range (N + 1), σ (p.coeff i) * y ^ i = 0 := by
    rw [← bounded_integral_power_and_root, Polynomial.eval_eq_sum_range' (n := N + 1)]
    · simp only [Polynomial.coeff_map]
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  have hl : l ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le p.natTrailingDegree_le_natDegree)
  rw [← Finset.add_sum_erase _ _ hl] at hsum
  have hcard : ((Finset.range (N + 1)).erase l).card = N := by
    rw [Finset.card_erase_of_mem hl, Finset.card_range]
    simp
  have h_prod_bound_2 : ‖∑ i ∈ (Finset.range (N + 1)).erase l, σ (p.coeff i) * y ^ i‖ ≤
      N * (B * ‖y‖ ^ (l + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ (Finset.range (N + 1)).erase l, ‖σ (p.coeff i) * y ^ i‖
        ≤ ∑ _i ∈ (Finset.range (N + 1)).erase l, B * ‖y‖ ^ (l + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with zero_set_degree_bound_degree_bounds_and_linear_dependence | zero_set_degree_bound_degree_bounds_and_linear_dependence
          · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree zero_set_degree_bound_degree_bounds_and_linear_dependence, map_zero, zero_mul,
              norm_zero]
            positivity
          · rw [norm_mul, norm_pow]
            exact mul_le_mul (bound_monotone_exponent i) (pow_le_pow_of_le_one h_y_pow_ne_zero.le hy1.le zero_set_degree_bound_degree_bounds_and_linear_dependence) (by positivity)
              hB.le
      _ = N * (B * ‖y‖ ^ (l + 1)) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have v_le_bound_expr : ‖σ (p.coeff l)‖ * ‖y‖ ^ l ≤ (N * B * ‖y‖) * ‖y‖ ^ l := by
    have hq : σ (p.coeff l) * y ^ l =
        -∑ i ∈ (Finset.range (N + 1)).erase l, σ (p.coeff i) * y ^ i :=
      eq_neg_of_add_eq_zero_left hsum
    calc ‖σ (p.coeff l)‖ * ‖y‖ ^ l = ‖σ (p.coeff l) * y ^ l‖ := by rw [norm_mul, norm_pow]
      _ ≤ N * (B * ‖y‖ ^ (l + 1)) := by rw [hq, norm_neg]; exact h_prod_bound_2
      _ = (N * B * ‖y‖) * ‖y‖ ^ l := by ring
  have h_integral_bound : ‖σ (p.coeff l)‖ ≤ N * B * ‖y‖ := le_of_mul_le_mul_right v_le_bound_expr (pow_pos h_y_pow_ne_zero l)
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ N * B * ‖y‖ * B := (div_le_iff₀ hB).mp (ideal_restriction_norm_bound.trans h_integral_bound)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hB.le hB.le) h_y_pow_ne_zero.le]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
