import Proofs.parametrization_bound_framework
set_option autoImplicit false

namespace parametrization_bound_main_framework.jordan_homomorphism_decomposition
open NumberField Height reduction_valuation_roth E291425 Real
open Module (finrank)
theorem distance_p1X_2L {E : Type} [Field E] [NumberField E] (w : FinitePlace E) {x y : E} (n : x ≠ 0) (h : w x < w y) :
    log (E291425.hermitian_norm w) + log (w x) ≤ log (w y) := by
  have a : 0 < w x := FinitePlace.pos_iff.2 n
  have b := a.trans h
  have c := finite_place_small_value_bound_derivation_conductor_valuation w (show w (x / y) < 1 by rwa [map_div₀, div_lt_one b])
  rw [map_div₀] at c
  have := log_le_log (div_pos a b) c
  rw [log_div a.ne' b.ne', log_inv] at this
  linarith
theorem auxiliary_height_inequality_under_dominance : auxiliary_height_inequality_parametrization_bound_main_framework := by
  intro E ι ι' ι'' B κ _ _ _ _ _ _ _ γ s b j v e N C e0 hN hs h0 hi hf hb hc
  classical
  have := Fintype.ofFinite B
  have := Fintype.ofFinite κ
  have d0 := height_chain_conjectures.number_field_degree_positive E
  have poly_f : (0 : ℝ) ≤ e := e.cast_nonneg
  by_cases ha : γ = 0
  · rw [ha, height_chain_conjectures.height_zero_is_zero_height_integer_embedding, mul_zero]
    exact add_nonneg (height_chain_conjectures.height_nonneg_height_bounds_and_polynomial_evaluation _) (mul_nonneg poly_f (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => height_chain_conjectures.height_nonneg_height_bounds_and_polynomial_evaluation _)
      (le_max_right _ _)) (by positivity)))
  have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.1 ha; ⟨i⟩
  have theta_nonvanishing_bound : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have le : ∀ {σ : Type} [Fintype σ] (w : E → ℝ) (x : σ → E) i, w (x i) ≤ ⨆ i, w (x i) := fun w x i =>
    le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i
  have t0 : ∀ w : E → ℝ, w 1 = 1 → ∀ l, 0 ≤ log (⨆ i, w (![1, b l] i)) := fun w o l => log_nonneg (o.ge.trans (le w ![1, b l] 0))
  have key : ∀ w : FinitePlace E, ∃ β, e * log (⨆ i, w (γ i)) ≤ log (⨆ i, w (s i)) + e * (log (w (j β)) -
      if ∃ i, w (v β i) ≠ 1 then log (E291425.hermitian_norm w) else 0) - (e + 1) * log (w N) + e * ∑ l, log (⨆ i, w (![1, b l] i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := sup_weight_positive w p ha
    have pb := sup_weight_positive w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h1, h2⟩ := hf w i
    rw [← m] at pa ⊢
    have ring_int_embedding := p _ (h0 β).1
    have u := mul_le_mul_of_nonneg_left (le w s k) (pow_pos ring_int_embedding e).le
    have g1 := log_le_log (mul_pos (p _ theta_nonvanishing_bound) (pow_pos pa e)) (h1.trans u)
    rw [log_mul (p _ theta_nonvanishing_bound).ne' (pow_pos pa e).ne', log_mul (pow_pos ring_int_embedding e).ne' pb.ne', log_pow, log_pow] at g1
    have s_eq_lam := mul_le_mul_of_nonneg_left (log_nonpos (p _ theta_nonvanishing_bound).le (finite_place_bounded_by_one_reduction_valuation_roth w N)) poly_f
    have pointwise_subset_of_family_eq := mul_nonneg poly_f (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => t0 w (map_one w) l)
    refine ⟨β, ?_⟩
    split_ifs with c
    swap
    · linarith
    by_cases c1 : w N = 1
    swap
    · have := mul_le_mul_of_nonneg_left (distance_p1X_2L w theta_nonvanishing_bound (y := 1) (((finite_place_bounded_by_one_reduction_valuation_roth w N).lt_of_ne c1).trans_eq (map_one w).symm)) poly_f
      rw [map_one, log_one] at this
      linarith
    by_cases c2 : ∀ l, w (b l) ≤ 1
    · obtain ⟨ξ, x⟩ := hb w c2
      have q := ((h2 c1).resolve_left fun a => c.elim fun l n => n (a l)).trans_le u
      rw [x] at pb q ⊢
      rw [← mul_pow, ← map_mul] at q
      have := mul_le_mul_of_nonneg_left (distance_p1X_2L w (FinitePlace.pos_iff.1 pa) (lt_of_pow_lt_pow_left₀ e (apply_nonneg w _) q)) poly_f
      rw [map_mul, log_mul ring_int_embedding.ne' ((pow_ne_zero_iff e0.ne').1 pb.ne')] at this
      rw [log_pow, c1, log_one]
      linarith
    · obtain ⟨l, n⟩ := not_forall.1 c2
      have a := distance_p1X_2L w one_ne_zero (y := b l) ((map_one w).trans_lt (not_le.1 n))
      rw [map_one, log_one, add_zero] at a
      have := mul_le_mul_of_nonneg_left (a.trans ((log_le_log (one_pos.trans (not_le.1 n)) (le w ![1, b l] 1)).trans
        (Finset.single_le_sum (fun l _ => t0 w (map_one w) l) (Finset.mem_univ l)))) poly_f
      linarith
  have inf : ∀ w : InfinitePlace E, ∃ β, e * (w.mult * log (⨆ i, w (γ i))) ≤ w.mult * log N + e * (w.mult * log (w (j β))) +
      w.mult * log (⨆ i, w (s i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => InfinitePlace.pos_iff.2
    have pa := sup_weight_positive w p ha
    have pb := sup_weight_positive w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h⟩ := hi w i
    rw [← m] at pa ⊢
    have ring_int_embedding := p _ (h0 β).1
    have g := log_le_log (pow_pos pa e) (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le w s k) (pow_pos ring_int_embedding e).le)
      N.cast_nonneg))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) pb.ne', log_pow, log_pow] at g
    exact ⟨β, by linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg w.mult)]⟩
  choose β hβ using key
  choose α hα using inf
  obtain ⟨fa, a_prime_decomposition⟩ := log_height_decomposition_reduction_valuation_roth ha
  obtain ⟨fb, b_prime_decomposition⟩ := log_height_decomposition_reduction_valuation_roth hs
  have fourier_coefficient := fun l => log_height_decomposition_reduction_valuation_roth (x := ![1, b l]) fun z => one_ne_zero (congrFun z 0)
  have fj := Filter.eventually_cofinite.1 (unit_at_cofinite_places_reduction_valuation_roth j v h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union (fj.union (finite_nonunit_places theta_nonvanishing_bound))).union (Set.finite_iUnion fun l => (fourier_coefficient l).1)).exists_finset
  have denominator_bound_bound_expression_positivity := product_formula_logs_reduction_valuation_roth theta_nonvanishing_bound
  have moment_generating_function := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at a_prime_decomposition
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at b_prime_decomposition
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, log_one]))))] at denominator_bound_bound_expression_positivity
  rw [height_correction_sum, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at moment_generating_function
  replace moment_generating_function : ∑ w : InfinitePlace E, w.mult * log (w (j (α w))) +
    ∑ w ∈ S, (log (w (j (β w))) - if ∃ i, w (v (β w) i) ≠ 1 then log (E291425.hermitian_norm w) else 0) ≤ finrank ℚ E * C := by convert moment_generating_function
  have aeval_tower_composition_algebra_tower_analytic_eval : ∑ w ∈ S, ∑ l, log (⨆ i, w (![1, b l] i)) ≤ ∑ l, logHeight ![1, b l] := Finset.sum_comm.trans_le (Finset.sum_le_sum fun l _ => by
    rw [(fourier_coefficient l).2, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inr (Set.mem_iUnion.2 ⟨l, h⟩))]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (t0 w (map_one w) l)))
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun w _ => hα w
  have main_theorem_chain_2_main_implication_chains : ∑ w : InfinitePlace E, (w.mult : ℝ) = finrank ℚ E := by rw [← InfinitePlace.sum_mult_eq]; push_cast; rfl
  have infinite_place_nat_eq_id : ∀ w : InfinitePlace E, w N = N := fun w => by rw [← w.norm_embedding_eq]; simp
  simp only [infinite_place_nat_eq_id] at denominator_bound_bound_expression_positivity
  rw [← Finset.sum_mul, main_theorem_chain_2_main_implication_chains, add_eq_zero_iff_neg_eq] at denominator_bound_bound_expression_positivity
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← denominator_bound_bound_expression_positivity] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, main_theorem_chain_2_main_implication_chains] at s2
  simp only [height_chain_conjectures.log_house]
  rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ d0, add_mul, mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ d0.ne',
    div_mul_cancel₀ _ d0.ne', a_prime_decomposition, b_prime_decomposition]
  linarith [mul_le_mul_of_nonneg_left moment_generating_function poly_f, mul_le_mul_of_nonneg_left aeval_tower_composition_algebra_tower_analytic_eval poly_f,
    mul_le_mul_of_nonneg_left (le_max_left C 0) (mul_nonneg poly_f d0.le),
    mul_le_mul_of_nonneg_left (log_le_self N.cast_nonneg) (mul_nonneg (add_nonneg poly_f zero_le_two) d0.le),
    mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 e0 : (1 : ℝ) ≤ e) (mul_nonneg d0.le N.cast_nonneg)]
end parametrization_bound_main_framework.jordan_homomorphism_decomposition
