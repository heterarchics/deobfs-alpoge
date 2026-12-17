import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace root_separation_main

lemma finite_place_integer_bound_valuation_bounds_and_contradictions {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have frame_derivative_formula : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact frame_derivative_formula.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma positive_discriminant_bound_finite_place_root_separation (m : ℤ) : 0 < max_distance m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma splits_implies_roots_exist {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, splits_as_linear_factors f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have total_coeff_degree : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← total_coeff_degree, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold splits_as_linear_factors
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma root_embedding_surjective {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : splits_as_linear_factors f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨kernel_nonzero, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact kernel_nonzero (Polynomial.map_zero _)
  have is_unit_preserved_under_ring_map : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, is_unit_preserved_under_ring_map, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at homogeneous_form_eval_diophantine_approximation_main_2
  rcases mul_eq_zero.mp homogeneous_form_eval_diophantine_approximation_main_2 with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (factorial_smul_divided_power : discriminant_formula_conjecture) (local_hypothesis_2 : conductor_properties_conjecture)
    (ε e_base_sequence : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (gauss_valuation_on_polynomials : ∀ (eval_mv_poly_times_discriminant_power : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      eval_mv_poly_times_discriminant_power.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        pairwise_difference_log_height α / finrank ℚ E ≤
          (1 + ε) * (sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds eval_mv_poly_times_discriminant_power w} + Real.log |(NumberField.discr ℚ : ℝ)|) + e_base_sequence)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), splits_as_linear_factors f α →
      w (q : E) ≤ max_pairwise_difference w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (derivation_pair_in_closure total_scale : ℂ) (coordinate_satisfies_H : derivation_pair_in_closure ∈ f.rootSet ℂ)
    (hz2 : total_scale ∈ f.rootSet ℂ) :
    ‖derivation_pair_in_closure - total_scale‖ ≤ Real.exp e_base_sequence * max_distance (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have delta_bound_hypothesis := positive_discriminant_bound_finite_place_root_separation (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (derivation_pair_in_closure - total_scale)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos delta_bound_hypothesis _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp coordinate_satisfies_H).1 (Polynomial.map_zero _)
  have h_poly_coeff_nonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero
  have h_pow_le_e : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := splits_implies_roots_exist f hs
  have int_algebra_map_injective : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have algebra_map_injective_4 : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, h_divisor_2⟩ := factorial_smul_divided_power ℤ E f f.natDegree α rational_in_zmultiples_implies_zero hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with h_p_def_4
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ int_algebra_map_injective] at h_divisor_2
    exact hD h_divisor_2
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra kernel_nonzero
    apply hP
    rcases lt_or_gt_of_ne kernel_nonzero with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set eval_mv_poly_times_discriminant_power : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with h_eval_def
  have lin_indep : eval_mv_poly_times_discriminant_power.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [h_poly_coeff_nonneg]
    rw [h_eval_def, Polynomial.map_mul, map_C, Polynomial.map_map, h_pow_le_e, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : eval_mv_poly_times_discriminant_power.Monic := by
    rw [Monic.def, h_eval_def, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [h_poly_coeff_nonneg]
  have h_splits_linear : splits_as_linear_factors eval_mv_poly_times_discriminant_power α := by
    rw [splits_as_linear_factors, hmonic.leadingCoeff, map_one, C_1, one_mul, lin_indep]
  obtain ⟨-, hQP⟩ := factorial_smul_divided_power ℚ E eval_mv_poly_times_discriminant_power f.natDegree α hmonic.ne_zero h_splits_linear
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have discr_formula : eval_mv_poly_times_discriminant_power.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply algebra_map_injective_4
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using h_divisor_2.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero h_poly_coeff_nonneg hD
  obtain ⟨hTfin, log_norm_bound_2⟩ := local_hypothesis_2.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds eval_mv_poly_times_discriminant_power w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (finite_place_integer_bound_valuation_bounds_and_contradictions w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := finite_place_integer_bound_valuation_bounds_and_contradictions w f.leadingCoeff
    have hb := finite_place_integer_bound_valuation_bounds_and_contradictions w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have corollary_Q : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, eval_mv_poly_times_discriminant_power, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [h_eval_def, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using finite_place_integer_bound_valuation_bounds_and_contradictions w (f.coeff i)
    · have h2 := congrArg w discr_formula
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have ht_result : sum_log_abs_norm_places {w : FinitePlace ℚ | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds eval_mv_poly_times_discriminant_power w} ≤
      Real.log (max_distance (f.leadingCoeff * f.discr)) := by
    rw [← log_norm_bound_2]
    exact (local_hypothesis_2.1 ℚ _ _).2 hTfin hsub
  have h_char_poly_div := gauss_valuation_on_polynomials eval_mv_poly_times_discriminant_power α hinj lin_indep
  rw [NumberField.discr_rat] at h_char_poly_div
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at h_char_poly_div
  have log_bound_5 : pairwise_difference_log_height α / finrank ℚ E ≤
      (1 + ε) * Real.log (max_distance (f.leadingCoeff * f.discr)) + e_base_sequence := by
    have : (1 + ε) * sum_log_abs_norm_places {w : FinitePlace ℚ | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds eval_mv_poly_times_discriminant_power w} ≤
        (1 + ε) * Real.log (max_distance (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left ht_result (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : pairwise_difference_log_height α = Real.log (mulHeight x) := rfl
  have pos_log_bound : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖derivation_pair_in_closure - total_scale‖ := by
    intro v
    obtain ⟨i, hi⟩ := root_embedding_surjective f α hα v.embedding derivation_pair_in_closure coordinate_satisfies_H
    obtain ⟨j, hj⟩ := root_embedding_surjective f α hα v.embedding total_scale hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := pos_log_bound v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have h_q_exists_10 : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, h_q_exists_10, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have h_elimination_bound : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero h_q_exists_10), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at h_elimination_bound
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have h_eval_eq_13 : max_pairwise_difference w.1 α = w (x p) := hp.symm
    rw [h_eval_eq_13] at hwq
    have h_q_ne_zero_3 : 0 < w (q : E) := w.1.pos h_q_exists_10
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ h_q_ne_zero_3, mul_one]
    exact hwq
  have gauss_theta_result : (‖derivation_pair_in_closure - total_scale‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := pos_log_bound v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have log_bound_2 : (‖derivation_pair_in_closure - total_scale‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [h_elimination_bound]
    refine gauss_theta_result.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have term_yadlve : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have pos_power_term : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have nonvanishing_log_representation := Real.log_le_log (by positivity) log_bound_2
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) pos_power_term.ne', Real.log_pow] at nonvanishing_log_representation
  rw [hdiff, div_le_iff₀ hn] at log_bound_5
  set L := Real.log (max_distance (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + e_base_sequence with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖derivation_pair_in_closure - total_scale‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖derivation_pair_in_closure - total_scale‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ term_yadlve.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 term_yadlve
  rw [Real.rpow_def_of_pos delta_bound_hypothesis, Real.rpow_def_of_pos pos_power_term, ← Real.exp_add, ← Real.exp_add]
  calc ‖derivation_pair_in_closure - total_scale‖ = Real.exp (Real.log ‖derivation_pair_in_closure - total_scale‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end root_separation_main


theorem root_separation_main : implication_root_separation_main := by
  intro factorial_smul_divided_power local_hypothesis_2 gauss_valuation_on_polynomials d ε hε
  obtain ⟨e_base_sequence, hB0⟩ := gauss_valuation_on_polynomials d 1 ε hε
  refine ⟨Real.exp e_base_sequence, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw derivation_pair_in_closure coordinate_satisfies_H total_scale hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact root_separation_main.bound factorial_smul_divided_power local_hypothesis_2 ε e_base_sequence hε f N q
    (fun eval_mv_poly_times_discriminant_power α => hB0 ℚ E (by simp) eval_mv_poly_times_discriminant_power α) hD hN hq (hw E) hs derivation_pair_in_closure total_scale coordinate_satisfies_H hz2

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
