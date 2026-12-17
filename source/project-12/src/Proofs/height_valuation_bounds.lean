import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace main_theorem_8

theorem log_height_bound_for_specific_vector (F : Type) [Field F] [NumberField F] :
    logHeight ![(1 : F), -2, 2, 2] ≤ finrank ℚ F * Real.log 2 := by
  have h1 : ![(1 : F), -2, 2, 2] = (![-1, 1] ∘ ![1, 0, 1, 1]) * (![2, 1] ∘ ![1, 0, 0, 0]) := by
    ext j; fin_cases j <;> simp
  have h2 : logHeight ![(-1 : F), 1] = 0 := by
    rw [← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]
  have h3 : logHeight ![(2 : F), 1] ≤ finrank ℚ F * Real.log 2 := by
    rw [← logHeight₁_eq_logHeight]
    have := logHeight₁_sum_le (K := F) (Finset.univ : Finset (Fin 2)) (fun _ => 1)
    simp [totalWeight_eq_finrank] at this
    exact this
  rw [h1]
  refine (logHeight_mul_le _ _).trans ?_
  have := logHeight_comp_le ![(1 : Fin 2), 0, 1, 1] ![(-1 : F), 1]
  have := logHeight_comp_le ![(1 : Fin 2), 0, 0, 0] ![(2 : F), 1]
  linarith

theorem ackermann_growth_inequality (d : ℕ) : d + ack 13 28 * d + ack 13 (d + 28) ≤ ack 13 (d + 29) := by
  have e : ack 13 (d + 29) = ack 12 (ack 13 (d + 28)) := ack_succ_succ 12 (d + 28)
  set A := ack 13 (d + 28)
  have h1 : (ack 9 A + 1) ^ 2 ≤ ack 12 A := ack_add_one_sq_lt_ack_add_three 9 A
  have h2 : A < ack 9 A := lt_ack_right 9 A
  have h3 : ack 13 28 ≤ A := ack_mono_right 13 (by omega)
  have h4 : d + 28 < A := lt_ack_right 13 (d + 28)
  rw [e]
  nlinarith


theorem height_one_spectrum_subadditivity {F : Type} [Field F] [NumberField F] {P Q R : HeightOneSpectrum (𝓞 F) → Prop}
    (hQ : {v | Q v}.Finite) (hR : {v | R v}.Finite) (h : ∀ v, P v → Q v ∨ R v) :
    fiber_card P ≤ fiber_card Q + fiber_card R := by
  classical
  have hP : {v | P v}.Finite := (hQ.union hR).subset fun v boolean_component_weight => h v boolean_component_weight
  have e : ∀ (S : HeightOneSpectrum (𝓞 F) → Prop) (hS : {v | S v}.Finite),
      fiber_card S = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal) := fun S hS =>
    finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal)) hS
  rw [e P hP, e Q hQ, e R hR]
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    fun v => Real.log_natCast_nonneg _
  calc ∑ v ∈ hP.toFinset, Real.log (Ideal.absNorm v.asIdeal)
      ≤ ∑ v ∈ hQ.toFinset ∪ hR.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hnn v
        intro v boolean_component_weight
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union] at boolean_component_weight ⊢
        exact h v boolean_component_weight
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        have := Finset.sum_nonneg fun v (_ : v ∈ hQ.toFinset ∩ hR.toFinset) => hnn v
        linarith

theorem nonunit_valuation_set_is_finite {F : Type} [Field F] [NumberField F] {k : F} (hk : k ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F k ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) k).union
    (HeightOneSpectrum.Support.finite (𝓞 F) k⁻¹)).subset fun v boolean_component_weight => ?_
  simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_union] at boolean_component_weight ⊢
  rcases lt_or_gt_of_ne boolean_component_weight with h | h
  · right
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hk, h⟩
  · left; exact h

theorem height_one_spectrum_2adic_bound {F : Type} [Field F] [NumberField F] :
    fiber_card (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1) ≤ finrank ℚ F * Real.log 2 := by
  classical
  have hT := nonunit_valuation_set_is_finite (F := F) (k := 2) two_ne_zero
  rw [show fiber_card (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1) = _ from
    finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal)) hT]
  set T := hT.toFinset
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v
    exact_mod_cast (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot))
  rw [← Real.log_prod (fun v _ => hpos v)]
  have hdvd : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(2 : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro v _ w _ hvw
      exact Ideal.isCoprime_iff_sup_eq.mpr (v.isMaximal.coprime_of_ne w.isMaximal
        fun h => hvw (HeightOneSpectrum.ext h))
    · intro v boolean_component_weight
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at boolean_component_weight
      apply (HeightOneSpectrum.valuation_lt_one_iff_dvd (K := F) v (2 : 𝓞 F)).mp
      have h2 : v.valuation F ((2 : 𝓞 F) : F) = v.valuation F 2 := by
        congr 1
      have h1 := HeightOneSpectrum.valuation_le_one (K := F) v (2 : 𝓞 F)
      rw [h2] at h1 ⊢
      exact lt_of_le_of_ne h1 boolean_component_weight
  have hd := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_singleton, show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank] at hd
  have hn := Nat.le_of_dvd (by simp) hd
  have hn' : ((∏ v ∈ T, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ (2 : ℝ) ^ finrank ℚ F := by
    exact_mod_cast (by simpa using hn)
  rw [← Real.log_pow]
  push_cast at hn'
  exact Real.log_le_log
    (Finset.prod_pos fun v _ => lt_of_le_of_ne (by positivity) (hpos v).symm) hn'


theorem logHeight_monotone_under_surjective_map {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (f : Fin 4 → Fin 4)
    (h : ∀ j, x j ≠ 0 → ∃ k, f k = j) : logHeight x ≤ logHeight (x ∘ f) := by
  rw [logHeight_eq_logHeight_restrict_support]
  have e : (fun i : x.support => x i.val) =
      (x ∘ f) ∘ fun i : x.support => (h i.val (Function.mem_support.mp i.prop)).choose := by
    funext i
    simp [(h i.val (Function.mem_support.mp i.prop)).choose_spec]
  rw [e]
  exact logHeight_comp_le _ _

theorem valuation_of_transformed_triple {F : Type} [Field F] [CharZero F] (ta tb cartan_element_bracket_action : F) (hypotheses_imply_all_satisfying : ta ≠ 0) (product_valuation_bound_relation_valuation_construction : tb ≠ 0)
    (hte : cartan_element_bracket_action ≠ 0) (hs : ta + tb + cartan_element_bracket_action = 0) (hab : ta ≠ tb) (hae : ta ≠ cartan_element_bracket_action) :
    good_four_tuple ![2 * ta, -ta, tb, cartan_element_bracket_action] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]; linear_combination hs
  · intro j; fin_cases j <;> simp [hypotheses_imply_all_satisfying, product_valuation_bound_relation_valuation_construction, hte]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | (exact fun h => hypotheses_imply_all_satisfying (by linear_combination h))
    | (exact fun h => hae (by linear_combination h - hs))
    | (exact fun h => hab (by linear_combination h - hs))
    | (exact fun h => hab (by linear_combination -h))
    | (exact fun h => hae (by linear_combination -h))
    | (exact fun h => hypotheses_imply_all_satisfying (by linear_combination hs - h))

theorem logHeight_bound_transformed_vector {F : Type} [Field F] [NumberField F] (c : Fin 4 → F) 
    (a b e : Fin 4) :
    logHeight (![2 * c a, -c a, c b, c e])⁻¹ ≤ logHeight c⁻¹ + finrank ℚ F * Real.log 2 := by
  have h : (2 : F) • (![2 * c a, -c a, c b, c e])⁻¹ =
      ![(1 : F), -2, 2, 2] * (c⁻¹ ∘ ![a, a, b, e]) := by
    ext j; fin_cases j <;> simp; field_simp
  rw [← logHeight_smul_eq_logHeight _ (two_ne_zero : (2 : F) ≠ 0), h]
  have := logHeight_mul_le ![(1 : F), -2, 2, 2] (c⁻¹ ∘ ![a, a, b, e])
  have := logHeight_comp_le ![a, a, b, e] c⁻¹
  have := log_height_bound_for_specific_vector F
  linarith

theorem combined_construction (hD : circuit_complexity_encoding) {F : Type} [Field F] [NumberField F] {N : ℕ} (hN : 7 ≤ N)
    (n_def_eq : N ≠ 8) {c x : Fin 4 → F} (hc : ∀ i, c i ≠ 0) (a b e : Fin 4)
    (hcov : ∀ j, x j ≠ 0 → j = a ∨ j = b ∨ j = e) (ha : c a * x a ^ N ≠ 0)
    (hb : c b * x b ^ N ≠ 0) (he : c e * x e ^ N ≠ 0)
    (hs : c a * x a ^ N + c b * x b ^ N + c e * x e ^ N = 0)
    (hab : c a * x a ^ N ≠ c b * x b ^ N) (hae : c a * x a ^ N ≠ c e * x e ^ N) :
    scaled_log_height_bound 29 N c x := by
  set f : Fin 4 → Fin 4 := ![a, a, b, e] with hf
  set c' : Fin 4 → F := ![2 * c a, -c a, c b, c e] with hc'
  have hP : good_four_tuple fun j => c' j * (x ∘ f) j ^ N := by
    have : (fun j => c' j * (x ∘ f) j ^ N) =
        ![2 * (c a * x a ^ N), -(c a * x a ^ N), c b * x b ^ N, c e * x e ^ N] := by
      ext j; fin_cases j <;> (simp [c', f]; try ring)
    rw [this]
    exact valuation_of_transformed_triple _ _ _ ha hb he hs hab hae
  have hH := hD F N hN n_def_eq c' (x ∘ f) hP
  unfold scaled_log_height_bound at hH ⊢
  have h1 : logHeight x ≤ logHeight (x ∘ f) := by
    refine logHeight_monotone_under_surjective_map x f fun j hj => ?_
    rcases hcov j hj with h | h | h
    · exact ⟨0, by simp [f, h]⟩
    · exact ⟨2, by simp [f, h]⟩
    · exact ⟨3, by simp [f, h]⟩
  have h2 := logHeight_bound_transformed_vector c a b e
  have hfin : {v : HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite := by
    rw [Set.ofPred_exists]
    exact Set.finite_iUnion fun i => nonunit_valuation_set_is_finite (hc i)
  have h3 : (fiber_card fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c' i) ≠ 1) ≤
      (fiber_card fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        fiber_card fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1 := by
    refine height_one_spectrum_subadditivity hfin (nonunit_valuation_set_is_finite two_ne_zero) fun v boolean_component_weight => ?_
    obtain ⟨i, hi⟩ := boolean_component_weight
    by_contra hcon
    push Not at hcon
    apply hi
    fin_cases i <;> simp [c', hcon.1, hcon.2]
  have h4 := height_one_spectrum_2adic_bound (F := F)
  have h5 : ((finrank ℚ F : ℕ) : ℝ) + (ack 13 28 : ℕ) * (finrank ℚ F : ℕ) +
      (ack 13 (finrank ℚ F + 28) : ℕ) ≤ (ack 13 (finrank ℚ F + 29) : ℕ) := by
    exact_mod_cast ackermann_growth_inequality (finrank ℚ F)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ (ack 13 28 : ℕ) := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hx : (N : ℝ) * logHeight x ≤ N * logHeight (x ∘ f) := mul_le_mul_of_nonneg_left h1 valuation_bound_submodule_2
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := by nlinarith
  have h_one_le_pow : ((ack 13 28 : ℕ) : ℝ) * (fiber_card fun v : HeightOneSpectrum (𝓞 F) => ∃ i,
      v.valuation F (c' i) ≠ 1) ≤ (ack 13 28 : ℕ) * ((fiber_card fun v : HeightOneSpectrum (𝓞 F) =>
        ∃ i, v.valuation F (c i) ≠ 1) + finrank ℚ F) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have sieve_nonzero_cond : ((ack 13 (finrank ℚ F + 29) : ℕ) - (ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) * 1 ≤
      ((ack 13 (finrank ℚ F + 29) : ℕ) - (ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) *
        (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_left hdisc ?_
    nlinarith
  nlinarith

theorem matrix_selector (hD : circuit_complexity_encoding) {F : Type} [Field F] [NumberField F] {N : ℕ} (hN : 7 ≤ N)
    (n_def_eq : N ≠ 8) {c x : Fin 4 → F} (hc : ∀ i, c i ≠ 0) (p q r : Fin 4)
    (hcov : ∀ j, x j ≠ 0 → j = p ∨ j = q ∨ j = r) (hp : c p * x p ^ N ≠ 0)
    (hq : c q * x q ^ N ≠ 0) (hr : c r * x r ^ N ≠ 0)
    (hs : c p * x p ^ N + c q * x q ^ N + c r * x r ^ N = 0) : scaled_log_height_bound 29 N c x := by
  by_cases hpq : c p * x p ^ N = c q * x q ^ N
  · refine combined_construction hD hN n_def_eq hc r p q (fun j hj => ?_) hr hp hq (by linear_combination hs) ?_ ?_
    · rcases hcov j hj with h | h | h <;> simp [h]
    · intro h; apply hp; linear_combination (hs + hpq - h) / 3
    · intro h; apply hp; linear_combination (hs + 2 * hpq - h) / 3
  by_cases hpr : c p * x p ^ N = c r * x r ^ N
  · refine combined_construction hD hN n_def_eq hc q p r (fun j hj => ?_) hq hp hr (by linear_combination hs) ?_ ?_
    · rcases hcov j hj with h | h | h <;> simp [h]
    · intro h; apply hp; linear_combination (hs + hpr - h) / 3
    · intro h; apply hp; linear_combination (hs + 2 * hpr - h) / 3
  exact combined_construction hD hN n_def_eq hc p q r hcov hp hq hr hs hpq hpr

end main_theorem_8

theorem main_theorem_8 : hypothesis_chain_e_quartic_invariant_dependence_conjectures := by
  intro hD F _ _ N hN n_def_eq c x hc hsum h_lift_preserves_pair
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  by_cases h0 : ∀ i, x i ≠ 0
  · have hH := hD F N hN n_def_eq c x
      ⟨hsum, fun i => mul_ne_zero (hc i) (pow_ne_zero _ (h0 i)), h_lift_preserves_pair⟩
    unfold scaled_log_height_bound at hH ⊢
    have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have hA : ((ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) ≤ (ack 13 (finrank ℚ F + 29) : ℕ) := by
      exact_mod_cast ack_mono_right 13 (by omega)
    nlinarith
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have ht : ∀ j, j ≠ i → c j * x j ^ N ≠ 0 := by
    intro j hj h
    apply h_lift_preserves_pair j i hj
    rw [h, hi, zero_pow valuation_bound_submodule_2, mul_zero, add_zero]
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi
  · refine main_theorem_8.matrix_selector hD hN n_def_eq hc 1 2 3 (fun j hj => ?_) (ht 1 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow valuation_bound_submodule_2] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine main_theorem_8.matrix_selector hD hN n_def_eq hc 0 2 3 (fun j hj => ?_) (ht 0 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow valuation_bound_submodule_2] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine main_theorem_8.matrix_selector hD hN n_def_eq hc 0 1 3 (fun j hj => ?_) (ht 0 (by decide))
      (ht 1 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow valuation_bound_submodule_2] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine main_theorem_8.matrix_selector hD hN n_def_eq hc 0 1 2 (fun j hj => ?_) (ht 0 (by decide))
      (ht 1 (by decide)) (ht 2 (by decide))
      (by rw [hi, zero_pow valuation_bound_submodule_2] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all

end bounded_height_framework.quartic_invariant_dependence_conjectures
