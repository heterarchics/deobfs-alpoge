module
public import Proofs.valuation_decomposition_cells
import Proofs.height_finite_place_bounds
import Proofs.finite_place_log_support

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
open NumberField Height Module MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {F : Type} [Field F] [NumberField F]

theorem logHeight_map_le (z : Fin (r + 1) → F) (c : S → F) : logHeight z ≤ logHeight (evaluate_point z c) := by
  have h : z = evaluate_point z c ∘ fun l => stab_sup_pi S r (l, none) := by
    funext l
    simp [evaluate_point, evaluate_tag]
  calc logHeight z = logHeight (evaluate_point z c ∘ fun l => stab_sup_pi S r (l, none)) := congrArg _ h
    _ ≤ logHeight (evaluate_point z c) := logHeight_comp_le _ _

private theorem finite_place_sum_le_logHeight (x : F) :
    ∑ᶠ w : FinitePlace F, (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hpos := valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite x
  have hfin : ∑ᶠ w : FinitePlace F,
      (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
    refine finsum_le_finsum (hpos.subset fun w hw => ?_) hpos fun w => ?_
    · have h1 : 1 < w x := by
        by_contra h
        exact hw (if_neg h)
      exact ne_of_gt (lt_of_lt_of_le (Real.log_pos h1) (le_max_right _ _))
    · split_ifs with h
      · exact (valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.finite_place_log_bound_above w h).trans (le_max_right _ _)
      · exact Real.posLog_nonneg
  linarith

private theorem exists_unit_or_inverse_exceeds_one {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) (ω' : gluing_data_structure_derivation_height_main ρ') (hΛ : ω'.Λ = neighborhood_filter_valuation_decomposition_conditions ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (w : FinitePlace F)
    (hY : ∀ o, ω'.Λ o = ∅ → ∃ j, w (evaluate_point z c o) < w (evaluate_point z c j))
    (hz : ¬ ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) :
    ∃ s, 1 < w (c s) ∨ 1 < w (c s)⁻¹ ∨ 1 < w (1 - c s)⁻¹ := by
  push_neg at hz
  obtain ⟨o, ho, hmax⟩ := hz
  have h_lambda_nonneg_2 : ω'.Λ (stab_sup_pi S r (o, none)) = ∅ := by
    rw [hΛ]
    ext j'
    simp [neighborhood_filter_valuation_decomposition_conditions, ho]
  obtain ⟨j, hj⟩ := hY _ h_lambda_nonneg_2
  have v_none_eq_x : evaluate_tag c (none : cell_type_valuation_decomposition_conditions S) = 1 := rfl
  simp only [evaluate_point, Equiv.symm_apply_apply, v_none_eq_x, mul_one, map_mul] at hj
  have boolean_component_weight : 1 < w (evaluate_tag c ((stab_sup_pi S r).symm j).2) := by
    by_contra h
    push_neg at h
    have := mul_le_mul (hmax ((stab_sup_pi S r).symm j).1) h (by positivity) (by positivity)
    linarith
  generalize ((stab_sup_pi S r).symm j).2 = κ at boolean_component_weight
  rcases κ with _ | ⟨s, t⟩
  · simp [evaluate_tag] at boolean_component_weight
  refine ⟨s, ?_⟩
  fin_cases t
  · simp [evaluate_tag] at boolean_component_weight
    exact Or.inl boolean_component_weight
  · simp [evaluate_tag] at boolean_component_weight
    exact Or.inr (Or.inl (by simpa using boolean_component_weight))
  · simp [evaluate_tag] at boolean_component_weight
    have hle := FinitePlace.add_le w 1 (-c s)
    rw [← sub_eq_add_neg, map_one, map_neg_eq_map] at hle
    rcases lt_max_iff.1 (lt_of_lt_of_le boolean_component_weight hle) with h | h
    · exact absurd h (lt_irrefl 1)
    · exact Or.inl h
  · simp [evaluate_tag] at boolean_component_weight
    exact Or.inr (Or.inr (by simpa using boolean_component_weight))

private theorem place_sum_comparison {ι : Type} [Fintype ι] (forcing_index_type transcendence_degree_inequalities : FinitePlace F → Prop)
    {imaginary_part_det : DecidablePred forcing_index_type} {decode_integer_from_nat : DecidablePred transcendence_degree_inequalities} (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (h_y_lt_im : ∀ w, transcendence_degree_inequalities w → forcing_index_type w) (yz_snd_ne_zero : ∀ w, forcing_index_type w → transcendence_degree_inequalities w ∨ ∃ i, 1 < w (x i)) {B : ℝ}
    (hB : ∑ i, logHeight₁ (x i) ≤ B) :
    ∑ᶠ w, (if forcing_index_type w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ᶠ w, (if transcendence_degree_inequalities w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + B := by
  have hN : ∀ w : FinitePlace F, 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_pos <| by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, {w : FinitePlace F | 1 < w (x i)}.Finite := fun i =>
    (FinitePlace.hasFiniteMulSupport (hx i)).subset fun w hw => ne_of_gt hw
  have hH : 0 ≤ ∑ i, logHeight₁ (x i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  by_cases hfin : {w | transcendence_degree_inequalities w}.Finite
  swap
  · have hinf : (Function.support fun w : FinitePlace F =>
        if forcing_index_type w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Infinite := fun h =>
      hfin (h.subset fun w hw => by
        simp only [Function.mem_support]
        rw [if_pos (h_y_lt_im w hw)]
        exact (hN w).ne')
    rw [finsum_of_infinite_support hinf]
    exact add_nonneg (finsum_nonneg fun w => ite_nonneg (hN w).le le_rfl) (hH.trans hB)
  have h_support_finite_4 : ({w | transcendence_degree_inequalities w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}).Finite :=
    hfin.union (Set.finite_iUnion house_one_le_one_house_function_and_theta_polynomials)
  have hsub : ∀ (Q : FinitePlace F → Prop) [DecidablePred Q],
      (∀ w, Q w → w ∈ {w | transcendence_degree_inequalities w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}) →
      (Function.support fun w => if Q w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
        h_support_finite_4.toFinset := by
    intro Q _ hQ w hw
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw (if_neg fun hq => h (hQ w hq))
  have h_covering_4 : ∀ w, forcing_index_type w → w ∈ {w | transcendence_degree_inequalities w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)} := fun w hw =>
    (yz_snd_ne_zero w hw).elim Or.inl fun ⟨i, hi⟩ => Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hi : ∀ i, ∑ w ∈ h_support_finite_4.toFinset,
      (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤ logHeight₁ (x i) := by
    intro i
    rw [← finsum_eq_sum_of_support_subset _ (hsub (fun w => 1 < w (x i)) fun w hw => Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))]
    exact finite_place_sum_le_logHeight (x i)
  rw [finsum_eq_sum_of_support_subset _ (hsub forcing_index_type h_covering_4),
    finsum_eq_sum_of_support_subset _ (hsub transcendence_degree_inequalities fun w hw => Or.inl hw)]
  calc ∑ w ∈ h_support_finite_4.toFinset, (if forcing_index_type w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ w ∈ h_support_finite_4.toFinset, ((if transcendence_degree_inequalities w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hs : 0 ≤ ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
          Finset.sum_nonneg fun i _ => ite_nonneg (hN w).le le_rfl
        have norm_nonneg_z : 0 ≤ if transcendence_degree_inequalities w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 :=
          ite_nonneg (hN w).le le_rfl
        by_cases hY : forcing_index_type w
        · rw [if_pos hY]
          rcases yz_snd_ne_zero w hY with hz | ⟨i, hxi⟩
          · rw [if_pos hz]
            linarith
          · have h1 := Finset.single_le_sum
              (f := fun j => if 1 < w (x j) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
              (fun j _ => ite_nonneg (hN w).le le_rfl) (Finset.mem_univ i)
            simp only [if_pos hxi] at h1
            linarith
        · rw [if_neg hY]
          exact add_nonneg norm_nonneg_z hs
    _ = ∑ w ∈ h_support_finite_4.toFinset, (if transcendence_degree_inequalities w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, ∑ w ∈ h_support_finite_4.toFinset,
            (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add le_rfl ((Finset.sum_le_sum fun i _ => hi i).trans hB)

theorem height_bound_under_map_valuation_decomposition_conditions {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) (ω' : gluing_data_structure_derivation_height_main ρ') (hΛ : ω'.Λ = neighborhood_filter_valuation_decomposition_conditions ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) :
    ω'.restricted_log_height_good_points_derivations (evaluate_point z c) ≤
      ω.restricted_log_height_good_points_derivations z + ∑ s, (3 * logHeight₁ (c s) + finrank ℚ F * Real.log 2) := by
  have hc' : ∀ s, 1 - c s ≠ 0 := fun s h => hc1 s (sub_eq_zero.1 h).symm
  have h_y_lt_im : ∀ w : FinitePlace F, (∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) →
      ∀ o, ω'.Λ o = ∅ → ∃ j, w (evaluate_point z c o) < w (evaluate_point z c j) := by
    intro w hw o' ho'
    rw [hΛ] at ho'
    have h2 : ((stab_sup_pi S r).symm o').2 = none := by
      by_contra h
      have hm : o' ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ o' := by simp [neighborhood_filter_valuation_decomposition_conditions, h]
      rw [ho'] at hm
      simp at hm
    have h1 : ω.Λ ((stab_sup_pi S r).symm o').1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm' : stab_sup_pi S r (m, none) ∈ neighborhood_filter_valuation_decomposition_conditions ω.Λ o' := by simp [neighborhood_filter_valuation_decomposition_conditions, hm, h2]
      rw [ho'] at hm'
      simp at hm'
    obtain ⟨j, hj⟩ := hw _ h1
    refine ⟨stab_sup_pi S r (j, none), ?_⟩
    simp only [evaluate_point, Equiv.symm_apply_apply, h2]
    simpa [evaluate_tag] using hj
  rw [schmidt_bunnell_jacobian.omega_as_finite_place_sum ω', schmidt_bunnell_jacobian.omega_as_finite_place_sum ω]
  refine place_sum_comparison (fun w => ∀ o, ω'.Λ o = ∅ → ∃ j, w (evaluate_point z c o) < w (evaluate_point z c j))
    (fun w => ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j))
    (fun p : S × Fin 3 => ![c p.1, (c p.1)⁻¹, (1 - c p.1)⁻¹] p.2) ?_ h_y_lt_im ?_ ?_
  · rintro ⟨s, i⟩
    fin_cases i <;> simp [hc0 s, hc' s]
  · intro w hw
    by_cases hz : ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)
    · exact Or.inl hz
    · obtain ⟨s, hs⟩ := exists_unit_or_inverse_exceeds_one ω ω' hΛ z c w hw hz
      right
      rcases hs with h | h | h
      · exact ⟨(s, 0), by simpa using h⟩
      · exact ⟨(s, 1), by simpa using h⟩
      · exact ⟨(s, 2), by simpa using h⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := logHeight₁_sub_le (1 : F) (c s)
    rw [logHeight₁_one, NumberField.totalWeight_eq_finrank] at h1
    simp [Fin.sum_univ_three, logHeight₁_inv]
    linarith

end valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
