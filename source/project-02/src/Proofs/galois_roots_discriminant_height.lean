import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace main_theorem_23

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aeval_eq_zero_iff_fixed_point {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem bounded_equiv {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← aeval_eq_zero_iff_fixed_point h, aeval_algHom_apply, (aeval_eq_zero_iff_fixed_point h _).2 ⟨i, rfl⟩, map_zero]

theorem finrank_bound_by_natDegree [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (bounded_equiv h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (bounded_equiv h σ i).choose_spec
  have hadj : Algebra.adjoin F (Set.range β) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
  have hinj : Function.Injective φ := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro _ ⟨i, rfl⟩
    change σ (β i) = τ (β i)
    rw [hφ, hφ, hστ]
  calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Fin d → Fin d) := Nat.card_le_card_of_injective φ hinj
    _ = d ^ d := by simp


section
variable [NumberField F] [NumberField K]

theorem roots_avoid_bad_places (tensor_add_subgroup_closure : conductor_properties_conjecture) (good : discriminant_root_separation_bound) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (kernel_nonzero : f ≠ 0) (hIs : splits_as_linear_factors f β) (hinj : Function.Injective β) :
    minimal_difference_places β ⊆ gen_set_at_j K {w : FinitePlace F | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} := by
  intro v frame_derivative_formula
  obtain ⟨i, j, a, b, hij, hlt⟩ := frame_derivative_formula
  by_contra h_mem_set_6
  have hvu : v ∈ gen_set_at_j K (Set.univ : Set (FinitePlace F)) := by
    rw [(tensor_add_subgroup_closure.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have h_weight_eq : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w := by
    by_contra hg
    exact h_mem_set_6 ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β kernel_nonzero hIs hinj).2 w h_weight_eq
  have hv' : v ∈ gen_set_at_j K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l exists_compatible_beta
    have h1 := (hce v hv' k).2 l exists_compatible_beta
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem quotient_formally_unramified_five_adic_dvr_construction (good : discriminant_root_separation_bound) (formally_unramified_quotient_subalgebra : unramified_from_valuation_condition) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (kernel_nonzero : f ≠ 0) (hIs : splits_as_linear_factors f β) (hinj : Function.Injective β)
    (is_unit_preserved_under_ring_map : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have h_weight_eq : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β kernel_nonzero hIs hinj).2 w h_weight_eq
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply formally_unramified_quotient_subalgebra F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := bounded_equiv is_unit_preserved_under_ring_map σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v frame_derivative_formula i
    refine ⟨(hab v frame_derivative_formula i).1, fun j hij => ?_⟩
    have := (hab v frame_derivative_formula i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem root_sum_height_bound (tensor_add_subgroup_closure : conductor_properties_conjecture) (invariant_2 : discriminant_conductor_inequality) (good : discriminant_root_separation_bound)
    (formally_unramified_quotient_subalgebra : unramified_from_valuation_condition) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        pairwise_difference_log_height y ≤ (1 + ε) * (sum_log_abs_norm_places (minimal_difference_places y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (is_unit_preserved_under_ring_map : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    pairwise_difference_log_height β / finrank F K ≤ (1 + ε) * (sum_log_abs_norm_places {w : FinitePlace F | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have h_nat_degree_bound_3 : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), is_unit_preserved_under_ring_map]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have kernel_nonzero : f ≠ 0 := h_nat_degree_bound_3.ne_zero
  have hIs : splits_as_linear_factors f β := by
    unfold splits_as_linear_factors
    rw [h_nat_degree_bound_3.leadingCoeff, map_one, C_1, one_mul, is_unit_preserved_under_ring_map]
  obtain ⟨hfin, -⟩ := good F K d f β kernel_nonzero hIs hinj
  have total_coeff_degree := finrank_bound_by_natDegree is_unit_preserved_under_ring_map htop
  have h_aux_3 : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [h_aux_3]; exact Nat.mul_le_mul hF total_coeff_degree) β hinj
  have h2 : sum_log_abs_norm_places (minimal_difference_places β) ≤ sum_log_abs_norm_places (gen_set_at_j K {w : FinitePlace F | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}) :=
    (tensor_add_subgroup_closure.1 K _ _).2 ((tensor_add_subgroup_closure.2.2.1 F K).2.1 _ hfin) (roots_avoid_bad_places tensor_add_subgroup_closure good kernel_nonzero hIs hinj)
  have h3 := invariant_2 F K _ hfin (fun w hw => quotient_formally_unramified_five_adic_dvr_construction good formally_unramified_quotient_subalgebra kernel_nonzero hIs hinj is_unit_preserved_under_ring_map htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have log_le_log_height : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have h_log_finrank_le : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast total_coeff_degree)
  have h_extra_hypothesis_7 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [h_aux_3]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul h_extra_hypothesis_7 h_log_finrank_le log_le_log_height (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have eval_one_neg_three_sum_twelve : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have eval_one_plus_three_sum_twelve := le_abs_self B'
  have eval_zero_neg_poly_eq_t_minus_three_sq := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have eval_zero_neg_poly_eq_three_t_minus_one_sq := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end main_theorem_23

theorem main_theorem_23 : implication_chain_3_discriminant_height_main := by
  intro group_morphism_eq_of_hom_eq local_hypothesis_2 frame_condition cone_satisfaction h_unramified_in h_roots d r ε hε
  obtain ⟨B', hB'⟩ := h_roots d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have H_product_rule : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact H_product_rule.ne_zero hf.symm
  have bounded_integral_power_and_root : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (bounded_integral_power_and_root ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_injective_22 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_nonzero_c_implies : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_nonzero_c_implies]; exact separable_prod_X_sub_C_iff.2 h_injective_22))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← bounded_integral_power_and_root]
  have log_bound_2 := main_theorem_23.root_sum_height_bound local_hypothesis_2 frame_condition cone_satisfaction h_unramified_in hε hB' hF f β h_injective_22 h_nonzero_c_implies htop
  have hh : pairwise_difference_log_height α = finrank K E * pairwise_difference_log_height β := by
    unfold pairwise_difference_log_height
    rw [← group_morphism_eq_of_hom_eq K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact log_bound_2

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
