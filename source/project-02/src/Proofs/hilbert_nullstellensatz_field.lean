import Proofs.schneider_transcendence_height
import Proofs.coordinate_subsystem_ideal
import Proofs.polynomial_homogenization

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.schneider_transcendence_height.hilbert_nullstellensatz

open coordinate_subsystem_ideal_vanishing polynomial_homogenization

theorem top_intermediate_field_fg_hilbert_nullstellensatz (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem hilbert_nullstellensatz_variant (hFI : finite_solution_set_property_schneider_transcendence_height_2) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : auxiliary_polynomial_system_height_bound_transcendence k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (trivial_valuation_data Y).delta_solution_property m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, is_special_point_height_valuation_transfer Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨h_orthogonal_nilpotent, g, hg, h_remainder_21⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    rintro h
    apply h_orthogonal_nilpotent
    simp [omega_tprod, h]
  have hT : (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ : tensor_exterior_power k K p m) ≠ 0 := by
    rintro h
    apply h_orthogonal_nilpotent
    simp [omega_tprod, h]
  have h_filter_cond : f j = g i₀ * f 0 := by
    have h := h_remainder_21 i₀
    simp only [omega_tprod, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := dual_basis_of_independent Y f
  obtain ⟨G, kernel_induced_distance, hG, scaled_denominator_result, hfin⟩ := hFI k K Y (trivial_valuation_data Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (top_intermediate_field_fg_hilbert_nullstellensatz k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, polynomial_homogenization_3 (minpoly k a) (q j) (q 0),
    kernel_induced_distance + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => polynomial_homogenization_is_homogeneous _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc rational_in_zmultiples_implies_zero
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero scaled_denominator_result h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [polynomial_homogenization_eval_formula Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have h_ratio_in_oval : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, h_filter_cond]
      field_simp
    rw [h_ratio_in_oval] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra kernel_nonzero
    simp only [map_mul, map_prod] at kernel_nonzero
    have h_g_exists_2 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero)
    have H_product_rule := right_ne_zero_of_mul kernel_nonzero
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have frame_derivative_formula : ∃ y, is_special_point_height_valuation_transfer Y y ∧ aeval y G ≠ 0 ∧ (trivial_valuation_data Y).valuation_subring_condition_schneider_transcendence_height ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, h_g_exists_2, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, frame_derivative_formula, rfl⟩
    apply Finset.prod_ne_zero_iff.mp H_product_rule (v i₀) ha
    rw [polynomial_homogenization_eval_formula y _ _ _ h0, minpoly.aeval, mul_zero]

end bounded_height_framework.schneider_transcendence_height.hilbert_nullstellensatz

namespace bounded_height_framework.schneider_transcendence_height

open coordinate_subsystem_ideal_vanishing hilbert_nullstellensatz in
theorem main_result_159 : implication_chain_6_schneider_transcendence_height := by
  intro hFI k _ _ V F _ _ _ hk h_second_component_17 hspec
  apply h_second_component_17
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := core_extension_existence V
  have hc : V.mv_polynomial_var_image (ι 0) ≠ 0 := (variable_vanishes_iff_in_ideal V _).not.2 (hι 0)
  have last_component_3 : (trivial_valuation_data Y).delta_solution_property m τ f :=
    ⟨hp, hind, fun i O hO => trivial_datum_satisfies_condition Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, h_remaining_21, h_elimination_bound⟩ := hilbert_nullstellensatz_variant hFI hk Y τ f last_component_3 F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => h_remaining_21 ((aeval_vanishes_iff_rename_in_ideal V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have existence_special_eigenvector : is_special_point_height_valuation_transfer Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_not_in_ideal_3 : X i ∉ V.ideal := fun h_not_in_ideal_3 => hi (by simpa using hy.2 _ h_not_in_ideal_3)
      obtain ⟨j, rfl⟩ := hsurj i h_not_in_ideal_3
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aeval_vanishes_iff_rename_in_ideal V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact h_elimination_bound (y ∘ ι) existence_special_eigenvector

end bounded_height_framework.schneider_transcendence_height
