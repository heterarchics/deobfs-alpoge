module
public import Proofs.patched_minor_determinant

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction

open MvPolynomial descent_data_frobenius_lifting Matrix bounded_height_framework.graded_localization_algebra valuation_ring_division_transfer

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {k : Type} [Field k] {ρ : F.extension_data_valuation_ring_integral_closure k}

theorem existence_of_frame_with_valuation_property [CharZero K] [Fintype (minor_index_type ρ)] (h₁ : away_localization_property)
    (h₂ : graded_scaling_automorphism_extension) (h₃ : twist_existence_under_scaling) (h₄ : measure_and_det_formula_under_twist) (h₅ : existence_of_good_lattice_valuation_ring_division_transfer)
    (h₆ : scale_power_two_conditions) (hg : 0 < g)
    (G : patched_algebra_data ρ (∏ a : minor_index_type ρ, a.minor_index_element) (FractionRing ρ.Red))
    (h0 : ∏ a : minor_index_type ρ, a.minor_index_element ≠ 0) : ∃ Γ : G.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data,
      (letI := G.algebra; grading_scale_condition (𝒟 := G.polynomial_dual_number_geometry) Γ) ∧
      (∀ f i, algebraMap R (adjoin_inverse_eval K _) (F.frame f i) ∈ Γ.graded_torsor_sets 1) ∧
        ∀ t, Nonempty (G.to_lifted_data.grading_automorphism Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : minor_index_type ρ, a.minor_index_element)) =
      2 ^ e * algebraMap R K (∏ a : minor_index_type ρ, a.minor_index_element) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.scale_den_power_two a.1.1
      refine ⟨d + (F.degree_field + g * F.natural_number_field), ?_⟩
      rw [minor_index_type.minor_index_element, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.polynomial_dual_number_geometry _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.scale_frame_eq f i),
    nonempty_specialization h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem main_existence_theorem_patch_matrix_derivations (h₁ : away_localization_property) (h₂ : existence_of_patched_algebra) (h₃ : diagram_isomorphism_existence)
    (h₄ : base_change_measure_transfer) (h₅ : determinant_one_under_morphism) (h₆ : graded_scaling_automorphism_extension)
    (h₇ : twist_existence_under_scaling) (h₈ : measure_and_det_formula_under_twist) (h₉ : denominator_power_in_minor_ideal) (h₁₀ : integral_element_descent)
    (h₁₁ : measure_property_transfer) (h₁₂ : linear_independence_existence_valuation_ring_division_transfer) (h₁₃ : existence_of_good_lattice_valuation_ring_division_transfer) (h_scale_power_two : scale_power_two_conditions)
    (c₁ : patch_coefficient_existence_patch_matrix_derivations_3) (c₂ : patch_matrix_compatibility) (c₃ : patch_eigenvector_property) :
    single_map_equivalence_data.char_zero_construction := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ h_final_bound_4
  classical
  obtain ⟨E₀, h_disjoint_surj_2⟩ := exists_nonzero_minor h₉ ρ.red i₀ (ρ.h_red_den_ne_zero i₀)
  let H : R := ∏ a : minor_index_type ρ, a.minor_index_element
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.minor_index_element_nonzero
  have h_alg_indep_apply : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : minor_index_type ρ, a.minor_index_element ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_disjoint_surj_2⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : minor_index_type ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.minor_index_element) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.minor_index_element), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : minor_index_type ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.minor_index_element) (hunit _ a.minor_index_element_nonzero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.minor_index_element_nonzero)).eq_iff]
  have hP := fun a : minor_index_type ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.minor_index_element _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.minor_index_element))
  have P := fun a => (hP a).some
  choose res hres using fun a => uniqueness_of_lifted_morphism h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_alg_indep_apply
    (hdvd a)
  obtain ⟨Γ, gamma_property, hΓ, hs⟩ := existence_of_frame_with_valuation_property h₁ h₆ h₇ h₈ h₁₃ h_scale_power_two hg G h_alg_indep_apply
  have h_den_dvd_h : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), h_disjoint_surj_2⟩)⟩
  have h_den_dvd : ∀ a : minor_index_type ρ, ∃ o, F.den o ∣ a.minor_index_element := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have sigma_zero_result : ∀ a : minor_index_type ρ, a.minor_index_element ≠ 0 := fun a h => a.minor_index_element_nonzero (by rw [h, map_zero])
  obtain ⟨cG, power_series_homogenized_eval⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg h_alg_indep_apply h_den_dvd_h h_final_bound_4
  choose countable_polynomial next_witness using fun a => c₁ R K E Θ g F ι Λ k ρ a.minor_index_element _ (P a) hg (sigma_zero_result a) (h_den_dvd a) h_final_bound_4
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).map_coeff_addHom w = z) →
      ∃ w, G.to_lifted_data.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, boolean_component_weight⟩ := IsLocalization.Away.surj (ρ.red (minor_index_type.minor_index_element ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) boolean_component_weight
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : extended_polynomial_valuation_conditions (F.trivial_polynomial_frame ρ) := {
    Gen := FractionRing ρ.Red
    Index := minor_index_type ρ
    Loc := Loc
    gen := G.to_lifted_data
    loc := fun a => (P a).to_lifted_data
    res := res
    cochain_map_injective := IsFractionRing.injective ρ.Red _
    nonzero_fibonacci_coefficient := hex
    jacobian_coord_is_unit := fun f => hunit _ (ρ.jacobian_nonzero f)
    split := fun a => (P a).split h₁₁
    filtered_subalgebra_def := Γ
    frame_in_filtered_alg := hΓ
    graded_unit_scaling_alg_hom := fun t => (hs t).some }
  have hcov : admissible_structure_admissible_structure_main_existence 𝒜 Λ := {
    gen := cG
    loc := countable_polynomial
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [power_series_homogenized_eval, next_witness a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    graded_unit_scaling_alg_hom := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [power_series_homogenized_eval]
      exact c₃ R K E g F ι k ρ H G Γ gamma_property h_final_bound_4.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : minor_index_type ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.minor_index_element)) := hx
    obtain ⟨y, hy⟩ := localization_lift (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.minor_index_element) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := exists_nonzero_minor h₉ (x.comp ρ.red) i hx
    let a : minor_index_type ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.minor_index_element)) := IsUnit.mk0 _ (by
      rw [minor_index_type.minor_index_element, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := localization_lift (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).integral_element_subalgebra h₁₂ y⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction
