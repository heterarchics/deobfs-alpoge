import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace cochain_module_instance

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem map_map_composition_hahn_series_coefficients_and_embeddings (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem poly_map_coeff_commutes (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [step_function_structure_matrix_step_filtration_foundations.c, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff]

theorem poly_eq_of_coefficients {C D : step_function_structure_matrix_step_filtration_foundations R g} (hg : C.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
  cases C
  cases D
  simp only [step_function_structure_matrix_step_filtration_foundations.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using this

theorem associated_unique {C D D' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} (h : C.scale_constraints μ D) (h' : C.scale_constraints μ D') :
    D = D' :=
  poly_eq_of_coefficients (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem poly_map_injective {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem unit_preserved_under_injective_map {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : step_function_structure_matrix_step_filtration_foundations R g)
    (h : (D.map ρ).sub_equiv_mapped_inductive) : D.sub_equiv_mapped_inductive := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨poly_map_injective hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [step_function_structure_matrix_step_filtration_foundations.top] using this)

theorem iso_composition_transitive (orbit_separation : chart_compatibility_under_jacobian) {C D E : step_function_structure_matrix_step_filtration_foundations R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.matroid_isomorphism D μ Φ) (h2 : D.matroid_isomorphism E ν Ψ) : C.matroid_isomorphism E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((orbit_separation R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end cochain_module_instance

theorem cochain_module_instance : pair_with_step_bound_implies_integral_closure := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' group_convolution_form _ group_action_jet_smoothness O ev μ intertwining_structured_decomposition_partition_3 opaque_X_property_from_group_data independent_on_Z
  obtain ⟨h_discrete_val_ring, log_height_rational_bound, hsurj, existence_of_differentiable_determinant_function⟩ := intertwining_structured_decomposition_partition_3
  have := h_discrete_val_ring
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have h_j_bound_5 : IsUnit (small g : O) := by
    have kernel_nonzero : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using log_height_rational_bound ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [kernel_nonzero])⟩
  obtain ⟨a, D, h_etale_chart_2, eval2_homogeneous_scaling_compatible_embedding_lifting, hnb⟩ := cells.uniform_valuation_bound_valuation_bound_construction O K (Fin r) g C C' μ hg h_j_bound_5 group_convolution_form.1 group_action_jet_smoothness
    (by
      obtain ⟨a, ha⟩ := opaque_X_property_from_group_data
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, frame_derivative_formula⟩ := independent_on_Z a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd frame_derivative_formula (not_le.mpr hy))
  obtain ⟨b, h_result_21⟩ := group_action_jet_smoothness.1 a
  obtain ⟨⟨-, h_proportionality, -, Φ₁, hΦ₁, -⟩, hc_le_n, -⟩ := id h_result_21
  obtain ⟨C'', Φ₂, -, h_phi_bound, h_is_iso_5, -, -, hn2, -⟩ :=
    (cells.height_with_iff.ring_span_char K g (C' a) h_proportionality).2.2.2.2.1 μ
  have size_l_bound : D.map (algebraMap O K) = C'' := cochain_module_instance.associated_unique eval2_homogeneous_scaling_compatible_embedding_lifting h_phi_bound
  have h_clearable_product : D.sub_equiv_mapped_inductive := cochain_module_instance.unit_preserved_under_injective_map hinj D (size_l_bound ▸ hn2 hc_le_n)
  refine ⟨D, Φ₁.trans Φ₂, h_etale_chart_2, h_clearable_product, ?_, ?_, ?_⟩
  · rw [← hsub, size_l_bound]
    simpa using cochain_module_instance.iso_composition_transitive cells.height_with_iff.jacobian_groupoid_props hΦ₁ h_is_iso_5
  ·
    intro ht_result
    have additive_surjective_kernel_lattice : maximalIdeal O = RingHom.ker ev := existence_of_differentiable_determinant_function.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq additive_surjective_kernel_lattice).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq additive_surjective_kernel_lattice) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have frame_derivative_formula : (D.map ev).good_hypotheses := ((cells.height_with_iff.ring_span_char O g D h_etale_chart_2).2.2.2.2.2.1 ℂ ev).1
    have := (cells.integrally_closed_curve ℂ g (D.map ev) hg frame_derivative_formula).2.2.2 (ResidueField O) ψ.symm ht_result
    rw [cochain_module_instance.map_map_composition_hahn_series_coefficients_and_embeddings, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have h_deg : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := eval2_homogeneous_scaling_compatible_embedding_lifting.2 j w
      rw [cochain_module_instance.poly_map_coeff_commutes, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).cardinality_delta_norm_bounds ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_proportionality.card, h_proportionality.range⟩
    obtain ⟨S, hS⟩ := hcell
    have hr_intro : D.cardinality_delta_norm_bounds = cell S := by
      rw [hS]; exact eval2_homogeneous_scaling_compatible_embedding_lifting.1
    have hdisc := hD.discr O D S h_j_bound_5 h_etale_chart_2 h_clearable_product hr_intro
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).pad_with_one co),
      (hD.triple_from_pair K C group_convolution_form _).2 ⟨b, C' a, by rw [hS]; exact h_result_21, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, h_deg]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.pad_with_one co) (Q.δ S l)) := by
        by_contra norm_sq_eq_3
        apply hl
        rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function]
        exact (IsLocalRing.mem_maximalIdeal _).2 norm_sq_eq_3
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).pad_with_one co).2 = fun i => O.subtype (D.pad_with_one co i) := by
        funext p
        simp [step_function_structure_matrix_step_filtration_foundations.pad_with_one, h_deg]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
