import Proofs.hahn_series_algebra_map
import Proofs.cell_complex_implication_chain

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation

open integral_covering_and_lifting.germ_structure_main_theorem
open integral_covering_and_lifting.germ_structure_main_theorem Set Cone integral_covering_and_lifting
open scoped LaurentSeries

namespace polynomial_map_coefficients

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem hahn_map_composition (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem map_map_composition_hahn_series_coefficients_and_embeddings (D : extended_curve_data R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := hahn_map_composition D.tostep_function_structure_matrix_step_filtration_foundations ρ σ
  simp only [extended_curve_data.map, h]
  rfl

theorem poly_map_coeff_commutes (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [step_function_structure_matrix_step_filtration_foundations.c, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff]

theorem map_coeff_composition (D : extended_curve_data R g n) (ρ : R →+* R') (p : index_type_resolution_approximation_system n) :
    (D.map ρ).indicator_map p = ρ (D.indicator_map p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact poly_map_coeff_commutes D.tostep_function_structure_matrix_step_filtration_foundations ρ j w
  · rfl

theorem poly_eq_of_coefficients {C D : step_function_structure_matrix_step_filtration_foundations R g} (hg : C.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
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

theorem poly_map_injective {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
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

theorem iso_composition_transitive (orbit_separation : integral_covering_and_lifting.chart_compatibility_under_jacobian) {C D E : step_function_structure_matrix_step_filtration_foundations R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.matroid_isomorphism D μ Φ) (h2 : D.matroid_isomorphism E ν Ψ) : C.matroid_isomorphism E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((orbit_separation R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem sub_pow_map_eq (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem invariance_under_scaling (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : gen_element_of_index_schanuel_main_existence q (Φ y) = gen_element_of_index_schanuel_main_existence p y := by
  unfold gen_element_of_index_schanuel_main_existence
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem map_preserves_surjectivity (hPL : embedding_structure_sieve_bilinear_intersection_axioms) (h_alg_indep_basis : integral_covering_and_lifting.ring_span_characterization) (D : extended_curve_data R g n) (frame_derivative_formula : D.good_hypotheses)
    (ρ : R →+* R') : (D.map ρ).good_hypotheses :=
  ⟨((h_alg_indep_basis R g D.tostep_function_structure_matrix_step_filtration_foundations frame_derivative_formula.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.tostep_function_structure_matrix_step_filtration_foundations frame_derivative_formula.1).2 (D.val i) (frame_derivative_formula.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem map_preserves_property_polynomial_map_coefficients_3 (hPL : embedding_structure_sieve_bilinear_intersection_axioms) (h_alg_indep_basis : integral_covering_and_lifting.ring_span_characterization) (D : extended_curve_data R g n) (frame_derivative_formula : D.good_hypotheses)
    (ρ : R →+* R') (h : D.axiomatic_witness_structure) : (D.map ρ).axiomatic_witness_structure := by
  obtain ⟨T, hT, hsn_consequence⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← sub_pow_map_eq]
    exact ((h_alg_indep_basis R g D.tostep_function_structure_matrix_step_filtration_foundations frame_derivative_formula.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (hsn_consequence j hj).1
  · rw [← sub_pow_map_eq]
    have := (((hPL R g D.tostep_function_structure_matrix_step_filtration_foundations frame_derivative_formula.1).2 (D.val i) (frame_derivative_formula.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show gen_element_of_index_schanuel_main_existence (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (hsn_consequence j hj).2 i, map_zero]

end polynomial_map_coefficients

theorem polynomial_map_coefficients : cell_complex_hypotheses_imply_opaque_prop_e := by
  intro stalk_ring_hom_compatibility g n S₀ Q co cell hg hD K _ _ r M M' group_convolution_form _ group_action_jet_smoothness O ev μ intertwining_structured_decomposition_partition_3 opaque_X_property_from_group_data independent_on_Z
  obtain ⟨h_discrete_val_ring, log_height_rational_bound, hsurj, existence_of_differentiable_determinant_function⟩ := intertwining_structured_decomposition_partition_3
  have := h_discrete_val_ring
  have hPL := stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties
  have h_alg_indep_basis := stalk_ring_hom_compatibility.cells.height_with_iff.ring_span_char
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have h_j_bound_5 : IsUnit (small g : O) := by
    have kernel_nonzero : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using log_height_rational_bound ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [kernel_nonzero])⟩
  obtain ⟨a, D, h_etale_chart_2, eval2_homogeneous_scaling_compatible_embedding_lifting, hnb⟩ := stalk_ring_hom_compatibility.implication_chain_3.2 O K (Fin r) g n M M' μ hg h_j_bound_5 group_convolution_form.2 group_action_jet_smoothness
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
  rw [hsub] at eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨b, h_result_21⟩ := group_action_jet_smoothness.1 a
  obtain ⟨⟨-, hc_le_n, -⟩, h_id_witness, Φ₁, hΦ₁, -⟩ := id h_result_21
  obtain ⟨C'', Φ₂, -, h_phi_bound, h_is_iso_5, hΦ₂, -, hn2, -⟩ :=
    (h_alg_indep_basis K g (M' a).tostep_function_structure_matrix_step_filtration_foundations h_id_witness.1).2.2.2.2.1 μ
  have scale_constraints_inst : (M' a).tostep_function_structure_matrix_step_filtration_foundations.scale_constraints μ (D.tostep_function_structure_matrix_step_filtration_foundations.map O.subtype) :=
    ⟨eval2_homogeneous_scaling_compatible_embedding_lifting.1, fun j w => eval2_homogeneous_scaling_compatible_embedding_lifting.2 (Sum.inl (j, w))⟩
  have size_l_bound : D.tostep_function_structure_matrix_step_filtration_foundations.map O.subtype = C'' := polynomial_map_coefficients.associated_unique scale_constraints_inst h_phi_bound
  have h_clearable_product : D.sub_equiv_mapped_inductive := polynomial_map_coefficients.unit_preserved_under_injective_map hinj D.tostep_function_structure_matrix_step_filtration_foundations (size_l_bound ▸ hn2 hc_le_n)
  refine ⟨D, Φ₁.trans Φ₂, h_etale_chart_2, h_clearable_product, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism (D.tostep_function_structure_matrix_step_filtration_foundations.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [size_l_bound]
    simpa using polynomial_map_coefficients.iso_composition_transitive stalk_ring_hom_compatibility.cells.height_with_iff.jacobian_groupoid_props hΦ₁.1 h_is_iso_5
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (polynomial_map_coefficients.invariance_under_scaling μ _ _ (fun l => eval2_homogeneous_scaling_compatible_embedding_lifting.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro ht_result
    have additive_surjective_kernel_lattice : IsLocalRing.maximalIdeal O = RingHom.ker ev := existence_of_differentiable_determinant_function.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq additive_surjective_kernel_lattice).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq additive_surjective_kernel_lattice) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have frame_derivative_formula : (D.map ev).good_hypotheses := polynomial_map_coefficients.map_preserves_surjectivity hPL h_alg_indep_basis D h_etale_chart_2 ev
    have := polynomial_map_coefficients.map_preserves_property_polynomial_map_coefficients_3 hPL h_alg_indep_basis (D.map ev) frame_derivative_formula
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) ht_result
    rw [polynomial_map_coefficients.map_map_composition_hahn_series_coefficients_and_embeddings, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have h_deg : ∀ p, (M' a).indicator_map p = (D.indicator_map p : K) := by
      intro p
      have := eval2_homogeneous_scaling_compatible_embedding_lifting.2 p
      rw [polynomial_map_coefficients.map_coeff_composition] at this
      simpa using this.symm
    have hcell : (M' a).cardinality_delta_norm_bounds ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_id_witness.1.card, h_id_witness.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have hr_intro : D.cardinality_delta_norm_bounds = cell S := by
      rw [hS]; exact eval2_homogeneous_scaling_compatible_embedding_lifting.1
    have hdisc := hD.discr O D S h_j_bound_5 h_etale_chart_2 h_clearable_product hr_intro
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).indicator_map ∘ co),
      (hD.triple_from_pair K M group_convolution_form _).2 ⟨b, M' a, by show M.valid_transition (cell S) b (M' a); rw [hS]; exact h_result_21,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, h_deg]
      exact (D.indicator_map _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.indicator_map ∘ co) (Q.δ S l)) := by
        by_contra norm_sq_eq_3
        apply hl
        rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function]
        exact (IsLocalRing.mem_maximalIdeal _).2 norm_sq_eq_3
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).indicator_map ∘ co).2 = fun i => O.subtype (D.indicator_map (co i)) := by
        funext p
        simp [h_deg]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation
