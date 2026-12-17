import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open HahnSeries (single)

private theorem hahn_map_composition {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem iso_composition_transitive (hL : chart_compatibility_under_jacobian) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.matroid_isomorphism C' μ Φ) (h₂ : C'.matroid_isomorphism C'' ν Ψ) : C.matroid_isomorphism C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem equivalence_base_change (hS : main_structure_prop) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) (h : C.matroid_isomorphism C' μ Φ) :
    ∃ Φ', (C.map ρ).matroid_isomorphism (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((hS.jacobian_groupoid_props R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.ring_span_char R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h diagonalize_cover_result hcomm⟩

private theorem curve_family_map_preserves (hS : main_structure_prop) (sl_condition : unique_lift_property) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : K)) {C : step_function_structure_matrix_step_filtration_foundations K g} {C' : ι → step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    (h : C.parametrizes_all C') : (C.map ρ).parametrizes_all (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, h_solution_exists⟩ := h.1 a
    have frame_derivative_formula : (C' a).good_hypotheses := h_solution_exists.1.2.1
    have hm := (hS.ring_span_char K g (C' a) frame_derivative_formula).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((sl_condition K g C hg h_j_bound_5 hC).1 _ _ _ h_solution_exists.1).2.2 K' ρ, hm.2.2.1 h_solution_exists.2.1, ?_⟩
    rw [hm.2.1]
    exact h_solution_exists.2.2.map ρ
  · rw [hahn_map_composition] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, hahn_map_composition]⟩

private theorem integral_coeff_exists (hS : main_structure_prop) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : O)) {E : step_function_structure_matrix_step_filtration_foundations K g} (hE : E.good_hypotheses)
    {z : ℕ → K⸨X⸩} (hz : good_sequence_definition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), bounded_support_step ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have h_is_unit_small : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_j_bound_5.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_is_unit_small hE).1 z hz hzw
  by_cases sieve_nonzero_cond : h ∈ E.cardinality_delta_norm_bounds
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h sieve_nonzero_cond, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have corollary_Q : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), corollary_Q, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (subalgebra_closed_under_smul_from_base _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.cardinality_delta_norm_bounds := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.valuation_subring_span_decomposition h sieve_nonzero_cond m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl

private theorem integral_model_existence_2 (hS : main_structure_prop) (h_intro_g : auxiliary_polynomial_system_height_bound_transcendence) (gaussian_summability_bound : integral_covering_lifting) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_j_bound_5 : IsUnit (small g : O)) {C : step_function_structure_matrix_step_filtration_foundations K g} {C' : ι → step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) (group_action_jet_smoothness : C.parametrizes_all C')
    {E : step_function_structure_matrix_step_filtration_foundations K g} (hE : E.good_hypotheses) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.matroid_isomorphism E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : good_sequence_definition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : step_function_structure_matrix_step_filtration_foundations O g), D.good_hypotheses ∧ (C' a).scale_constraints ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).global_zeta_properties := by
  have h_is_unit_small : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_j_bound_5.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_is_unit_small hE).1 z hz hzw
  obtain ⟨D₀, h_eventually_2, mv_poly_bounded, -⟩ := h_intro_g O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => integral_coeff_exists hS hg h_j_bound_5 hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    gaussian_summability_bound O K ι g C C' D₀ ν Φ hg h_j_bound_5 hC group_action_jet_smoothness h_eventually_2 ⟨hΦ.1, hΦ.2.trans mv_poly_bounded.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

private theorem associated_unique {R : Type} [CommRing R] {g : ℕ} {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ}
    (h' : C.scale_constraints μ C') (h'' : C.scale_constraints μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at a b
  rw [a, b]

private theorem curve_implies_equiv (hS : main_structure_prop) {R : Type} [CommRing R] {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ}
    (hC : C.good_hypotheses) (h : C.scale_constraints μ C') : ∃ Φ, C.matroid_isomorphism C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.ring_span_char R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, associated_unique hs h ▸ hi⟩

private theorem integral_model_with_equiv_dvr (hS : main_structure_prop) (h_intro_g : auxiliary_polynomial_system_height_bound_transcendence) (gaussian_summability_bound : integral_covering_lifting) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_j_bound_5 : IsUnit (small g : O)) {C : step_function_structure_matrix_step_filtration_foundations K g} {C' : ι → step_function_structure_matrix_step_filtration_foundations K g} {μ : Kˣ} (hC : C.good_hypotheses)
    (group_action_jet_smoothness : C.parametrizes_all C') (a₀ : ι) (ha₀ : ∀ p ∈ tail_index_range g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : step_function_structure_matrix_step_filtration_foundations O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.good_hypotheses ∧ (C' a).scale_constraints μ (D.map (algebraMap O K)) ∧
      C.matroid_isomorphism (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, frame_derivative_formula, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := group_action_jet_smoothness.1 a₀
  obtain ⟨E, Φ₂, h_eval_eq_15, h_trans_3, h_eisenstein_data, -, -, h_nonneg_13, -⟩ := (hS.ring_span_char K g (C' a₀) frame_derivative_formula).2.2.2.2.1 μ
  have hb_applied := hS.ring_span_char K g E h_eval_eq_15
  have hchain : good_sequence_definition g E.ring E.f := by
    refine ⟨(h_nonneg_13 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hb_applied.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      coeffs_in_set_up_to_degree ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (hb_applied.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := h_trans_3.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ tail_index_range g := by
        simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := integral_model_existence_2 hS h_intro_g gaussian_summability_bound hg h_j_bound_5 hC group_action_jet_smoothness h_eval_eq_15
    (by simpa using iso_composition_transitive hS.jacobian_groupoid_props hΦ₁ h_eisenstein_data) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := group_action_jet_smoothness.1 a
  obtain ⟨h_smoothness_6, h_jet_smooth⟩ := curve_implies_equiv hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using iso_composition_transitive hS.jacobian_groupoid_props hΦ₃ h_jet_smooth⟩

private theorem fraction_ring_extend_injective {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ ring_hom_extension : K →+* FractionRing O', ∀ o, ring_hom_extension (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem maximal_ideal_preserved {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (ring_hom_extension : K →+* K') (hcomm : ∀ o, ring_hom_extension (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : ring_hom_extension x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu

private theorem local_to_dvr_transfer (hS : main_structure_prop) (h_remainder_17 : automorphism_extension_field) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : step_function_structure_matrix_step_filtration_foundations O g} (hD : D.good_hypotheses)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : graded_automorphism 1 Ψ)
    (hy : good_sequence_definition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (integrality_result : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : step_function_structure_matrix_step_filtration_foundations (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.good_hypotheses ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).matroid_isomorphism E ν Θ ∧ ∃ z, good_sequence_definition g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          coeffs_in_set_up_to_degree ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_irreducible_exists⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_pi_in_subring : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_irreducible_exists
  have pi_ne_zero_2 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_irreducible_exists.ne_zero
  set ν : K'ˣ := (Units.mk0 _ pi_ne_zero_2)⁻¹ with hν
  have h_alg_map_mul : algebraMap O' K' π * ν = 1 := by simp [hν, pi_ne_zero_2]
  have hL := hS.jacobian_groupoid_props
  obtain ⟨ker_cod_restrict, injectivity_proof, h_obtained_triple_2⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at injectivity_proof
  obtain ⟨Θ, hΘ, h_third_8⟩ := ((hL K').2 ν).1
  have hT : graded_automorphism ν (ker_cod_restrict.trans Θ) := by
    simpa using (((hL K').2 1).2 ker_cod_restrict injectivity_proof).2.1 ν Θ hΘ
  have hX := (hS.ring_span_char O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_remainder_17 K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_third_8, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, ker_cod_restrict.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_irreducible_exists.not_isUnit, h_alg_map_mul, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine subalgebra_closed_under_smul_from_base _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_obtained_triple_2]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := integrality_result j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_pi_in_subring]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have house_pow_le_pow_house : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [house_pow_le_pow_house, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_alg_map_mul, one_pow, mul_one]
        _ = _ := by ring

private theorem poly_map_coeff_commutes {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem opaque_prop_m_implication : cond_a_b_g_i_k_m_n := by
  intro hS sl_condition h_remainder_17 h_intro_38 h_intro_g gaussian_summability_bound h_join_defect O K ι _ _ _ _ _ _ g C C' μ hg h_j_bound_5 hC group_action_jet_smoothness hint h_det_norm_lower_bound
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, deriv_not_in_ideal⟩ := integral_model_with_equiv_dvr hS h_intro_g gaussian_summability_bound hg h_j_bound_5 hC group_action_jet_smoothness a₀ ha₀
  by_contra hno
  have ht_result : (D.map (residue O)).axiomatic_witness_structure := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, integrality_result⟩ := h_join_defect O g D hg h_j_bound_5 hD ht_result
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (h_intro_38 O).2 ((4 * g + 2) ^ 2)
  obtain ⟨ring_hom_extension, hcomm⟩ := fraction_ring_extend_injective (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_alg_map_mul, hE, hDE, z, hz, hzw⟩ := local_to_dvr_transfer hS h_remainder_17 hD ρ hle hΨ hy integrality_result
  have f_t_bound : IsUnit (small g : O') := by simpa using h_j_bound_5.map ρ
  have h_small_is_unit : IsUnit (small g : K) := by simpa using h_j_bound_5.map (algebraMap O K)
  have h_etale_chart_2 : (D.map (algebraMap O K)).good_hypotheses := ((hS.ring_span_char O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have h_proportionality : (C.map ring_hom_extension).good_hypotheses := ((hS.ring_span_char K g C hC).2.2.2.2.2.1 _ ring_hom_extension).1
  obtain ⟨Φ', diagonalize_cover_result⟩ := equivalence_base_change hS ring_hom_extension hC h_etale_chart_2 deriv_not_in_ideal
  have is_unit_preserved_under_ring_map : (D.map (algebraMap O K)).map ring_hom_extension = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [hahn_map_composition]
    congr 1
    exact RingHom.ext hcomm
  rw [is_unit_preserved_under_ring_map] at diagonalize_cover_result
  have hCE := iso_composition_transitive hS.jacobian_groupoid_props diagonalize_cover_result hDE
  obtain ⟨a', D₃, -, h_integral_model, -⟩ := integral_model_existence_2 hS h_intro_g gaussian_summability_bound hg f_t_bound h_proportionality
    (curve_family_map_preserves hS sl_condition ring_hom_extension hg h_small_is_unit hC group_action_jet_smoothness) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := h_det_norm_lower_bound a'
  apply hpn
  apply maximal_ideal_preserved ρ ring_hom_extension hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := h_integral_model.2 p.1 p.2
  rw [poly_map_coeff_commutes, poly_map_coeff_commutes, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((ring_hom_extension μ) ^ n * (ν : FractionRing O') ^ n * ring_hom_extension ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((ring_hom_extension μ) ^ n * ring_hom_extension ((C' a').c p.1 n)) := by ring
    _ = (ring_hom_extension μ) ^ n * ring_hom_extension ((C' a').c p.1 n) := by rw [h_alg_map_mul, one_pow, one_mul]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
