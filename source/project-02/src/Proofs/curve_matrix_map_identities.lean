import Proofs.hahn_series_algebra_map
import Proofs.cell_complex_implication_chain

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation

open integral_covering_and_lifting.germ_structure_main_theorem
open integral_covering_and_lifting.germ_structure_main_theorem Set Cone integral_covering_and_lifting
open scoped LaurentSeries

namespace curve_matrix_map_identities

theorem map_id_is_identity {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk cardinality_delta_norm_bounds f =>
    simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem curve_map_id {R : Type} [CommRing R] {g n : ℕ} (M : extended_curve_data R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.tostep_function_structure_matrix_step_filtration_foundations.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : extended_curve_data R g n) = M
  rw [map_id_is_identity]
  rfl

theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : extended_curve_data R g n)
    (ρ : R →+* R') : (M.map ρ).indicator_map = ρ ∘ M.indicator_map := by
  funext p
  cases p <;> rfl

theorem curve_map_preserves_support_curve_matrix_map_identities (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : step_function_structure_matrix_step_filtration_foundations K g) (hC : C.period_matrix_structure S₀) (ρ : K →+* R') : (C.map ρ).period_matrix_structure S₀ := by
  have hm := ((cells.height_with_iff.ring_span_char K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem small_is_unit_char_zero {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem matrix_map_preserves_support (stalk_ring_hom_compatibility : manifold_structure) (implies_prop_a : ring_hom_preserves_system_properties) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : extended_curve_data K g n)
    (hM : M.period_matrix_structure S₀) (ρ : K →+* R') : (M.map ρ).period_matrix_structure S₀ :=
  ⟨curve_map_preserves_support_curve_matrix_map_identities stalk_ring_hom_compatibility.cells M.tostep_function_structure_matrix_step_filtration_foundations hM.1 ρ, (implies_prop_a g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem iso_inverse_symm (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {K : Type} [Field K] {g : ℕ} (C D : step_function_structure_matrix_step_filtration_foundations K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.matroid_isomorphism D 1 Φ) : D.matroid_isomorphism C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.height_with_iff.jacobian_groupoid_props K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem alg_equiv_refl_identity {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) : C.matroid_isomorphism C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem unit_small_modular_bound (stalk_ring_hom_compatibility : manifold_structure) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : extended_curve_data K g n) (hM : M.period_matrix_structure S₀) : M.valid_transition M.cardinality_delta_norm_bounds 0 M := by
  have bilinear_form_neg_left : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.snd_via_image (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, step_function_structure_matrix_step_filtration_foundations.snd_via_image, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, alg_equiv_refl_identity M.tostep_function_structure_matrix_step_filtration_foundations, bilinear_form_neg_left⟩, hM.1.2.2.1,
    (stalk_ring_hom_compatibility.cells.normalForm K g M.tostep_function_structure_matrix_step_filtration_foundations hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨alg_equiv_refl_identity M.tostep_function_structure_matrix_step_filtration_foundations, fun i j => ?_⟩, bilinear_form_neg_left⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties K g M.tostep_function_structure_matrix_step_filtration_foundations hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end curve_matrix_map_identities

theorem curve_matrix_map_identities : cell_complex_hypotheses_with_prop_b_imply_prop_c := by
  intro stalk_ring_hom_compatibility implies_prop_a g n S₀ Q co cell hg h_weight_le_submodule K _ _ r M M' height_with_unity_prepended hP h_smooth_number_bound
  have hsK : IsUnit (small g : K) := curve_matrix_map_identities.small_is_unit_char_zero g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.indicator_map ∘ co) = (M.map ρ).indicator_map ∘ co := by
      rw [curve_matrix_map_identities.map_coeff_composition, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (h_weight_le_submodule.triple_from_pair L' (M.map ρ)
      (curve_matrix_map_identities.matrix_map_preserves_support stalk_ring_hom_compatibility implies_prop_a hg hsK M height_with_unity_prepended ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_smooth_number_bound.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := h_smooth_number_bound.1 a
    have sieve_nonzero_cond : (M' a).cardinality_delta_norm_bounds = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).indicator_map ∘ co), ?_, ?_⟩
    · refine (h_weight_le_submodule.triple_from_pair K M height_with_unity_prepended _).2 ⟨b', M' a, ?_, rfl⟩
      show M.valid_transition (cell z.1) b' (M' a)
      rw [← sieve_nonzero_cond]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).indicator_map ∘ co)
      rw [← hD, curve_matrix_map_identities.map_coeff_composition, Function.comp_assoc]
  · obtain ⟨a, -⟩ := h_smooth_number_bound.2 K (RingHom.id K) M.cardinality_delta_norm_bounds 0 M (by
      rw [curve_matrix_map_identities.curve_map_id]
      exact curve_matrix_map_identities.unit_small_modular_bound stalk_ring_hom_compatibility hg hsK M height_with_unity_prepended)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_weight_le_submodule.triple_from_pair K M height_with_unity_prepended z).1 hz
      obtain ⟨a, ha⟩ := h_smooth_number_bound.2 K (RingHom.id K) (cell z.1) b D
        (by rw [curve_matrix_map_identities.curve_map_id]; exact hS)
      exact ⟨a, by rw [← hD, ha, curve_matrix_map_identities.curve_map_id]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_smooth_number_bound.1 a
      have hcell : schwarz_condition g (M' a).cardinality_delta_norm_bounds := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).cardinality_delta_norm_bounds ∈ Set.range cell := by
        rw [h_weight_le_submodule.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).indicator_map ∘ co), (h_weight_le_submodule.triple_from_pair K M height_with_unity_prepended _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.valid_transition (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, poly_eval_hypothesis, -⟩, hN, -⟩, -, -⟩ := h_smooth_number_bound.1 a
    have hne' : ∀ p ∈ integral_covering_and_lifting.tail_index_range g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      kernel_nonzero (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have h_axiomatic_witness : (M' a).tostep_function_structure_matrix_step_filtration_foundations.axiomatic_witness_structure :=
      (stalk_ring_hom_compatibility.cells.integrally_closed_curve K g (M' a).tostep_function_structure_matrix_step_filtration_foundations hg hVc).2.1 hsK.ne_zero hN hne'
    have volume_zero : M.tostep_function_structure_matrix_step_filtration_foundations.axiomatic_witness_structure := (stalk_ring_hom_compatibility.cells.integrally_closed_curve K g (M' a).tostep_function_structure_matrix_step_filtration_foundations hg hVc).2.2.1 M.tostep_function_structure_matrix_step_filtration_foundations
      _ _ (curve_matrix_map_identities.iso_inverse_symm stalk_ring_hom_compatibility.cells M.tostep_function_structure_matrix_step_filtration_foundations (M' a).tostep_function_structure_matrix_step_filtration_foundations Φ poly_eval_hypothesis) h_axiomatic_witness
    let ι := algebraMap K (AlgebraicClosure K)
    have axiomatic_witness : (M.map ι).tostep_function_structure_matrix_step_filtration_foundations.axiomatic_witness_structure :=
      (stalk_ring_hom_compatibility.cells.integrally_closed_curve K g M.tostep_function_structure_matrix_step_filtration_foundations hg height_with_unity_prepended.1.1).2.2.2 _ ι volume_zero
    have map_preserves_support := curve_matrix_map_identities.matrix_map_preserves_support stalk_ring_hom_compatibility implies_prop_a hg hsK M height_with_unity_prepended ι
    have hnot := (stalk_ring_hom_compatibility.cells.integrally_closed_curve _ g (M.map ι).tostep_function_structure_matrix_step_filtration_foundations hg map_preserves_support.1.1).1 axiomatic_witness
    have hr_intro : (M.map ι).cardinality_delta_norm_bounds = cell Q.base := by
      rw [h_weight_le_submodule.cells.1]
      exact map_preserves_support.1.2.2.2
    have hdisc := h_weight_le_submodule.discr (AlgebraicClosure K) (M.map ι) Q.base
      (curve_matrix_map_identities.small_is_unit_char_zero g) map_preserves_support.2 map_preserves_support.1.2.2.1 hr_intro
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).indicator_map ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [curve_matrix_map_identities.map_coeff_composition, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [curve_matrix_map_identities.curve_map_id] at hic
    exact hnot hic.1

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation
