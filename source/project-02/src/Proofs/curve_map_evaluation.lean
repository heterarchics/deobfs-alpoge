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

namespace curve_map_evaluation

theorem curve_map_id {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk cardinality_delta_norm_bounds f =>
    simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem curve_map_commutes_with_evaluation {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).pad_with_one co = ρ ∘ C.pad_with_one co :=
  rfl

theorem matrix_map_preserves_support (cells : pair_with_step_bound) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : step_function_structure_matrix_step_filtration_foundations K g) (hC : C.period_matrix_structure S₀) (ρ : K →+* R') : (C.map ρ).period_matrix_structure S₀ := by
  have hm := ((cells.height_with_iff.ring_span_char K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem small_is_unit_char_zero {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem iso_inverse_symm (cells : pair_with_step_bound) {K : Type} [Field K] {g : ℕ} (C D : step_function_structure_matrix_step_filtration_foundations K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.matroid_isomorphism D 1 Φ) : D.matroid_isomorphism C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.height_with_iff.jacobian_groupoid_props K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end curve_map_evaluation

theorem curve_map_evaluation : implication_to_result := by
  intro cells h_cell_height g S₀ Q co cell hg h_weight_le_submodule K _ _ r C C' height_with_unity_prepended hP h_smooth_number_bound
  have hsK : IsUnit (small g : K) := curve_map_evaluation.small_is_unit_char_zero g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← curve_map_evaluation.curve_map_commutes_with_evaluation] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (h_weight_le_submodule.triple_from_pair L' (C.map ρ) (curve_map_evaluation.matrix_map_preserves_support cells C height_with_unity_prepended ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_smooth_number_bound.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := h_smooth_number_bound.1 a
    have sieve_nonzero_cond : (C' a).cardinality_delta_norm_bounds = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).pad_with_one co), ?_, ?_⟩
    · refine (h_weight_le_submodule.triple_from_pair K C height_with_unity_prepended _).2 ⟨b', C' a, ?_, rfl⟩
      show C.valid_transition (cell z.1) b' (C' a)
      rw [← sieve_nonzero_cond]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).pad_with_one co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK height_with_unity_prepended.1 height_with_unity_prepended.2.1).2.1
    obtain ⟨a, -⟩ := h_smooth_number_bound.2 K (RingHom.id K) C.cardinality_delta_norm_bounds b D (by rw [curve_map_evaluation.curve_map_id]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_weight_le_submodule.triple_from_pair K C height_with_unity_prepended z).1 hz
      obtain ⟨a, ha⟩ := h_smooth_number_bound.2 K (RingHom.id K) (cell z.1) b D (by rw [curve_map_evaluation.curve_map_id]; exact hS)
      exact ⟨a, by rw [← hD, ha, curve_map_evaluation.curve_map_id]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_smooth_number_bound.1 a
      have hcell : schwarz_condition g (C' a).cardinality_delta_norm_bounds := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).cardinality_delta_norm_bounds ∈ Set.range cell := by
        rw [h_weight_le_submodule.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).pad_with_one co), (h_weight_le_submodule.triple_from_pair K C height_with_unity_prepended _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.valid_transition (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨b, hSt, hN, -⟩ := h_smooth_number_bound.1 a
    obtain ⟨-, hV', -, Φ, poly_eval_hypothesis, -⟩ := hSt
    have h_axiomatic_witness : (C' a).axiomatic_witness_structure := (cells.integrally_closed_curve K g (C' a) hg hV').2.1 hsK.ne_zero hN kernel_nonzero
    have volume_zero : C.axiomatic_witness_structure := (cells.integrally_closed_curve K g (C' a) hg hV').2.2.1 C _ _
      (curve_map_evaluation.iso_inverse_symm cells C (C' a) Φ poly_eval_hypothesis) h_axiomatic_witness
    let ι := algebraMap K (AlgebraicClosure K)
    have axiomatic_witness : (C.map ι).axiomatic_witness_structure := (cells.integrally_closed_curve K g C hg height_with_unity_prepended.1).2.2.2 _ ι volume_zero
    have map_preserves_support := curve_map_evaluation.matrix_map_preserves_support cells C height_with_unity_prepended ι
    have hnot := (cells.integrally_closed_curve _ g (C.map ι) hg map_preserves_support.1).1 axiomatic_witness
    have hr_intro : (C.map ι).cardinality_delta_norm_bounds = cell Q.base := by
      rw [h_weight_le_submodule.cells.1]
      exact map_preserves_support.2.2.2
    have hdisc := h_weight_le_submodule.discr (AlgebraicClosure K) (C.map ι) Q.base
      (curve_map_evaluation.small_is_unit_char_zero g) map_preserves_support.1 map_preserves_support.2.2.1 hr_intro
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.pad_with_one co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [curve_map_evaluation.curve_map_id] at hic
    exact hnot hic

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
