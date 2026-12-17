import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem orthogonal_basis.field_power_identity_valuation_point_uniqueness_field_identity {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : Fin r → V} (hf : orthogonal_basis b ν f) {d : Fin r → Ω}
    (hd : ∀ i, b (d i) = 1) : orthogonal_basis b ν fun i => d i • f i := by
  intro a
  have hs : ∑ i, a i • d i • f i = ∑ i, (a i * d i) • f i := by simp only [smul_smul]
  rw [hs, hf]
  simp only [map_mul, hd, mul_one]

theorem span_equality_from_orthogonal_family {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f e : Fin r → V} (hf : orthogonal_basis b ν f)
    (he : LinearIndependent Ω e) (hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) :
    Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) := by
  have : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) ?_
  rw [finrank_span_eq_card hf.linear_independent_preserved, finrank_span_eq_card he]

theorem matrix_sum_reassociation_orthogonal_family_matrix_transform (H : Matrix (Fin r) (Fin r) Ω) (e : Fin r → V) (a : Fin r → Ω) :
    ∑ i, a i • ∑ l, H i l • e l = ∑ l, (∑ i, a i * H i l) • e l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]
  {r : ℕ}

theorem existence_of_unit_matrix_transform (N : finite_intermediate_fields L t) (hD : height_function_structure_reduced_basis_valuation L t V V V) {ν : ring_hom_data L t → V → ℝ≥0}
    {e : Fin r → V} (b : ring_hom_data L t) (hind : LinearIndependent Ω e) (log_height_rational_bound : number_field_p_adic_transfer N ν e)
    (h_det_bound_2 : has_orthogonal_basis b.1 (ν b) (Submodule.span Ω (Set.range e)))
    (complex_sign_to_zmod2 : ∀ v ∈ lattice_span_set N e, ∃ c ∈ N.1, ν b v = b.1 c) :
    ∃ H : Matrix (Fin r) (Fin r) Ω, (∀ i l, H i l ∈ N.1) ∧ orthogonal_basis b.1 (ν b) fun i => ∑ l, H i l • e l := by
  obtain ⟨g, c, hg, h_witness_3⟩ := hD.lift_relation_to_base_field N ν r e b hind log_height_rational_bound h_det_bound_2
  choose c' h_sign_eq exists_coefficient_triple using fun i => complex_sign_to_zmod2 (∑ l, g i l • e l) ⟨g i, fun l => hg i l, rfl⟩
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := h_witness_3.apply i
    simp only [h, zero_smul, h_witness_3.witt_map_zero] at h1
    exact zero_ne_one h1
  have frame_derivative_formula : ∀ i, b.1 (c' i) = (b.1 (c i))⁻¹ := by
    intro i
    have hs : ∑ l, g i l • e l = (c i)⁻¹ • (c i • ∑ l, g i l • e l) := (inv_smul_smul₀ (hc0 i) _).symm
    rw [← exists_coefficient_triple i, hs, h_witness_3.smul _ (Submodule.subset_span ⟨i, rfl⟩), h_witness_3.apply i, mul_one, Valuation.map_inv]
  have h_ratio_bound_7 : ∀ i, c' i ≠ 0 := by
    intro i h
    have h1 := frame_derivative_formula i
    rw [h, Valuation.map_zero] at h1
    exact (inv_ne_zero ((b.1.ne_zero_iff).mpr (hc0 i))) h1.symm
  refine ⟨Matrix.of fun i l => (c' i)⁻¹ * g i l, fun i l => mul_mem (inv_mem (h_sign_eq i)) (hg i l), ?_⟩
  have hf : (fun i => ∑ l, Matrix.of (fun i l => (c' i)⁻¹ * g i l) i l • e l) =
      fun i => ((c' i)⁻¹ * (c i)⁻¹) • (c i • ∑ l, g i l • e l) := by
    funext i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one, Finset.smul_sum]
    simp only [Matrix.of_apply, smul_smul]
  rw [hf]
  refine orthogonal_basis.field_power_identity_valuation_point_uniqueness_field_identity h_witness_3 fun i => ?_
  rw [map_mul, Valuation.map_inv, Valuation.map_inv, frame_derivative_formula i, inv_inv]
  exact mul_inv_cancel₀ ((b.1.ne_zero_iff).mpr (hc0 i))

theorem number_field_p_adic_transfer.build_frame {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {e : Fin r → V} (log_height_rational_bound : number_field_p_adic_transfer N ν e)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) : number_field_p_adic_transfer N ν fun i => ∑ l, H i l • e l := by
  intro γ b b' hm a
  rw [matrix_sum_reassociation_orthogonal_family_matrix_transform, matrix_sum_reassociation_orthogonal_family_matrix_transform, log_height_rational_bound γ b b' hm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact γ.commutes ⟨H i l, hH i l⟩

theorem membership_in_span_via_matrix_coefficients (N : finite_intermediate_fields L t) {e : Fin r → V} {H : Matrix (Fin r) (Fin r) Ω}
    (hH : ∀ i l, H i l ∈ N.1) (hli : LinearIndependent Ω fun i => ∑ l, H i l • e l) {v : V}
    (frame_derivative_formula : v ∈ lattice_span_set N e) : ∃ a : Fin r → Ω, (∀ i, a i ∈ N.1) ∧ v = ∑ i, a i • ∑ l, H i l • e l := by
  obtain ⟨g, hg, rfl⟩ := frame_derivative_formula
  let φ : N.1 →+* Ω := N.1.val.toRingHom
  let matrix_step_filtration_foundations : Matrix (Fin r) (Fin r) N.1 := Matrix.of fun i l => ⟨H i l, hH i l⟩
  have is_unit_preserved_under_ring_map : matrix_step_filtration_foundations.map φ = H := by
    ext i l
    rfl
  have det_bound_divisibility : H.det ≠ 0 := by
    intro h
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hx0
    funext i
    refine Fintype.linearIndependent_iff.mp hli x ?_ i
    rw [matrix_sum_reassociation_orthogonal_family_matrix_transform]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := congrFun hx l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [this, zero_smul]
  have det_blocks_11 : matrix_step_filtration_foundations.det ≠ 0 := by
    intro h
    apply det_bound_divisibility
    rw [← is_unit_preserved_under_ring_map]
    have := RingHom.map_det φ matrix_step_filtration_foundations
    rw [h, map_zero] at this
    exact this.symm
  let G : Matrix (Fin r) (Fin r) Ω := matrix_step_filtration_foundations⁻¹.map φ
  have hGH : G * H = 1 := by
    rw [← is_unit_preserved_under_ring_map, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det_blocks_11)]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  refine ⟨fun i => ∑ l, g l * G l i, fun i => sum_mem fun l _ => mul_mem (hg l) (matrix_step_filtration_foundations⁻¹ l i).2, ?_⟩
  rw [matrix_sum_reassociation_orthogonal_family_matrix_transform]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hm : ∑ i, (∑ l, g l * G l i) * H i m = ∑ l, g l * (G * H) l m := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hm, hGH]
  simp [Matrix.one_apply]

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform
