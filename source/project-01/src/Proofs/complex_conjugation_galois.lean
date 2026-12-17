import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.field_structure_def
open Module
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)

abbrev conjugate_clm : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem is_complex_conjugate (z : ℂ) : conjugate_clm z = star z := rfl

theorem complex_conj_involutive (z : ℂ) : conjugate_clm (conjugate_clm z) = z := by simp

theorem stab_u (K : field_structure_def) : ∀ x ∈ K ⊔ K.map conjugate_clm, conjugate_clm x ∈ K ⊔ K.map conjugate_clm := by
  have h : (K ⊔ K.map conjugate_clm).map conjugate_clm ≤ K ⊔ K.map conjugate_clm := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [complex_conj_involutive]
    exact (le_sup_left : K ≤ K ⊔ K.map conjugate_clm) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem gal_fixed_by_conj_stabilizer {k : field_structure_def} {τ : RingAut ℂ} : τ ∈ lie_algebra_slice_axioms_bundle k ↔ ∀ y ∈ k, τ y = y := by
  simp only [lie_algebra_slice_axioms_bundle, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def eval_tuple (k : field_structure_def) (hk : ∀ x ∈ k, conjugate_clm x ∈ k) : lie_algebra_slice_axioms_bundle k →* lie_algebra_slice_axioms_bundle k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), gal_fixed_by_conj_stabilizer.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := gal_fixed_by_conj_stabilizer.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end complex_torus_lattice.P.field_structure_def

open complex_torus_lattice.P.field_structure_def in
theorem complex_torus_lattice.P.subfield_gen : complex_torus_lattice.bounded_set_finiteness := by
  intro k₁ k₂ h₁ h₂
  let K : matrix_quadratic_form_bounds.matrix_bound_from_data.field_structure_def := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map conjugate_clm) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K conjugate_clm).toLinearEquiv
  have hm : Module.finrank ℚ (K.map conjugate_clm) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K conjugate_clm).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map conjugate_clm, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, eval_tuple _ (stab_u K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map conjugate_clm) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map conjugate_clm) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2
