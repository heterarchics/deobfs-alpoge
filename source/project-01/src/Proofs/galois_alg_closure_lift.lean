import Proofs.profinite_integer_matrix

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.approximation_data_structure_inner_product_convergence
open complex_torus_lattice Polynomial
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem lift_ring_aut_commutes_with_embedding (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem box_f_component {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [lift_ring_aut_commutes_with_embedding, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : field_structure_def} (hK : ∀ x : K, e x ∈ k) (σ : lie_algebra_slice_axioms_bundle k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := box_f_component e (by rw [lift_ring_aut_commutes_with_embedding]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := box_f_component e (by rw [lift_ring_aut_commutes_with_embedding]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := box_f_component e (by simp [lift_ring_aut_commutes_with_embedding])
  map_add' x y := box_f_component e (by simp [lift_ring_aut_commutes_with_embedding])
  commutes' c := box_f_component e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem alg_equiv_from_galois_group_apply {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : field_structure_def} (hK : ∀ x : K, e x ∈ k) (σ : lie_algebra_slice_axioms_bundle k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : field_structure_def} (hK : ∀ x : K, e x ∈ k) :
    lie_algebra_slice_axioms_bundle k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => box_f_component e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, alg_equiv_from_galois_group_apply, alg_equiv_from_galois_group_apply, alg_equiv_from_galois_group_apply]
    exact box_f_component e (by rw [lift_ring_aut_commutes_with_embedding, lift_ring_aut_commutes_with_embedding]; rfl)

theorem galois_hom_commutes_with_embedding {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : field_structure_def} (hK : ∀ x : K, e x ∈ k) (σ : lie_algebra_slice_axioms_bundle k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := lift_ring_aut_commutes_with_embedding e _ _

end complex_torus_lattice.P.approximation_data_structure_inner_product_convergence
