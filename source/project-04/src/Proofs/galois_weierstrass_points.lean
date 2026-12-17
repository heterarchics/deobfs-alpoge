module
public import Proofs.galois_action_matrix_rep

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def affine_point_to_element {F : Type} [Field F] {W : WeierstrassCurve F} :
    weierstrass_points_algebraic_closure W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def point_y_coord {F : Type} [Field F] {W : WeierstrassCurve F} :
    weierstrass_points_algebraic_closure W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem galois_fixes_coordinates_implies_fixes_point {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W)
    (hx : σ (affine_point_to_element P) = affine_point_to_element P) (hy : σ (point_y_coord P) = point_y_coord P) : galois_action_morphism_group W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [affine_point_to_element, point_y_coord] at hx hy
    simp only [galois_action_morphism_group, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem exists_finite_extension_with_bounded_galois_action {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W} (he : full_p_torsion_embedding W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (galois_to_gl_hom_j_invariant_torsion he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => affine_point_to_element (e v)) ∪ Set.range (fun v => point_y_coord (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have existence_special_eigenvector : ∀ v, galois_action_morphism_group W σ (e v) = e v := fun v =>
    galois_fixes_coordinates_implies_fixes_point σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : galois_to_gl_hom_j_invariant_torsion he σ = 1 := galois_gl_hom_unique he fun v => by simpa using existence_special_eigenvector v
  exact h1

end valuation_height_bounds_4.entropy_structure
