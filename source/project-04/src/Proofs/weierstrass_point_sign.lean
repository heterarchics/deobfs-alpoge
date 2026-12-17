module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

theorem weierstrass_same_x_implies_negation {K : Type} [Field K] {E : WeierstrassCurve K}
    {P Q : E.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep ?_
  rcases P with _ | ⟨hP'⟩
  · exact absurd WeierstrassCurve.Affine.Point.zero_def.symm hP
  rcases Q with _ | ⟨hQ'⟩
  · exact absurd WeierstrassCurve.Affine.Point.zero_def.symm hQ
  simp only [WeierstrassCurve.Affine.Point.xRep_some] at h ⊢
  simpa using h

theorem pointwise_sign_dichotomy_for_additive_maps {p : ℕ} {A : Type*} [AddCommGroup A]
    (f g : (Fin 2 → ZMod p) →+ A) (h : ∀ v, f v = g v ∨ f v = -g v) :
    f = g ∨ f = -g := by
  by_contra kernel_nonzero
  obtain ⟨h1, h2⟩ := not_or.mp kernel_nonzero
  obtain ⟨v, fatou_component⟩ := DFunLike.ne_iff.mp h1
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp h2
  rw [AddMonoidHom.neg_apply] at hw
  have hv' : f v = -g v := (h v).resolve_left fatou_component
  have hw' : f w = g w := (h w).resolve_right hw
  rcases h (v + w) with h3 | h3
  · rw [map_add, map_add, hv', hw'] at h3
    exact fatou_component (hv'.trans (add_right_cancel h3))
  · rw [map_add, map_add, hv', hw', neg_add] at h3
    exact hw (hw'.trans (add_left_cancel h3))

end valuation_height_bounds_4.entropy_structure
