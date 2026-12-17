module
public import Proofs.weierstrass_galois_data

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem surjectivity_from_torsion {G : Type} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (e₁ e₂ : (Fin 2 → ZMod p) →+ G) (cubic_diophantine_bound_for_helper_fn : ∀ T, p • T = 0 → T ∈ e₂.range) (v : Fin 2 → ZMod p) :
    ∃ w, e₂ w = e₁ v := by
  have fatou_component : p • v = 0 := by
    ext i
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (cubic_diophantine_bound_for_helper_fn _ (by rw [← map_nsmul, fatou_component, map_zero]))

theorem matrix_equivalence_of_injective_maps {G : Type} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (e₁ e₂ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (cubic_diophantine_bound_for_helper_fn : ∀ T, p • T = 0 → T ∈ e₂.range) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod p), P.det ≠ 0 ∧ ∀ v, e₁ v = e₂ (P.mulVec v) := by
  classical
  choose g hg using surjectivity_from_torsion p e₁ e₂ cubic_diophantine_bound_for_helper_fn
  let g' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := h₂ (by simp [hg])
      map_add' := fun v w => h₂ (by simp [hg]) }
  let L := g'.toZModLinearMap p
  have hL : ∀ v, LinearMap.toMatrix' L *ᵥ v = g v := fun v => LinearMap.toMatrix'_mulVec L v
  refine ⟨LinearMap.toMatrix' L, ?_, fun v => by rw [hL, hg]⟩
  have hinj : Function.Injective (LinearMap.toMatrix' L).mulVec := by
    intro v w hvw
    have hvw' : g v = g w := by rw [← hL, ← hL]; exact hvw
    apply h₁
    rw [← hg v, ← hg w, hvw']
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))

end valuation_height_bounds_4.entropy_structure
