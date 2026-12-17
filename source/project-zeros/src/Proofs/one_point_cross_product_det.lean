module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.jacobian_product

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_infinity : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem rep_coe_eq_onepoint_representations_gl2_action (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def cross_product_2d_onepoint_representations_gl2_action (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem rep_injective_onepoint_representations_gl2_action {s t : OnePoint K} : cross_product_2d_onepoint_representations_gl2_action (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [cross_product_2d_onepoint_representations_gl2_action, sub_eq_zero]

theorem det2_smul_left (r : K) (x y : Fin 2 → K) : cross_product_2d_onepoint_representations_gl2_action (r • x) y = r * cross_product_2d_onepoint_representations_gl2_action x y := by
  simp only [cross_product_2d_onepoint_representations_gl2_action, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_mul_vec_transform (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    cross_product_2d_onepoint_representations_gl2_action (M *ᵥ x) (M *ᵥ y) = M.det * cross_product_2d_onepoint_representations_gl2_action x y := by
  simp [cross_product_2d_onepoint_representations_gl2_action, det_fin_two]; ring

private theorem one_point_rep_nonzero (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem gl_action_preserves_nonzero_rep (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (one_point_rep_nonzero c)

variable [DecidableEq K]

private theorem equiv_projectivization_mk (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (one_point_rep_nonzero c) := by
  cases c <;> rfl

private theorem proj_commutes_with_tau (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (gl_action_preserves_nonzero_rep γ c) := by
  rw [OnePoint.equivProjectivization_smul, equiv_projectivization_mk, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem gl_action_rep_proportional (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (proj_commutes_with_tau γ c).symm.trans (equiv_projectivization_mk (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => gl_action_preserves_nonzero_rep γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem gl_action_eq_of_rep_proportional {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [proj_commutes_with_tau, equiv_projectivization_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem gl_triple_transitivity {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : cross_product_2d_onepoint_representations_gl2_action x y ≠ 0 := fun h => h₁ (rep_injective_onepoint_representations_gl2_action.1 h)
  set a := cross_product_2d_onepoint_representations_gl2_action (rep u) y / cross_product_2d_onepoint_representations_gl2_action x y; set b := cross_product_2d_onepoint_representations_gl2_action x (rep u) / cross_product_2d_onepoint_representations_gl2_action x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * cross_product_2d_onepoint_representations_gl2_action x y by simp [M, det_fin_two, cross_product_2d_onepoint_representations_gl2_action]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (rep_injective_onepoint_representations_gl2_action.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (rep_injective_onepoint_representations_gl2_action.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [cross_product_2d_onepoint_representations_gl2_action] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, gl_action_eq_of_rep_proportional (r := a) ?_,
    gl_action_eq_of_rep_proportional (r := b) ?_, gl_action_eq_of_rep_proportional (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem gl_triple_transitivity_general {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := gl_triple_transitivity h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := gl_triple_transitivity h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.jacobian_product
