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

@[simp] theorem rep_at_infinity_equals_one_zero : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem rep_coe_eq_onepoint_representations_gl2_action (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def cross_product_2d_onepoint_representations_gl2_action (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem rep_cross_product_nondegenerate {s t : OnePoint K} : cross_product_2d_onepoint_representations_gl2_action (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [cross_product_2d_onepoint_representations_gl2_action, sub_eq_zero]

theorem cross_product_smul_left (r : K) (x y : Fin 2 → K) : cross_product_2d_onepoint_representations_gl2_action (r • x) y = r * cross_product_2d_onepoint_representations_gl2_action x y := by
  simp only [cross_product_2d_onepoint_representations_gl2_action, Pi.smul_apply, smul_eq_mul]
  ring

theorem cross_product_matrix_transform (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    cross_product_2d_onepoint_representations_gl2_action (M *ᵥ x) (M *ᵥ y) = M.det * cross_product_2d_onepoint_representations_gl2_action x y := by
  simp only [cross_product_2d_onepoint_representations_gl2_action, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem gl2_onepoint_rep_scaling (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem gl2_onepoint_rep_scaling_unique {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := gl2_onepoint_rep_scaling γ c
  have hw : cross_product_2d_onepoint_representations_gl2_action (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, cross_product_smul_left]
    simp [cross_product_2d_onepoint_representations_gl2_action, mul_comm]
  rw [cross_product_smul_left] at hw
  exact rep_cross_product_nondegenerate.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem gl2_sharp_triple_transitivity {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : cross_product_2d_onepoint_representations_gl2_action (rep s) (rep t) ≠ 0 := fun h => h₁ (rep_cross_product_nondegenerate.1 h)
  have ha : cross_product_2d_onepoint_representations_gl2_action (rep u) (rep t) ≠ 0 := fun h => h₃ (rep_cross_product_nondegenerate.1 h).symm
  have hb : cross_product_2d_onepoint_representations_gl2_action (rep s) (rep u) ≠ 0 := fun h => h₂ (rep_cross_product_nondegenerate.1 h)
  set a := cross_product_2d_onepoint_representations_gl2_action (rep u) (rep t) with ha'
  set b := cross_product_2d_onepoint_representations_gl2_action (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have det_bound_divisibility : M.det ≠ 0 := by
    have : M.det = a * b * cross_product_2d_onepoint_representations_gl2_action (rep s) (rep t) := by
      simp only [M, det_fin_two_of, cross_product_2d_onepoint_representations_gl2_action]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M det_bound_divisibility, gl2_onepoint_rep_scaling_unique (r := a) ?_,
    gl2_onepoint_rep_scaling_unique (r := b) ?_, gl2_onepoint_rep_scaling_unique (r := cross_product_2d_onepoint_representations_gl2_action (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', cross_product_2d_onepoint_representations_gl2_action] <;> ring

theorem gl2_triple_to_triple_mapping {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := gl2_sharp_triple_transitivity h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := gl2_sharp_triple_transitivity h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.jacobian_product
