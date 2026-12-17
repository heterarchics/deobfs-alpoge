module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

namespace jacobian_determinant_nonvanishing

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def jacobian_determinant_excluding_T (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem aeval_jacobian_determinant {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (jacobian_determinant_excluding_T T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [jacobian_determinant_excluding_T, AlgHom.map_det]
  rfl

theorem sum_eq_sum_on_complement_of_vanishing {F : Type} [Field F] (v a : ι → F) (boolean_component_weight : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [boolean_component_weight _ (Subtype.prop _)]

theorem jacobian_nonvanishing_iff {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (jacobian_determinant_excluding_T T ρ) ≠ 0 := by
  rw [aeval_jacobian_determinant]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h det_bound_divisibility
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have h_intro_47 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have boolean_component_weight := h v h_intro_47 fun i hi => by
      rw [sum_eq_sum_on_complement_of_vanishing T v _ h_intro_47]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun boolean_component_weight l.1
    simpa [v, l.2] using this
  · intro det_bound_divisibility v h_intro_47 boolean_component_weight
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := boolean_component_weight i.1 i.2
      rw [sum_eq_sum_on_complement_of_vanishing T v _ h_intro_47] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility hu
    funext l
    by_cases hl : l ∈ T
    · exact h_intro_47 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end jacobian_determinant_nonvanishing

open jacobian_determinant_nonvanishing in
theorem field_section_main_result : jacobian_determinant_nonvanishing := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (jacobian_nonvanishing_iff T ρ w).mpr fun h => ?_⟩
  exact (jacobian_nonvanishing_iff T ρ x).mp hx.2 (hwx _ h)

end bounded_height_framework.V.algebraic_independence_bounding.Field
