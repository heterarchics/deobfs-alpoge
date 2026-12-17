module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace valuation_aeval_commutation

theorem field_val_agrees_with_phi {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

theorem map_aeval_eq_subst {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem valuation_val_aeval {K F ι : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, map_aeval_eq_subst]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, field_val_agrees_with_phi z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [field_val_agrees_with_phi z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, map_aeval_eq_subst, hφ]

theorem val_preserves_ite_one_zero {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [field_val_agrees_with_phi z z.A.one_mem]
    exact z.φ.map_one
  · rw [field_val_agrees_with_phi z z.A.zero_mem]
    exact z.φ.map_zero

end valuation_aeval_commutation

open valuation_aeval_commutation in
theorem field_solution_compatibility_under_embedding : solution_compatibility_under_embedding := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' boolean_component_weight hx hA s l
  have hT : trivial_square_zero_spec ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, val_preserves_ite_one_zero]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (valuation_val_aeval z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, field_val_agrees_with_phi z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, field_val_agrees_with_phi z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (valuation_val_aeval z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← field_val_agrees_with_phi z (hA s l), ← field_val_agrees_with_phi z, (valuation_val_aeval z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ boolean_component_weight hT) s) l).symm

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
