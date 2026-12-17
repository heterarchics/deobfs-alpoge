module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace valuation_aeval_commutation

theorem val_agrees_with_phi_valuation_filtration_derivatives {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

theorem ring_hom_comm_aeval {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem val_respects_aeval {K F ι : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, ring_hom_comm_aeval]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, val_agrees_with_phi_valuation_filtration_derivatives z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, ring_hom_comm_aeval, hφ]

theorem valuation_preserves_ite_one_zero {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
    exact z.φ.map_one
  · rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
    exact z.φ.map_zero

end valuation_aeval_commutation

open valuation_aeval_commutation in
theorem field_solution_compatibility_under_embedding : solution_compatibility_under_embedding := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' boolean_component_weight hx hA s l
  have hT : trivial_square_zero_spec ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, valuation_preserves_ite_one_zero]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (val_respects_aeval z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (val_respects_aeval z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← val_agrees_with_phi_valuation_filtration_derivatives z (hA s l), ← val_agrees_with_phi_valuation_filtration_derivatives z, (val_respects_aeval z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ boolean_component_weight hT) s) l).symm

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
