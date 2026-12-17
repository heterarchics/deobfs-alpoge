import Proofs.height_bound_valuation_transfer
import Proofs.schneider_height_inequality

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties
open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K} {F : Type} [Field F] [Algebra F L]

theorem generators_in_valuation_ring (X : auxiliary_polynomial_system_height_bound_transcendence L K) (F : Type) [Field F] [Algebra F L] (i : Fin (X.M + 1)) :
    X.x i ∈ galois_descent_specialization_result X F :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem base_field_in_valuation_ring (X : auxiliary_polynomial_system_height_bound_transcendence L K) (F : Type) [Field F] [Algebra F L] (c : F) :
    algebraMap L K (algebraMap F L c) ∈ galois_descent_specialization_result X F :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem specialization_compatibility_height_valuation_transfer.val_one_eq {s : pointed_stalk_hom K F} {y : Fin (X.M + 1) → F} (hc : specialization_compatibility_height_valuation_transfer X s.A s.φ y)
    {G H : MvPolynomial (Fin (X.M + 1)) L} {e : ℕ} (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_elimination_bound : aeval (algebraMap F L ∘ y) H ≠ 0) (hm : aeval X.x G / aeval X.x H ∈ galois_descent_specialization_result X F) {c : F}
    (h_s_c_ne_zero : algebraMap F L c = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H) :
    aeval X.x G / aeval X.x H ∈ s.A ∧ s.val (aeval X.x G / aeval X.x H) = c := by
  obtain ⟨h, frame_derivative_formula⟩ := hc.2 G H e hG hH h_elimination_bound hm
  exact ⟨h, by rw [val_agrees_with_phi_height_bound_roth_theorem_2 s h]; exact (algebraMap F L).injective (frame_derivative_formula.trans h_s_c_ne_zero.symm)⟩

theorem specialization_compatibility_height_valuation_transfer.val_of_x {s : pointed_stalk_hom K F} {y : Fin (X.M + 1) → F} (hc : specialization_compatibility_height_valuation_transfer X s.A s.φ y)
    (i b : Fin (X.M + 1)) (hb : y b ≠ 0) : X.x i / X.x b ∈ s.A ∧ s.val (X.x i / X.x b) = y i / y b := by
  obtain ⟨h1, h2⟩ := hc.val_one_eq (G := MvPolynomial.X i) (H := MvPolynomial.X b) (isHomogeneous_X (R := L) i)
    (isHomogeneous_X (R := L) b) (by rw [aeval_X]; exact (map_ne_zero _).2 hb)
    (by rw [aeval_X, aeval_X]; exact div_mem (generators_in_valuation_ring X F i) (generators_in_valuation_ring X F b))
    (c := y i / y b) (by rw [aeval_X, aeval_X, map_div₀]; rfl)
  rw [aeval_X, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem specialization_compatibility_height_valuation_transfer.valuation_extension_poly_over_power {s : pointed_stalk_hom K F} {y : Fin (X.M + 1) → F} (hc : specialization_compatibility_height_valuation_transfer X s.A s.φ y)
    {G : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ} (hG : G.IsHomogeneous d) (b : Fin (X.M + 1)) (hb : y b ≠ 0)
    (hm : aeval X.x G ∈ galois_descent_specialization_result X F) {a : F} (ha : algebraMap F L a = aeval (algebraMap F L ∘ y) G) :
    aeval X.x G / X.x b ^ d ∈ s.A ∧ s.val (aeval X.x G / X.x b ^ d) = a / y b ^ d := by
  obtain ⟨h1, h2⟩ := hc.val_one_eq (H := MvPolynomial.X b ^ d) hG (isHomogeneous_X_pow (R := L) b d)
    (by rw [map_pow, aeval_X]; exact pow_ne_zero _ ((map_ne_zero _).2 hb))
    (by rw [map_pow, aeval_X]; exact div_mem hm (pow_mem (generators_in_valuation_ring X F b) d))
    (c := a / y b ^ d) (by rw [map_div₀, map_pow, ha, map_pow, aeval_X]; rfl)
  rw [map_pow, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem specialization_compatibility_height_valuation_transfer.map_ne_zero_2 {s : pointed_stalk_hom K F} {y : Fin (X.M + 1) → F} (hc : specialization_compatibility_height_valuation_transfer X s.A s.φ y)
    (hy : algebraMap F L ∘ y ≠ 0) (b : Fin (X.M + 1)) (hx : ∀ i, X.x i / X.x b ∈ s.A) : y b ≠ 0 := by
  obtain ⟨c, hc0⟩ := Function.ne_iff.1 hy
  have hyc : y c ≠ 0 := fun h => hc0 (by simp [h])
  obtain ⟨h1, h2⟩ := hc.val_of_x b c hyc
  have H_product_rule : X.x b / X.x c * (X.x c / X.x b) = 1 := by
    have := X.x_ne b
    have := X.x_ne c
    field_simp
  have frame_derivative_formula : s.val (X.x b / X.x c) * s.val (X.x c / X.x b) = 1 := by
    rw [← valuation_val_mul s h1 (hx c), H_product_rule, ring_hom_preserves_one_discriminant_height_main s]
  intro hb
  rw [h2, hb, zero_div, zero_mul] at frame_derivative_formula
  exact zero_ne_one frame_derivative_formula

theorem adjoin_subset_valuation_ring_height_valuation_transfer [Algebra F K] [IsScalarTower F L K] {a : K}
    (h : a ∈ IntermediateField.adjoin F (Set.range X.x)) : a ∈ galois_descent_specialization_result X F := by
  change a ∈ (IntermediateField.adjoin F (Set.range X.x)).toSubfield at h
  rw [IntermediateField.adjoin_toSubfield, IsScalarTower.algebraMap_eq F L K, RingHom.coe_comp] at h
  exact h

theorem specialization_compatibility_height_valuation_transfer.val_algebraMap_eq_id {s : pointed_stalk_hom K F} {y : Fin (X.M + 1) → F} (hc : specialization_compatibility_height_valuation_transfer X s.A s.φ y) (c : F) :
    algebraMap L K (algebraMap F L c) ∈ s.A ∧ s.val (algebraMap L K (algebraMap F L c)) = c := by
  obtain ⟨h1, h2⟩ := hc.val_one_eq (G := MvPolynomial.C (algebraMap F L c)) (H := 1) (e := 0)
    (by apply isHomogeneous_C) (by apply isHomogeneous_one) (by rw [map_one]; exact one_ne_zero)
    (by rw [aeval_C, map_one, div_one]; exact base_field_in_valuation_ring X F c)
    (c := c) (by rw [aeval_C, map_one, div_one]; rfl)
  rw [aeval_C, map_one, div_one] at h1 h2
  exact ⟨h1, h2⟩

def trivial_valuation_height_valuation_transfer (F : Type) [Field F] : pointed_stalk_hom F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem trivial_valuation_val_id {F : Type} [Field F] (a : F) : (trivial_valuation_height_valuation_transfer F).val a = a := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 (trivial_valuation_height_valuation_transfer F) (Subring.mem_top a)]
  rfl

theorem polynomial_ring_is_integral_closure (F : Type) [Field F] : schneider_transcendence_height.dominates_or_invertible (trivial_valuation_height_valuation_transfer F) := fun a => Or.inl (Subring.mem_top a)

end bounded_height_framework.height_valuation_transfer
