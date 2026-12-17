import Proofs.derivation_height_bundle
import Proofs.valuation_conductor_properties

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle
namespace minpoly_height_bound_property

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step

theorem valuation_sum_product {K F σ : Type} [Field K] [Field F] [Fintype σ] (z : pointed_stalk_hom K F) (a d : σ → K)
    (ha : ∀ i, a i ∈ z.A) (hd : ∀ i, d i ∈ z.A) : z.val (∑ i, a i * d i) = ∑ i, z.val (a i) * z.val (d i) := by
  have h := valuation_aeval_commutation.val_respects_aeval z (Sum.elim a d) (Sum.elim (fun i => z.val (a i)) fun i => z.val (d i))
    (fun i => by rcases i with i | i <;> exact ⟨by simp [ha, hd], by simp⟩)
    (∑ i, X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (σ ⊕ σ) ℤ)
  simpa using h.2

theorem algebraic_independence_sum_extension {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H = aeval (φ ∘ fun o : Option τ => o.elim x y) H :=
        congrArg (fun s => aeval s H) (funext fun o => by cases o <;> rfl)
    _ = 0 := by rw [← valuation_aeval_commutation.ring_hom_commutes_with_aeval_adic_valuation_main_theorems, hz, map_zero]

theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  simp [Nat.one_le_two_pow]

end minpoly_height_bound_property
end bounded_height_framework.height_conjecture_bundle
