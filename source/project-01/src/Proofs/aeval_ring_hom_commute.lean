import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial

private lemma ring_hom_commutes_with_aeval_witt_vector_pair_constructions {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_commutes_with_ring_hom_holds : aeval_commutes_with_ring_hom_germ_extension_and_height_bounds := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact ring_hom_commutes_with_aeval_witt_vector_pair_constructions 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => ring_hom_commutes_with_aeval_witt_vector_pair_constructions j c P⟩
  have complex_sign_to_zmod2 : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [bounded_height_framework_2.V.pointed_stalk_hom.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => complex_sign_to_zmod2 (c k) (hc k)
  rw [hcomp, complex_sign_to_zmod2 _ hmem, ← ring_hom_commutes_with_aeval_witt_vector_pair_constructions 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
