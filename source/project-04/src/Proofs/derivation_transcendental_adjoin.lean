import Proofs.valuation_wronskian_bound_2

set_option autoImplicit false
namespace derivation_approximation_framework.derivation_vanishing_ideal
open IntermediateField Set
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K] (j : K →ₐ[k] L)

theorem exists_derivation_extending [Algebra.IsAlgebraic k F] (fr : adjoin F (range j) = ⊤) (δ : Derivation k K K) : ∃ d : Derivation k L L, ∀ a, d (j a) = j (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra K L := (j : K →+* L).toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (j.commutes c).symm
  have : Algebra.IsAlgebraic K L := ⟨fun a => by
    have ha : a ∈ adjoin F (range j) := fr.ge mem_top
    induction ha using adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact isAlgebraic_algebraMap y
    | algebraMap c => exact (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top K
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy⟩
  exact transcendence_bounded_freeness.dual_pair_separation.J.derivation_extension_separable δ

theorem transcendental_adjoin_proper (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (rat : derivation_approximation_framework.eventually_prime_field_condition) (gt : GT.transcendence_basis_derivation_property k K) (fr : adjoin F (range j) = ⊤) (K₀ : IntermediateField F L) (t : L) (tr : Transcendental K₀ t) :
    adjoin K₀ {t} ≠ ⊤ := fun main_conclusion_quotients_generate_valuation_conditions => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : IsScalarTower k K₀ L := .of_algebraMap_eq fun _ => rfl
  refine rat K₀ L t tr main_conclusion_quotients_generate_valuation_conditions (sub k K₀ L K j gt ⟨{t}, by rw [Finset.coe_singleton, main_conclusion_quotients_generate_valuation_conditions]⟩ ?_)
  rw [adjoin_eq_top_of_adjoin_eq_top F fr]
  exact ⟨fun a => isAlgebraic_algebraMap (⟨a, mem_top⟩ : (⊤ : IntermediateField K₀ L))⟩

end derivation_approximation_framework.derivation_vanishing_ideal
