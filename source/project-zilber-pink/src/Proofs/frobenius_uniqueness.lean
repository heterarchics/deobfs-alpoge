import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem arith_frob_uniqueness_artin_l_function_frobenius {σ τ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hI : Q.inertia Gal(L/K) = ⊥) (h1 : IsArithFrobAt (𝓞 K) σ Q)
    (h2 : IsArithFrobAt (𝓞 K) τ Q) : σ = τ := by
  have h := h1.mul_inv_mem_inertia h2
  rw [hI, Subgroup.mem_bot] at h
  exact mul_inv_eq_one.mp h

private theorem frob_order_eq_inertia_degree {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) := by
  classical
  have : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  let : Field ((𝓞 K) ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  have : Finite ((𝓞 K) ⧸ Q.under (𝓞 K)) :=
    Finite.of_injective _ Ideal.algebraMap_quotient_injective
  let : Fintype ((𝓞 K) ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  let φ := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) Gal(L/K)
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    ext g
    constructor
    · intro hg
      have hg' : (g : Gal(L/K)) ∈ Q.inertia Gal(L/K) := fun x => hg x
      rw [hI, Subgroup.mem_bot] at hg'
      exact (Subgroup.mem_bot).mpr (Subtype.ext hg')
    · intro hg
      rw [Subgroup.mem_bot] at hg
      rw [hg]
      exact Subgroup.one_mem _
  have hφ : φ ⟨σ, hσ.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ Q.under (𝓞 K)) ((𝓞 L) ⧸ Q) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hσ.mk_apply x
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hc : orderOf σ =
      orderOf (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q) :=
    Subgroup.orderOf_coe (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q)
  rw [hc, ← orderOf_injective φ hinj, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q]

theorem frob_stabilizer_is_zpowers {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/K) Q = Subgroup.zpowers σ := by
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/K))
    (Q.under (𝓞 K)) Q
  rw [hI, Subgroup.card_bot, one_mul] at hcard
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact (Subgroup.zpowers_le (G := Gal(L/K))).mpr hσ.mem_stabilizer
  · rw [hcard, Nat.card_zpowers, frob_order_eq_inertia_degree hI hσ]

theorem frob_order_eq_inertia_degree_v2 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) :=
  frob_order_eq_inertia_degree hI hσ

theorem trivial_inertia_iff_unramified {Q : Ideal (𝓞 L)} [Q.IsMaximal] :
    Q.inertia Gal(L/K) = ⊥ ↔ Q.ramificationIdx (𝓞 K) = 1 := by
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K)]

end

end artin_l_function_frobenius
end invariant_function_structure
