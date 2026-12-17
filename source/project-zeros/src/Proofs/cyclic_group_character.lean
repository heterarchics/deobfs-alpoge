import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem injective_char_implies_cyclic {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) : IsCyclic G := by
  exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp ψ)
    (Units.val_injective.comp hψ)

theorem cyclic_implies_injective_char {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    ∃ ψ : G →* ℂˣ, Function.Injective ψ := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hpos.ne'⟩
  let e : G ≃* rootsOfUnity (Nat.card G) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card G)).symm
  exact ⟨(rootsOfUnity (Nat.card G) ℂ).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

theorem order_two_maps_to_neg_one {G : Type*} [Group G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) {g : G} (hg : orderOf g = 2) : (ψ g : ℂ) = -1 := by
  have h1 : (ψ g : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hg, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : (ψ g : ℂ) ≠ 1 := by
    intro h
    have hu : ψ g = 1 := Units.val_eq_one.mp h
    have : g = 1 := hψ (by rw [hu, map_one])
    rw [this, orderOf_one] at hg
    exact absurd hg (by norm_num)
  exact (mul_self_eq_one_iff.mp (by rw [← sq]; exact h1)).resolve_left h2

end

end artin_l_frobenius

end invariant_function_structure
