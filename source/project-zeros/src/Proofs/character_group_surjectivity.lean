import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.finite_units_characters

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem injective_char_map_surjective {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := invariant_function_structure.artin_l_frobenius.sign_maps_zeta_bounds.characters_finite
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := invariant_function_structure.artin_l_frobenius.sign_maps_zeta_bounds.card_characters_eq_card_Q
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := invariant_function_structure.artin_l_frobenius.sign_maps_zeta_bounds.card_characters_eq_card_Q
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
