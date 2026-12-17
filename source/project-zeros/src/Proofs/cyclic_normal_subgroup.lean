module

public import Proofs.induced_char_irreducible_rep

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module


theorem has_cyclic_normal_p_subgroup.indexed_set_is_subgroup {H : Type*} [Group H] [Finite H] (hH : has_cyclic_normal_p_subgroup H)
    (S : Subgroup H) : has_cyclic_normal_p_subgroup S := by
  obtain ⟨p, C, hp, hcyc, hN, hcop, k, hk⟩ := hH
  let f : C.subgroupOf S →* C := MonoidHom.mk' (fun x => ⟨((x : S) : H), x.2⟩) (fun a b => rfl)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : C => (y : H)) h))
  haveI := hN
  have hdvd : C.relIndex S ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.relIndex_dvd_index_of_normal (H := C) (K := S)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, C.subgroupOf S, hp, isCyclic_of_injective f hf, hN.subgroupOf S,
    Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_injective f hf) hcop, j, hj⟩

theorem has_cyclic_normal_p_subgroup.quotient_inherits_property {H Q : Type*} [Group H] [Group Q] [Finite H]
    (hH : has_cyclic_normal_p_subgroup H) (π : H →* Q) (hπ : Function.Surjective π) : has_cyclic_normal_p_subgroup Q := by
  obtain ⟨p, C, hp, hcyc, hN, hcop, k, hk⟩ := hH
  have hdvd : (C.map π).index ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.index_map_dvd (H := C) hπ
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, C.map π, hp, isCyclic_of_surjective (π.subgroupMap C) (π.subgroupMap_surjective C),
    hN.map π hπ, Nat.Coprime.coprime_dvd_left (Subgroup.card_map_dvd (H := C) π) hcop, j, hj⟩

end spectral_character_approximation
