module
public import Auxiliary.combinatorial_variance_class

@[expose] public section

namespace combinatorial_variance_and_discrepancy
open Finset cone_color_count sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def rank_in_subset {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma rank_lt_card (h : S j) : rank_in_subset S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma rank_injective_circuit_complexity_encoding (h : S i) (h' : S j) (e : rank_in_subset S i = rank_in_subset S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → rank_in_subset S i < rank_in_subset S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
end

end
end combinatorial_variance_and_discrepancy
