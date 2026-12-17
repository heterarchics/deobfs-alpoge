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
lemma enumeration_index_lt_card (h : S j) : rank_in_subset S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma enumeration_index_injective (h : S i) (h' : S j) (e : rank_in_subset S i = rank_in_subset S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → rank_in_subset S a < rank_in_subset S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra kernel_nonzero_2
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne kernel_nonzero_2) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end combinatorial_variance_and_discrepancy
