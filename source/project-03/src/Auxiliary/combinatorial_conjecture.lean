module
public import Auxiliary.rank_in_subset_injective

@[expose] public section

namespace combinatorial_variance_and_discrepancy
open Finset cone_color_count sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
variable [Val]

def lattice_matching_encoding : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → bool_vec k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → bool_vec k), ∃ (pos : ℕ → J → bool_vec k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end combinatorial_variance_and_discrepancy
