module
public import Auxiliary.boolean_branch_agreement

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
open Classical
noncomputable section

def comparator_step {α : Type} [LinearOrder α] {u : ℕ} (l : bool_vec u × Fin u) (it : bool_vec u → α) (p : bool_vec u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def decomposition_data_permutation_extension {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (bool_vec u × Fin u) → (bool_vec u → α) → Prop
  | [], _ => True
  | l :: val_le_sup, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      decomposition_data_permutation_extension key val_le_sup (comparator_step l it)
def sorting_network_exists : Prop := ∀ u, ∃ ly : List (bool_vec u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : bool_vec u → α, decomposition_data_permutation_extension key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end sorting_network_permutation_bounds
