module
public import Auxiliary.sorting_network_permutation
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D good_points_density X : Type} [Fintype D] [Fintype good_points_density]

abbrev valuation_le_valuation_core_properties (D good_points_density : Type) := (Bool × D × D) ⊕ good_points_density
abbrev good_tuple (D good_points_density : Type) := D × D × D × good_points_density
abbrev restricted_triple_subtype (D good_points_density : Type) := {k : D × valuation_le_valuation_core_properties D good_points_density × valuation_le_valuation_core_properties D good_points_density // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def map_quadruple_to_restricted_triple_inl (g : good_tuple D good_points_density) : D × valuation_le_valuation_core_properties D good_points_density × valuation_le_valuation_core_properties D good_points_density := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def map_quadruple_to_restricted_triple_inr (g : good_tuple D good_points_density) : D × valuation_le_valuation_core_properties D good_points_density × valuation_le_valuation_core_properties D good_points_density := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma comparison_network_bijection : (Sum.elim Subtype.val (Sum.elim map_quadruple_to_restricted_triple_inl map_quadruple_to_restricted_triple_inr) :
    restricted_triple_subtype D good_points_density ⊕ good_tuple D good_points_density ⊕ good_tuple D good_points_density → D × valuation_le_valuation_core_properties D good_points_density × valuation_le_valuation_core_properties D good_points_density).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [map_quadruple_to_restricted_triple_inl, map_quadruple_to_restricted_triple_inr] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def swap_flag : Bool → valuation_le_valuation_core_properties D good_points_density → valuation_le_valuation_core_properties D good_points_density
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma swap_flag_involutive (b) (l : valuation_le_valuation_core_properties D good_points_density) : swap_flag b (swap_flag b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma swap_flag_fixes_inr (b) (l : good_points_density) : swap_flag (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def flip_pair_components (b b' : Bool) (k : restricted_triple_subtype D good_points_density) : restricted_triple_subtype D good_points_density := ⟨(k.1.1, swap_flag b k.1.2.1, swap_flag b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma flip_pair_involutive (b : Bool) (b' : D → Bool) : Function.Involutive fun k : restricted_triple_subtype D good_points_density => flip_pair_components b (b' k.1.1) k :=
  fun k => by simp [flip_pair_components]
def perm_from_sum_elim (π : D → Equiv.Perm X) : valuation_le_valuation_core_properties D good_points_density → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def product_gaussian_measure (g : good_tuple D good_points_density) : Fin 4 → valuation_le_valuation_core_properties D good_points_density := ![(map_quadruple_to_restricted_triple_inl g).2.1, (map_quadruple_to_restricted_triple_inr g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def perm_four_tuple (π : D → Equiv.Perm X) (g : good_tuple D good_points_density) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def perm_from_sum_and_group (π : D → Equiv.Perm X) : restricted_triple_subtype D good_points_density ⊕ good_tuple D good_points_density → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (perm_from_sum_elim π k.1.2.2 * π k.1.1) (perm_from_sum_elim π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end sorting_network_permutation_bounds
