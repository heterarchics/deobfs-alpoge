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
variable {D diagonal_structure X : Type} [Fintype D] [Fintype diagonal_structure]

abbrev bounded_mv_polynomial_norm (D diagonal_structure : Type) := (Bool × D × D) ⊕ diagonal_structure
abbrev full_data_transcendence_bounded_freeness (D diagonal_structure : Type) := D × D × D × diagonal_structure
abbrev restricted_triple_subtype (D diagonal_structure : Type) := {k : D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def origin_point (g : full_data_transcendence_bounded_freeness D diagonal_structure) : D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def exp_split_pi_i_16 (g : full_data_transcendence_bounded_freeness D diagonal_structure) : D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma comparison_network_bijection : (Sum.elim Subtype.val (Sum.elim origin_point exp_split_pi_i_16) :
    restricted_triple_subtype D diagonal_structure ⊕ full_data_transcendence_bounded_freeness D diagonal_structure ⊕ full_data_transcendence_bounded_freeness D diagonal_structure → D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [origin_point, exp_split_pi_i_16] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def swap_flag : Bool → bounded_mv_polynomial_norm D diagonal_structure → bounded_mv_polynomial_norm D diagonal_structure
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma swap_flag_involutive (b) (l : bounded_mv_polynomial_norm D diagonal_structure) : swap_flag b (swap_flag b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma swap_flag_fixes_inr (b) (l : diagonal_structure) : swap_flag (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def flip_pair_components (b b' : Bool) (k : restricted_triple_subtype D diagonal_structure) : restricted_triple_subtype D diagonal_structure := ⟨(k.1.1, swap_flag b k.1.2.1, swap_flag b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma flip_pair_involutive (b : Bool) (b' : D → Bool) : Function.Involutive fun k : restricted_triple_subtype D diagonal_structure => flip_pair_components b (b' k.1.1) k :=
  fun k => by simp [flip_pair_components]
def perm_from_sum_elim (π : D → Equiv.Perm X) : bounded_mv_polynomial_norm D diagonal_structure → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def gl_integral_lift (g : full_data_transcendence_bounded_freeness D diagonal_structure) : Fin 4 → bounded_mv_polynomial_norm D diagonal_structure := ![(origin_point g).2.1, (exp_split_pi_i_16 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def aux_mvpoly_construction (π : D → Equiv.Perm X) (g : full_data_transcendence_bounded_freeness D diagonal_structure) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def perm_from_sum_and_group (π : D → Equiv.Perm X) : restricted_triple_subtype D diagonal_structure ⊕ full_data_transcendence_bounded_freeness D diagonal_structure → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (perm_from_sum_elim π k.1.2.2 * π k.1.1) (perm_from_sum_elim π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end sorting_network_permutation_bounds
