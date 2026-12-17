module
public import Auxiliary.permutation_action_coloring
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D automorphic_data_structure_automorphic_equivariance_bounds X : Type} [Fintype D] [Fintype automorphic_data_structure_automorphic_equivariance_bounds]

abbrev good_structure_bundle (D automorphic_data_structure_automorphic_equivariance_bounds : Type) := (Bool × D × D) ⊕ automorphic_data_structure_automorphic_equivariance_bounds
abbrev hypothesis_structure_nonzero_weights (D automorphic_data_structure_automorphic_equivariance_bounds : Type) := D × D × D × automorphic_data_structure_automorphic_equivariance_bounds
abbrev m_def (D automorphic_data_structure_automorphic_equivariance_bounds : Type) := {k : D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def origin_point (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) : D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def single_index (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) : D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma sum_elim_bijective : (Sum.elim Subtype.val (Sum.elim origin_point single_index) :
    m_def D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ => ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [origin_point, single_index] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def swap_flag : Bool → good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds → good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma flip_involutive_on_left (b) (l : good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) : swap_flag b (swap_flag b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma flip_fixes_right (b) (l : automorphic_data_structure_automorphic_equivariance_bounds) : swap_flag (D := D) b (.inr l) = .inr l := by
  cases b <;> rfl
def flip_pair_components (b b' : Bool) (k : m_def D automorphic_data_structure_automorphic_equivariance_bounds) : m_def D automorphic_data_structure_automorphic_equivariance_bounds := ⟨(k.1.1, swap_flag b k.1.2.1, swap_flag b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma conditional_flip_involutive (b : Bool) (b' : D → Bool) :
    Function.Involutive fun k : m_def D automorphic_data_structure_automorphic_equivariance_bounds => flip_pair_components b (b' k.1.1) k := by
  intro k; exact Subtype.ext (by simp [flip_pair_components])
def perm_from_sum_elim (π : D → Equiv.Perm X) : good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def shifted_finsupp_construction (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) : Fin 4 → good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds := ![(origin_point g).2.1, (single_index g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def beta_characterization_via_ring_hom (π : D → Equiv.Perm X) (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def eval_theta (π : D → Equiv.Perm X) : m_def D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (perm_from_sum_elim π k.1.2.2 * π k.1.1) (perm_from_sum_elim π k.1.2.1))
    fun g b => π (cond b g.2.1 g.1)

end
end sorting_network_permutation_bounds
