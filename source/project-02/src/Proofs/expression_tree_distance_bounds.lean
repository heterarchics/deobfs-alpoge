module

public import Proofs.empty_module_placeholder_3
public import Proofs.boolean_free_lattice_eval

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

def expression_node_count {α : Type} : boolean_formula α → ℕ
  | .atom _ => 1
  | .sup x y => expression_node_count x + expression_node_count y
  | .inf x y => expression_node_count x + expression_node_count y
theorem node_count_map_invariant {α β : Type} (f : α → β) (x : boolean_formula α) : expression_node_count (x.map f) = expression_node_count x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [valued_complete_lattice L] [valued_complete_lattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem node_count_at_least_one (x : boolean_formula α) : 1 ≤ expression_node_count x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem satisfies_implies_nonempty {q : α → Prop} {x : boolean_formula α} (hx : x.holds_free_lattice_evaluation q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem dist_sup_add_le (a a' b b' : L) : valued_lattice.join_meet_val_diff (a ⊔ b) (a' ⊔ b') ≤ valued_lattice.join_meet_val_diff a a' + valued_lattice.join_meet_val_diff b b' := by
  have h := valued_lattice.dist_sup_le_dist b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [valued_lattice.triangle_inequality_relation (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valued_lattice.dist_sup_le_dist a a' b]

private theorem dist_inf_add_le (a a' b b' : L) : valued_lattice.join_meet_val_diff (a ⊓ b) (a' ⊓ b') ≤ valued_lattice.join_meet_val_diff a a' + valued_lattice.join_meet_val_diff b b' := by
  have h := valued_lattice.dist_inf_le_dist b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [valued_lattice.triangle_inequality_relation (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), valued_lattice.dist_inf_le_dist a a' b]

private theorem local_discrepancy_bound (a a' b b' : L) :
    |valued_lattice.rel a b - valued_lattice.rel a' b'| ≤ valued_lattice.join_meet_val_diff a a' + valued_lattice.join_meet_val_diff b b' := by
  rw [valued_lattice.symmetric_rel_decomposition, valued_lattice.symmetric_rel_decomposition, abs_le]
  constructor <;> linarith [valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 a a' b, valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 a' b' b, valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 a' a b',
    valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 a b b', valued_lattice.rel_nonneg_modular_lattice_metric_2 a a', valued_lattice.rel_nonneg_modular_lattice_metric_2 a' a, valued_lattice.rel_nonneg_modular_lattice_metric_2 b b',
    valued_lattice.rel_nonneg_modular_lattice_metric_2 b' b]

private theorem dist_sup_image_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : valued_lattice.join_meet_val_diff (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [valued_lattice.val_add_lattice S S', valued_lattice.val_add_lattice (f S) (f S')]

theorem expression_eval_error_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.join_meet_val_diff (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ valued_lattice.join_meet_val_diff (f (x.eval s)) (x.eval b) ≤ (5 * expression_node_count x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := satisfies_implies_nonempty hx
    exact (valued_lattice.symmetric_rel_nonneg ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [expression_node_count]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨interleave_sequences_transcendental_element_existence, formal_derivative_of_bivariate_poly⟩ := ih hx.1
    obtain ⟨my, vanishing_on_invertible_R_matrices⟩ := ih' hx.2
    refine ⟨⟨interleave_sequences_transcendental_element_existence.1.trans le_sup_left, sup_le interleave_sequences_transcendental_element_existence.2 my.2⟩, ?_⟩
    have h₁ := dist_sup_image_bound inf len interleave_sequences_transcendental_element_existence my
    have h₂ := dist_sup_add_le (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := valued_lattice.triangle_inequality_relation (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [boolean_formula.eval, expression_node_count]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨interleave_sequences_transcendental_element_existence, formal_derivative_of_bivariate_poly⟩ := ih hx.1
    obtain ⟨my, vanishing_on_invertible_R_matrices⟩ := ih' hx.2
    refine ⟨⟨le_inf interleave_sequences_transcendental_element_existence.1 my.1, inf_le_left.trans interleave_sequences_transcendental_element_existence.2⟩, ?_⟩
    have h₂ := dist_inf_add_le (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [boolean_formula.eval, expression_node_count, inf _ _ my.1]
    push_cast
    linarith

theorem expression_rel_difference_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.join_meet_val_diff (f (s a)) (b a) ≤ e)
    (hy : y.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.join_meet_val_diff (f (s a)) (b a) ≤ e) :
    |valued_lattice.rel (x.eval s) (y.eval s) - valued_lattice.rel (x.eval b) (y.eval b)| ≤ 5 * (expression_node_count x + expression_node_count y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := satisfies_implies_nonempty hx
    exact (valued_lattice.symmetric_rel_nonneg ..).trans ha
  obtain ⟨interleave_sequences_transcendental_element_existence, formal_derivative_of_bivariate_poly⟩ := expression_eval_error_bound inf len hx
  obtain ⟨my, vanishing_on_invertible_R_matrices⟩ := expression_eval_error_bound inf len hy
  have e₁ := abs_le.1 (len _ interleave_sequences_transcendental_element_existence.1 interleave_sequences_transcendental_element_existence.2)
  have e₂ := abs_le.1 (len _ (le_inf interleave_sequences_transcendental_element_existence.1 my.1) (inf_le_left.trans interleave_sequences_transcendental_element_existence.2))
  have e₃ := abs_le.1 (local_discrepancy_bound (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [valued_lattice.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
