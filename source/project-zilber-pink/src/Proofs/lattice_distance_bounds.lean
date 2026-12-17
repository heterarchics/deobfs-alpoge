module

public import Proofs.empty_module_placeholder_3
public import Proofs.free_lattice_evaluation_3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

def expression_node_count {α : Type} : boolean_formula α → ℕ
  | .atom _ => 1
  | .sup x y => expression_node_count x + expression_node_count y
  | .inf x y => expression_node_count x + expression_node_count y
theorem map_preserves_size {α β : Type} (f : α → β) (x : boolean_formula α) : expression_node_count (x.map f) = expression_node_count x := by
  induction x <;> simp_all [expression_node_count, boolean_formula.map, boolean_formula.bind_2]

variable {L L' : Type} [valued_complete_lattice L] [valued_complete_lattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem size_is_at_least_one_unitary_approximation_setup (x : boolean_formula α) : 1 ≤ expression_node_count x := by
  induction x <;> simp only [expression_node_count] <;> omega

private theorem dist_sup_add_le (a a' b b' : L) :
    valued_lattice.D1_lt_d (a ⊔ b) (a' ⊔ b') ≤ valued_lattice.D1_lt_d a a' + valued_lattice.D1_lt_d b b' := by
  have h := valued_lattice.dist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [valued_lattice.edist_triangle_inequality (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valued_lattice.dist_sup_le a a' b]

private theorem dist_inf_add_le (a a' b b' : L) :
    valued_lattice.D1_lt_d (a ⊓ b) (a' ⊓ b') ≤ valued_lattice.D1_lt_d a a' + valued_lattice.D1_lt_d b b' := by
  have h := valued_lattice.dist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [valued_lattice.edist_triangle_inequality (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), valued_lattice.dist_inf_le a a' b]

private theorem rel_lipschitz_iterative_join_energy_3 (a a' b b' : L) :
    |valued_lattice.rel a b - valued_lattice.rel a' b'| ≤ valued_lattice.D1_lt_d a a' + valued_lattice.D1_lt_d b b' := by
  rw [abs_le, valued_lattice.dist_eq_rel_add, valued_lattice.dist_eq_rel_add]
  constructor <;> linarith [valued_lattice.rel_triangle_ineq a a' b, valued_lattice.rel_triangle_ineq a' b' b,
    valued_lattice.rel_triangle_ineq a' a b', valued_lattice.rel_triangle_ineq a b b', valued_lattice.rel_nonneg_modular_lattice_metric_3 a a',
    valued_lattice.rel_nonneg_modular_lattice_metric_3 a' a, valued_lattice.rel_nonneg_modular_lattice_metric_3 b b', valued_lattice.rel_nonneg_modular_lattice_metric_3 b' b]

private theorem sup_approximation_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    valued_lattice.D1_lt_d (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, h_comap_bound, hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [valued_lattice.dist_comm_modular_lattice_metric_3, valued_lattice.dist_of_le (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := valued_lattice.val_add_modular (f S) (f S')
  have m₂ := valued_lattice.val_add_modular S S'
  rw [← inf S S' h_comap_bound] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO h_comap_bound) (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ h_comap_bound hM')
  linarith

private theorem error_nonnegativity {x : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.D1_lt_d (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (valued_lattice.dist_nonneg_modular_lattice_metric _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem eval_join_error_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.D1_lt_d (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      valued_lattice.D1_lt_d (f (x.eval s)) (x.eval b) ≤ (5 * expression_node_count x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [boolean_formula.eval, expression_node_count]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, standard_derivative_on_ratfunc⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, vanishing_on_invertible_R_matrices⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [boolean_formula.eval, expression_node_count]; push_cast
    linarith [sup_approximation_bound inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, dist_sup_add_le (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), valued_lattice.edist_triangle_inequality (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, standard_derivative_on_ratfunc⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, vanishing_on_invertible_R_matrices⟩ := ihy hx.2
    have := dist_inf_add_le (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := error_nonnegativity hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [boolean_formula.eval, expression_node_count]; rw [inf _ _ hY]; push_cast; linarith

theorem eval_rel_difference_bound (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.D1_lt_d (f (s a)) (b a) ≤ e)
    (hy : y.holds_free_lattice_evaluation fun a => (O ≤ s a ∧ s a ≤ M) ∧ valued_lattice.D1_lt_d (f (s a)) (b a) ≤ e) :
    |valued_lattice.rel (x.eval s) (y.eval s) - valued_lattice.rel (x.eval b) (y.eval b)| ≤
      5 * (expression_node_count x + expression_node_count y) * e := by
  obtain ⟨⟨hX, hX'⟩, standard_derivative_on_ratfunc⟩ := eval_join_error_bound inf len hx
  obtain ⟨⟨hY, hY'⟩, vanishing_on_invertible_R_matrices⟩ := eval_join_error_bound inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (rel_lipschitz_iterative_join_energy_3 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := error_nonnegativity hx
  rw [abs_le]; unfold valued_lattice.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
