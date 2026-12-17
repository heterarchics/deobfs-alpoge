import Proofs.matrix_eval_uniqueness

open Filter Topology
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

namespace lattice_eval_monotonicity

variable {α L : Type} [valued_complete_lattice L]

theorem lattice_hom_commutes_with_eval_lattice_eval_monotonicity (Θ : LatticeHom L L) (s : α → L) (x : boolean_formula α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [boolean_formula.eval]
  | sup x y hx hy => simp [boolean_formula.eval, hx, hy]
  | inf x y hx hy => simp [boolean_formula.eval, hx, hy]

theorem eval_monotone_lattice_eval_monotonicity {s t : α → L} (x : boolean_formula α) (h : x.holds_free_lattice_evaluation fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [boolean_formula.eval, boolean_formula.holds_free_lattice_evaluation] using h
  | sup x y hx hy =>
    simp only [boolean_formula.holds_free_lattice_evaluation] at h
    simpa [boolean_formula.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [boolean_formula.holds_free_lattice_evaluation] at h
    simpa [boolean_formula.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem support_condition_monotone {p q : α → Prop} (x : boolean_formula α) (h : x.holds_free_lattice_evaluation p) (hpq : ∀ a, p a → q a) : x.holds_free_lattice_evaluation q := by
  induction x with
  | atom a => simpa [boolean_formula.holds_free_lattice_evaluation] using hpq a (by simpa [boolean_formula.holds_free_lattice_evaluation] using h)
  | sup x y hx hy =>
    simp only [boolean_formula.holds_free_lattice_evaluation] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [boolean_formula.holds_free_lattice_evaluation] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end lattice_eval_monotonicity

open lattice_eval_monotonicity in
theorem from_hypothesis_evaluation_continuity_factorization (h : eval_step_continuity) : lattice_eval_monotonicity := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → step_function_structure_entropy_decomposition_determinant L), (∀ ε > 0, valued_lattice.val (x.eval fun a => (g a).step (b a)) ≤
      valued_lattice.val (x.eval fun a => (f a).step (b a - ε))) →
      valued_lattice.val (x.eval fun a => (g a).step (b a)) ≤ valued_lattice.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, complex_sign_to_zmod2, cubic_diophantine_bound_for_helper_fn⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      eval_monotone_lattice_eval_monotonicity x (support_condition_monotone x cubic_diophantine_bound_for_helper_fn fun a ha => (ha (b a)).1)
    rw [← complex_sign_to_zmod2, lattice_hom_commutes_with_eval_lattice_eval_monotonicity]
    exact valued_lattice.strict.monotone hle
  · obtain ⟨Θ, complex_sign_to_zmod2, cubic_diophantine_bound_for_helper_fn⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [lattice_hom_commutes_with_eval_lattice_eval_monotonicity]
      exact eval_monotone_lattice_eval_monotonicity x (support_condition_monotone x cubic_diophantine_bound_for_helper_fn fun a ha => (ha (b a)).2)
    exact (valued_lattice.strict.monotone hle).trans_eq (complex_sign_to_zmod2 _)

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference
