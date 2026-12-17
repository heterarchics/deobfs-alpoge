import Proofs.dual_annihilator_rank
import Proofs.annihilator_rank_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace rank_ratio_bound
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → witt_vector_over_Zp p}

omit [Fintype ι] in
theorem eval_le_dual_annihilator (x : boolean_formula (move_type ι V)) :
    x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ≤ (term_to_submodule p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊔ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ≤
      (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊓ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ≤
      (term_to_submodule p dep N y x ⊔ term_to_submodule p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_subtype_le_eval_bound (x : boolean_formula (move_type ι V)) :
    (term_to_submodule p dep N y x).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype ≤
      coannihilator_map_to_series p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) := by
  have h := coannihilator_order_reversing.1 (eval_le_dual_annihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (term_to_submodule p dep N y x).dualAnnihilator =
      dual_annihilator_of_submodule p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N ((term_to_submodule p dep N y x).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype) := by
    rw [dual_annihilator_of_submodule, Submodule.comap_map_eq_of_injective (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).injective_subtype]
  rw [e, coannihilator_galois_upper]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem atom_eval_formula (v : V) (θ : ℝ) :
    (boolean_formula.atom (move_type.t v Finset.univ θ) : boolean_formula (move_type ι V)).eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      dual_annihilator_of_submodule p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y v) (indicator_function_graded_ideal_witt_constructions Finset.univ) (θ * N)) :=
  rfl

end rank_ratio_bound

open rank_ratio_bound in
theorem rank_ratio_bound_holds : rank_ratio_bound := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N),
      F * Q ∈ coannihilator_map_to_series p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype) hA
    exact map_subtype_le_eval_bound x' hm
  have key := finrank_bound_by_annihilator (N := N) (b := x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) (θ := θ * N) hF hb
  rw [← atom_eval_formula (N := N) (y := y) v θ] at key
  rw [normalized_eval_ratio]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
