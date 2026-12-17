import Proofs.witt_vector_submodule

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def dual_annihilator_axioms : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_over_Zp p) (x x' x'' : boolean_formula (move_type ι V)),
  x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) = (term_to_submodule p dep N y x).dualAnnihilator ∧
  normalized_eval_ratio p dep N y x x' = normalized_rank_ratio p dep N y x x' ∧
  0 ≤ normalized_eval_ratio p dep N y x x' ∧ normalized_eval_ratio p dep N y x x' ≤ 1 ∧
  (term_to_submodule p dep N y x' ≤ term_to_submodule p dep N y x → normalized_eval_ratio p dep N y x x' = 0) ∧
  normalized_eval_ratio p dep N y x x'' ≤ normalized_eval_ratio p dep N y x x' + normalized_eval_ratio p dep N y x' x'' ∧
  normalized_eval_ratio p dep N y x (x' ⊓ x'') ≤ normalized_eval_ratio p dep N y x x' + normalized_eval_ratio p dep N y x x'' ∧
  normalized_eval_ratio p dep N y (x ⊔ x') x'' ≤ normalized_eval_ratio p dep N y x x'' + normalized_eval_ratio p dep N y x' x''

def rank_ratio_bound : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_over_Zp p) (v : V) (θ : ℝ) (x' : boolean_formula (move_type ι V)) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep),
  ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N), ∃ h : F * G ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N,
      (⟨F * G, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ term_to_submodule p dep N y x') →
  (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N)) : ℝ) /
      Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ≤
    normalized_eval_ratio p dep N y (.atom (.t v Finset.univ θ)) x'

def monotone_in_data : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → witt_vector_over_Zp p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y (indicator_function_graded_ideal_witt_constructions T) θ ≤ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y' (indicator_function_graded_ideal_witt_constructions T') θ

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
