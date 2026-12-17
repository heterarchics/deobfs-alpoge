import Proofs.approximation_main_framework

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

namespace zero_map_module_commutes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev zero_map_to_module (V : Type) [Zero V] : G.step_data_transference_main dep Unit → G.step_data_transference_main dep V := G.step_data_transference_main.map fun _ => (0 : V)

theorem map_cons_2 {α β : Type} (f : α → β) (x : boolean_formula α) (l : List (boolean_formula α)) :
    (boolean_formula.infList x l).map f = boolean_formula.infList (x.map f) (l.map (boolean_formula.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (boolean_formula.inf (y.map f)) ih

theorem map_append_or_concat {α β : Type} (f : α → β) (x : boolean_formula α) (l : List (boolean_formula α)) :
    (boolean_formula.supList x l).map f = boolean_formula.supList (x.map f) (l.map (boolean_formula.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (boolean_formula.sup (y.map f)) ih

variable (dep) (s : ultrafilter_data) (V : Type) [Zero V]

theorem map_M_unit_to_V : (G.ultrafilter_data.M dep s (V := Unit)).map (zero_map_to_module V) = G.ultrafilter_data.M dep s (V := V) := by
  unfold G.ultrafilter_data.M
  split
  · rfl
  · rw [map_cons_2, List.map_map]
    rfl

theorem map_unit_to_V : (G.ultrafilter_data.computable_with_exp_bound dep s (V := Unit)).map (zero_map_to_module V) = G.ultrafilter_data.computable_with_exp_bound dep s (V := V) := by
  show boolean_formula.inf (boolean_formula.map _ _) (boolean_formula.map _ _) = _
  rw [map_M_unit_to_V, map_append_or_concat, List.map_map]
  rfl

theorem map_S_constant_unit_to_V (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.ultrafilter_data.S dep s (V := Unit) (.c ω γ)).map (zero_map_to_module V) = G.ultrafilter_data.S dep s (V := V) (.c ω γ) := by
  show boolean_formula.sup (boolean_formula.inf (boolean_formula.map _ _) _) (boolean_formula.map _ _) = _
  rw [map_M_unit_to_V, map_unit_to_V]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem zero_eq_id {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.almost_commutes_with_matrix dep → M) :
    G.step_update dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.step_update]

omit [Fintype ι] [NeZero p] in
theorem matrix_of_is_identity_zero_map_module_commutes : Matrix.of (single_embedding_main_theorem_framework dep p) = 1 := by
  ext α γ
  simp [single_embedding_main_theorem_framework, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem composition_factorization_through_zero_map (hc : full_conditions_bundle ζ ξ κ l) (hE : uniform_random_variable fun ω α => E α ω) (σ : ℝ) :
    step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ ∘ zero_map_to_module (ι → witt_vector_over_Zp p) = G.step_construction ζ E σ ∘ zero_map_to_module (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, step_map_x, G.step_construction, G.step_data_transference_main.map]
  rw [zero_eq_id, zero_eq_id, matrix_of_is_identity_zero_map_module_commutes, hc.construct_jacket_instance.base E _ hE]

end zero_map_module_commutes
open zero_map_module_commutes in
theorem evaluation_compatibility_trivial : zero_map_module_commutes := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := composition_factorization_through_zero_map hc hE σ
  have hM : (G.ultrafilter_data.M dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.ultrafilter_data.M dep s (V := ι → ZMod (p ^ n))).eval (G.step_construction ζ E σ) := by
    rw [← map_M_unit_to_V dep s (ι → witt_vector_over_Zp p), ← map_M_unit_to_V dep s (ι → ZMod (p ^ n)), boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant, key]
  have hO : (G.ultrafilter_data.computable_with_exp_bound dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.ultrafilter_data.computable_with_exp_bound dep s (V := ι → ZMod (p ^ n))).eval (G.step_construction ζ E σ) := by
    rw [← map_unit_to_V dep s (ι → witt_vector_over_Zp p), ← map_unit_to_V dep s (ι → ZMod (p ^ n)), boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [relative_ratio, G.rel_distance_mod_p_transference_main_2, hM, hO]
  · rw [← map_S_constant_unit_to_V dep s (ι → witt_vector_over_Zp p), ← map_S_constant_unit_to_V dep s (ι → ZMod (p ^ n)), boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant, key]

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
