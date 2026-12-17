module

public import Proofs.diagram_eval_lipschitz
public import Proofs.energy_interpolation_inequality
public import Proofs.empty_module_21
public import Proofs.zeta_minkowski_matrix
import Proofs.transform_additive_identities
import Proofs.submodule_vanishing_filter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

def index_map_apply (q l : ℕ) : product_finite_type → ℕ := fun ω => ω (probabilistic_independence_bounds.valuation_subring_not_mem_iff q l)
def shifted_value {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![approximation_step_frobenius_approximation_convergence W l (index_map_apply q l₁), approximation_step_frobenius_approximation_convergence W l fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q, approximation_step_frobenius_approximation_convergence W l (index_map_apply q l₂)]
def combined_index_element {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂))

def triple_index_function (q l₁ l₂ : ℕ) : Fin 3 → product_finite_type → ℕ := ![index_map_apply q l₁, fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q, index_map_apply q l₂]
def pair_finset (q l₁ l₂ : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {probabilistic_independence_bounds.valuation_subring_not_mem_iff q l₁, probabilistic_independence_bounds.valuation_subring_not_mem_iff q l₂}
section auxiliary_structure_hensel_lift_main_2
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem triple_index_construction_eq {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (v : Fin 3) : shifted_value W l q l₁ l₂ v = approximation_step_frobenius_approximation_convergence W l (triple_index_function q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem depends_on_pair_union : DependsOn (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)) (pair_finset q l₁ l₂ : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' h => by
  simp only [probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2, index_map_apply, h (probabilistic_independence_bounds.valuation_subring_not_mem_iff q l₁) (by simp [pair_finset]), h (probabilistic_independence_bounds.valuation_subring_not_mem_iff q l₂) (by simp [pair_finset])]
theorem depends_on_vector_component (v : Fin 3) : DependsOn (triple_index_function q l₁ l₂ v) (pair_finset q l₁ l₂ : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (depends_on_pair_union h)
  fin_cases v <;> simp [triple_index_function, h₁, h₂]

theorem res_commutes_with_component {A : adelic_structure} (P : Nat.Primes) (v : Fin 3) :
    A.fiber_map_x P (shifted_value A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v) = shifted_value (A.res P) l q l₁ l₂ v := by
  rw [triple_index_construction_eq, triple_index_construction_eq, map_commutes_with_tower_measure_minkowski_constructions P ⟨_, depends_on_vector_component v⟩]
theorem res_commutes_with_difference {A : adelic_structure} (P : Nat.Primes) :
    A.fiber_map_x P (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) = combined_index_element (A.res P) l q l₁ l₂ :=
  map_commutes_with_tower_measure_minkowski_constructions P ⟨_, depends_on_pair_union⟩

private theorem level_function_val_extraction (hq : 2 ≤ q) (a : ℕ) : index_map_apply q a = fun ω => (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q a ω).val := funext fun ω => by
  have lt : (ω (probabilistic_independence_bounds.valuation_subring_not_mem_iff q a) : ℕ) < q - 2 + 2 := (ω (probabilistic_independence_bounds.valuation_subring_not_mem_iff q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem independent_pair_of_distinct_levels [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : proper_analytic_action_data (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₁) (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₂)) :=
  scaled_sum_independence.additive_surjective_preserves_property (probabilistic_independence_bounds.well_behaved_via_embedding hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K)
private theorem injective_map_preserves_integral {Γ Δ : Type} (Z : product_finite_type → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    approximation_step_frobenius_approximation_convergence W l (fun ω => f (Z ω)) = approximation_step_frobenius_approximation_convergence W l Z :=
  congrArg (l • ·) (probabilistic_independence_bounds.invariant_under_mutual_refinement (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem vector_expansion_formula [NeZero q] (hq : 2 ≤ q) : shifted_value W l q l₁ l₂ =
    ![approximation_step_frobenius_approximation_convergence W l (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₁), approximation_step_frobenius_approximation_convergence W l (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₁ + probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₂), approximation_step_frobenius_approximation_convergence W l (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₂)] := by
  simp only [shifted_value, level_function_val_extraction hq, ← ZMod.val_add, injective_map_preserves_integral W _ (ZMod.val_injective q)]
  rfl
private theorem difference_as_pair_integral [NeZero q] (hq : 2 ≤ q) :
    combined_index_element W l q l₁ l₂ = approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₁) (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₂)) := by
  rw [combined_index_element, level_function_val_extraction hq, level_function_val_extraction hq]
  exact injective_map_preserves_integral W (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₁) (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end auxiliary_structure_hensel_lift_main_2

theorem norm_and_inner_product_identities {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    normed_smul_metric_space.hermitian_norm (combined_index_element W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, normed_smul_metric_space.hermitian_norm (shifted_value W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      normed_smul_metric_space.inner_product_def (shifted_value W l q l₁ l₂ v) (combined_index_element W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have bool_generator := independent_pair_of_distinct_levels hq h
  have nested : ∀ {Z : product_finite_type → ZMod q}, proper_analytic_action_data Z → probabilistic_independence_bounds.measurable_wrt Z (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₁) (probabilistic_independence_bounds.coeff_in_W_of_sum_mem q l₂)) →
      normed_smul_metric_space.hermitian_norm (approximation_step_frobenius_approximation_convergence W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        normed_smul_metric_space.inner_product_def (approximation_step_frobenius_approximation_convergence W l Z) (combined_index_element W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun morphism_evaluation_at_points fn => by
    rw [difference_as_pair_integral W hq, normed_smul_metric_space.dist_symm_normed_cone_structure, inner_product_formula_measure_minkowski_constructions W _ _ bool_generator.1 fn, morphism_evaluation_at_points.H, ZMod.card]
    exact ⟨scaled_sum_independence.transform_squared_equals_log_q W l morphism_evaluation_at_points, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [difference_as_pair_integral W hq, weight_squared_formula_measure_minkowski_constructions W _ bool_generator.1, bool_generator.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [vector_expansion_formula W hq]
    fin_cases v
    · exact nested (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 bool_generator).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (scaled_sum_independence.pointwise_sum_is_sum_free bool_generator) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 bool_generator).2.1 fun _ _ e => congrArg Prod.snd e
theorem approximation_distance_bound_measure_minkowski_constructions {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (frobenius_power_apply ρ (shifted_value W l q l₁ l₂ v)) (shifted_value W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (triple_index_function q l₁ l₂ v) := ⟨_, depends_on_vector_component v⟩
  rw [← ((norm_and_inner_product_identities W l hq h).2 v).1, triple_index_construction_eq, weight_squared_formula_measure_minkowski_constructions _ _ loc, dist_comm]
  exact dist_to_approximation_bound_measure_minkowski_constructions_2 _ l loc hρ
theorem reduction_norm_bound_char2 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    normed_smul_metric_space.hermitian_norm (mackey_prime_characteristic 2 (projective_three_points K) (shifted_value W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [vector_expansion_formula W (by omega), scaled_sum_independence.cross_product_norm_invariance 2 W.mass]
  exact scaled_sum_independence.capset_energy_bound W l (by omega) ho (independent_pair_of_distinct_levels (by omega) h)
theorem mass_norm_upper_bound_measure_minkowski_constructions_2 {A : adelic_structure} {d : entropy_structure A} {C} (hA : d.good_curve_structure C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    normed_smul_metric_space.hermitian_norm (mackey_point_evaluation A.mass (projective_three_points ℚ) (fun v => frobenius_power_apply ρ (shifted_value A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := mass_bound_by_reduced_mass hA (y := fun v => frobenius_power_apply ρ (shifted_value A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v))
    (fun v => triple_index_construction_eq A.toadmissible_structure_entropy_decomposition_determinant v ▸ local_implies hA ⟨_, depends_on_vector_component v⟩) (fun v => exists_rho_for_element ρ _) P
  simp only [map_commutes_with_measure_minkowski_constructions_2, res_commutes_with_component] at red
  have of_target := (dist_and_weight_bound (A.res P).mass P injective_of_embedding (fun v => frobenius_power_apply ρ (shifted_value (A.res P) l q l₁ l₂ v))
    (shifted_value (A.res P) l q l₁ l₂) (0 : algebraic_closure_zmod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => approximation_distance_bound_measure_minkowski_constructions (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at of_target
  have sqrt_of_sq_le := Real.le_sqrt_of_sq_le (reduction_norm_bound_char2 (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : algebraic_closure_zmod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add of_target sqrt_of_sq_le).trans_eq (add_comm _ _)))

end entropy_decomposition_determinant.measure_minkowski_constructions
