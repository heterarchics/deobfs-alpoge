module

public import Proofs.diagram_dual_map_bounds
public import Proofs.trilinear_energy_bounds
public import Proofs.empty_module_13
public import Proofs.height_divisor_minkowski
import Proofs.scaled_sum_independence
import Proofs.submodule_coloring_predicate

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

def index_map_apply (q l : ℕ) : product_finite_type → ℕ := fun ω => ω (probabilistic_independence_bounds.index_split q l)
def triple_index_construction {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![approximation_step_frobenius_approximation_convergence W l (index_map_apply q l₁), approximation_step_frobenius_approximation_convergence W l fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q, approximation_step_frobenius_approximation_convergence W l (index_map_apply q l₂)]
def combined_index_element {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.shifted_pair (index_map_apply q l₁) (index_map_apply q l₂))

def triple_index_function (q l₁ l₂ : ℕ) : Fin 3 → product_finite_type → ℕ := ![index_map_apply q l₁, fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q, index_map_apply q l₂]
def pair_finset (q l₁ l₂ : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {probabilistic_independence_bounds.index_split q l₁, probabilistic_independence_bounds.index_split q l₂}
section permutation_encoding_structure
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem eval_commutes_with_reduction_measure_minkowski_constructions {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (v : Fin 3) :
    triple_index_construction W l q l₁ l₂ v = approximation_step_frobenius_approximation_convergence W l (triple_index_function q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem span_depends_on : DependsOn (probabilistic_independence_bounds.shifted_pair (index_map_apply q l₁) (index_map_apply q l₂)) (pair_finset q l₁ l₂ : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => by
    simp [pair_finset] at h
    simp [probabilistic_independence_bounds.shifted_pair, index_map_apply, h]
theorem eval_depends_on (v : Fin 3) : DependsOn (triple_index_function q l₁ l₂ v) (pair_finset q l₁ l₂ : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (span_depends_on h)
    fin_cases v <;> simp [triple_index_function, h₁, h₂]
theorem eval_commutes_with_reduce {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) (v : Fin 3) :
    A.field_map P (triple_index_construction A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v) = triple_index_construction (A.res P) l q l₁ l₂ v := by
  simp only [eval_commutes_with_reduction_measure_minkowski_constructions]
  exact map_commutes_with_reduction_measure_minkowski_constructions P ⟨_, eval_depends_on v⟩
theorem commutes_with_reduce {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) :
    A.field_map P (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) = combined_index_element (A.res P) l q l₁ l₂ :=
  map_commutes_with_reduction_measure_minkowski_constructions P ⟨_, span_depends_on⟩
private theorem eq_val_of_zmod (hq : 2 ≤ q) (a : ℕ) : index_map_apply q a = fun ω => (probabilistic_independence_bounds.crt_push_filter q a ω).val := by
  funext ω
  simp only [index_map_apply, probabilistic_independence_bounds.crt_push_filter, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem span_neq_distinct_points [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    uniform_random_variable (probabilistic_independence_bounds.shifted_pair (probabilistic_independence_bounds.crt_push_filter q l₁) (probabilistic_independence_bounds.crt_push_filter q l₂)) :=
  scaled_sum_independence.indep_map_bijective (probabilistic_independence_bounds.a_measurable hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem triple_independence [NeZero q] {U V : product_finite_type → ZMod q} (h : uniform_random_variable (probabilistic_independence_bounds.shifted_pair U V))
    (v : Fin 3) :
    uniform_random_variable (![U, U + V, V] v) ∧ probabilistic_independence_bounds.measurable_wrt (![U, U + V, V] v) (probabilistic_independence_bounds.shifted_pair U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.1 h
    fin_cases v
    exacts [hU, scaled_sum_independence.pairwise_indep_sum h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K)
private theorem invariant_under_injection {Γ Δ : Type} (Z : product_finite_type → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    approximation_step_frobenius_approximation_convergence W l (fun ω => f (Z ω)) = approximation_step_frobenius_approximation_convergence W l Z :=
  congrArg (fun s => l • W.F (path_x.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem distributes_over_triple {U V : product_finite_type → ZMod q} (v : Fin 3) :
    ![approximation_step_frobenius_approximation_convergence W l U, approximation_step_frobenius_approximation_convergence W l (U + V), approximation_step_frobenius_approximation_convergence W l V] v = approximation_step_frobenius_approximation_convergence W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem as_triple_of_evals [NeZero q] (hq : 2 ≤ q) : triple_index_construction W l q l₁ l₂ =
    ![approximation_step_frobenius_approximation_convergence W l (probabilistic_independence_bounds.crt_push_filter q l₁), approximation_step_frobenius_approximation_convergence W l (probabilistic_independence_bounds.crt_push_filter q l₁ + probabilistic_independence_bounds.crt_push_filter q l₂),
      approximation_step_frobenius_approximation_convergence W l (probabilistic_independence_bounds.crt_push_filter q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (approximation_step_frobenius_approximation_convergence W l) ?_).trans (invariant_under_injection W _ (ZMod.val_injective q))
    funext ω
    simp [eq_val_of_zmod hq, ZMod.val_add]
private theorem as_span_eval [NeZero q] (hq : 2 ≤ q) :
    combined_index_element W l q l₁ l₂ =
      approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.shifted_pair (probabilistic_independence_bounds.crt_push_filter q l₁) (probabilistic_independence_bounds.crt_push_filter q l₂)) := by
  refine Eq.trans ?_ (invariant_under_injection W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [combined_index_element, eq_val_of_zmod hq, eq_val_of_zmod hq]
  rfl
end permutation_encoding_structure

theorem construction_squared_norm_and_inner_product {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    normed_smul_metric_space.norm_from_origin (combined_index_element W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, normed_smul_metric_space.norm_from_origin (triple_index_construction W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      normed_smul_metric_space.inner_product_form (triple_index_construction W l q l₁ l₂ v) (combined_index_element W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := span_neq_distinct_points hq h
  rw [as_span_eval W hq, as_triple_of_evals W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [weight_squared_formula_measure_minkowski_constructions W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := triple_independence h2 v
  rw [distributes_over_triple, weight_squared_formula_measure_minkowski_constructions W _ u.1, normed_smul_metric_space.inner_symm_normed_cone_structure, inner_product_formula_measure_minkowski_constructions W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem rounding_distance_bound_measure_minkowski_constructions {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (frobenius_power_apply ρ (triple_index_construction W l q l₁ l₂ v)) (triple_index_construction W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (triple_independence (span_neq_distinct_points hq h) v).1
  rw [as_triple_of_evals W hq, distributes_over_triple, dist_comm]
  simpa [u.H] using dist_to_approximation_bound_measure_minkowski_constructions_3 W l u.1 hρ
theorem char2_squared_norm_bound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic 2 (projective_three_points K) (triple_index_construction W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [as_triple_of_evals W (by omega), scaled_sum_independence.norm_preservation_under_evaluation 2 W.mass]
  exact scaled_sum_independence.squared_sum_bound_odd_modulus W l (by omega) ho (span_neq_distinct_points (by omega) h)
theorem mass_norm_upper_bound_measure_minkowski_constructions_3 {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C} (hA : d.good_curve_structure C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    normed_smul_metric_space.norm_from_origin (mackey_point_evaluation A.mass (projective_three_points ℚ) (fun v => frobenius_power_apply ρ (triple_index_construction A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (mass_bound_via_reduction_mod_p hA (fun v => by simp only [eval_commutes_with_reduction_measure_minkowski_constructions]; exact local_membership hA ⟨_, eval_depends_on v⟩)
    (fun v => exists_rho_for_element ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (mackey_prime_characteristic 2 (projective_three_points _) (triple_index_construction (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (char2_squared_norm_bound _ l hq ho h _)))
    ((lipschitz_and_norm_bound_measure_minkowski_constructions_3 (A.res ⟨2, Nat.prime_two⟩).mass 2 injective_of_embedding _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((map_commutes_with_measure_minkowski_constructions_3 _ _).trans
        (congrArg (frobenius_power_apply ρ) (eval_commutes_with_reduce _ v)))).trans_le (rounding_distance_bound_measure_minkowski_constructions _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end entropy_decomposition_determinant.measure_minkowski_constructions
