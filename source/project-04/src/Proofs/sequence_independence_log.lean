module

public import Proofs.commutator_defect_growth_bounds
public import Proofs.zeta_eval_modular_forms
public import Proofs.local_solution_degree_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem odd_number_bound_for_positive_reals (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pairwise_disjoint_renamings (q : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (pair_finset q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data}
theorem log_bound_from_polynomial_growth {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 4] with i h conjecture_main
  have analytic_function_properties : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [power_inequality_with_constant conjecture_main analytic_function_properties (by norm_num : 10 < 11), one_le_pow₀ (n := 10) analytic_function_properties]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [power_inequality_with_constant conjecture_main analytic_function_properties (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) analytic_function_properties]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg analytic_function_properties)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem zmod_equidistribution_main.pairwise_disjoint_renamings {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) :
    ∃ I : ℕ → Finset pair_index_type_entropy_decomposition_determinant, ∀ᶠ p in R.density_zero_filter_primes, DependsOn (fun ω α => E p α ω) (I p.1 : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.shift_join i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.eventually_snd_in_set] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → indexed_integer_family_abbrev} {z : Fin 2 → ℕ → ℝ}
theorem indexed_family_independence.sum_relation_from_log_condition (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.distribution_approximation (Z 0 + Z 1) (z 0) := by
  have below : R.equiv_structure (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (morphism_evaluation_at_points.implies_pointwise 1).fin_le_prefix
    filter_upwards [hz, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hz analytic_function_properties
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg analytic_function_properties])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (valuation_adic_condition.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top valuation_adic_condition _)
  exact (update_preserves_independence_ultrafilter_limit_independence_2 morphism_evaluation_at_points 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.implies_pointwise 0

def triple_from_pair (Z : Fin 2 → indexed_integer_family_abbrev) : Fin 3 → indexed_integer_family_abbrev := ![Z 0, Z 0 + Z 1, Z 1]
theorem indexed_family_independence.triple_element_relation_existence (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.distribution_approximation (triple_from_pair Z v) y := by
  fin_cases v
  exacts [⟨_, morphism_evaluation_at_points.implies_pointwise 0⟩, ⟨_, morphism_evaluation_at_points.sum_relation_from_log_condition hz⟩, ⟨_, morphism_evaluation_at_points.implies_pointwise 1⟩]
theorem zmod_equidistribution_main.triple_from_pair {E} (h : R.zmod_equidistribution_main Z E) (v : Fin 3) :
    R.zmod_equidistribution_main (fun _ : Unit => triple_from_pair Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.upper_unipotent_3x3 (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (const_ultrafilter_limit_independence 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, ultrafilter_growth_data.triple_from_pair]
  · exact h.comp (e 1)
end ultrafilter_growth_data

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {Z : Fin 2 → indexed_integer_family_abbrev} {z : Fin 2 → ℕ → ℝ}
def indexed_family_construction (Z : Fin 2 → indexed_integer_family_abbrev) (v : Fin 3) : S.X := S.K (fun _ : Unit => ultrafilter_growth_data.triple_from_pair Z v) fun p => top R.n 1 p.2
theorem saddle_point_bound_composition (morphism_evaluation_at_points : R.indexed_family_independence Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.zmod_equidistribution_main Z E) (v : Fin 3) :
    S.witt_congruence_pair (fun p => S.A.res_functorial_map p.2 (S.rep (S.indexed_family_construction Z v) p.1)) fun p => zeta_eval_triple (S.ζ p) (E p) v :=
  (homogeneous_poly_eval_approximation (S.rep_satisfies_homogeneous_polynomial_eval _)).of_target (S.K_satisfies (fun _ => morphism_evaluation_at_points.triple_element_relation_existence hz v) (hE.triple_from_pair v) _)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
