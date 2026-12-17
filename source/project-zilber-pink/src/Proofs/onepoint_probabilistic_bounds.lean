module

public import Proofs.probabilistic_independence_4
import Proofs.monotone_frobenius_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (dep_surjective_index)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (zeta_equals_divisor_eval_general norm_sum_le_sum_norm_probabilistic_independence_bounds)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section conjecture_hypothesis_coercions
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def onepoint_image_finset_probabilistic_independence_bounds (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def select_by_onepoint (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem eq_via_embedding_probabilistic_independence_bounds (z : Fin k → M.F) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p c z s = limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K c) (select_by_onepoint c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem mem_iff_exists_index {v : OnePoint K} :
    v ∈ onepoint_image_finset_probabilistic_independence_bounds K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [onepoint_image_finset_probabilistic_independence_bounds]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem recovers_component (z : Fin k → M.F) (i : Fin k) :
    select_by_onepoint c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [select_by_onepoint, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_over_equals_indexed_sum {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ onepoint_image_finset_probabilistic_independence_bounds K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem eq_general {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p c z s = limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K c) w ((s : K) : OnePoint K) :=
  (eq_via_embedding_probabilistic_independence_bounds p z s).trans <| sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => by
    obtain ⟨i, rfl⟩ := mem_iff_exists_index.1 boolean_component_weight
    rw [recovers_component hc, h]

theorem lipschitz_bound_probabilistic_independence_bounds (z z' : Fin k → M.F) (s : ℤ) :
    dist (one_point_weighted_sum_probabilistic_independence_bounds p c z s) (one_point_weighted_sum_probabilistic_independence_bounds p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [eq_via_embedding_probabilistic_independence_bounds p z s, eq_via_embedding_probabilistic_independence_bounds p z' s]
  exact (sum_dist_le_sum_dist p _ _ _ _).trans_eq (by simp only [sum_over_equals_indexed_sum hc, recovers_component hc])

theorem bound_probabilistic_independence_bounds (z : Fin k → M.F) (s : ℤ) : p_adic_norm_formula (one_point_weighted_sum_probabilistic_independence_bounds p c z s) ≤ ∑ v, p_adic_norm_formula (z v) := by
  rw [eq_via_embedding_probabilistic_independence_bounds p z s]
  exact (norm_sum_le_sum_norm_probabilistic_independence_bounds p _ _ _).trans_eq (by simp only [sum_over_equals_indexed_sum hc, recovers_component hc])

theorem sum_commutes_with_module_hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ S : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S) (z : Fin k → M.F)
    (s : ℤ) : one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z v)) s = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (one_point_weighted_sum_probabilistic_independence_bounds p c z s) := by
  rw [eq_via_embedding_probabilistic_independence_bounds p z s, ← commorphism_preserves_weighted_sum]
  exact eq_general p hc (fun i => congrArg (finite_strict_complete_distance.lift_filter_from_submodule φ hφ) (recovers_component hc z i)) s

theorem weighted_sum_equals_height (hM : M.lift_sum_formula = 1) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)
    (hg : ∀ v, D.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations ((c v : K) : OnePoint K)) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p c D.z s = (D.h hM).box_sum_over_finite_set ((s : K), 1) :=
  zeta_equals_divisor_eval_general p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_iff_exists_index)
    (fun v => by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hg v, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, matrix_step_filtration_foundations.scaled_y0]) fun v => (recovers_component hc _ v).symm

theorem weighted_sum_add_scalar_shift {a a' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') {y : Fin k → M.F} (hy : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => y v ⊞₂ α • a) s = one_point_weighted_sum_probabilistic_independence_bounds p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ onepoint_image_finset_probabilistic_independence_bounds K c, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' (select_by_onepoint c y v) := fun v boolean_component_weight => by
    obtain ⟨i, rfl⟩ := mem_iff_exists_index.1 boolean_component_weight
    rw [recovers_component hc]; exact hy i
  refine (eq_general p hc (w := fun v => select_by_onepoint c y v ⊞₂ α • a) (fun i => by rw [recovers_component hc])
    s).trans ((sum_add_smul_eq p _ _ _ h hk fun _ => α).trans ?_)
  rw [sum_over_equals_indexed_sum hc, ← eq_via_embedding_probabilistic_independence_bounds]; simp

end conjecture_hypothesis_coercions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type}
theorem weighted_sum_commutes_with_group_action {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : equiv_relabeling_as_monodromy_matrix)
    (z : Fin k → W.M.F) (s : ℤ) : g • one_point_weighted_sum_probabilistic_independence_bounds p c z s = one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => g • z v) s :=
  (sum_commutes_with_module_hom p hc (W.act.hom g) (W.log_bound_invariant g Unit) z s).symm

theorem weighted_sum_preserves_independence {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : saturation_set → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, stabilizer_of_coloring Z (z v)) (s : ℤ) : stabilizer_of_coloring Z (one_point_weighted_sum_probabilistic_independence_bounds p c z s) :=
  fun g hg => (weighted_sum_commutes_with_group_action hc g z s).trans (congrArg (one_point_weighted_sum_probabilistic_independence_bounds p c · s) (funext fun v => hz v g hg))

theorem coefficients_injective_mod_p (hp : 7 ≤ p) :
    Function.Injective fun i => ((degree_triple i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [degree_triple] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem weighted_sum_scalar_independent_direction [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : saturation_set → Γ} {Z : saturation_set → Δ}
    (hE : proper_analytic_action_data E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, stabilizer_of_coloring Z (y v)) (α : ℝ≥0) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => α • gamma_condition W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • gamma_condition W E ⊞₂ one_point_weighted_sum_probabilistic_independence_bounds p c y s := by
  obtain ⟨B, hB, h_omega_bound⟩ := proper_analytic_action_data.dep_surjective_index hE hi
  have hk : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) (y v) := fun v => partition_block.implies_block_move_decomposition ((hy v).identity_lift_in_equivalence_class h_omega_bound)
  have hswap : (fun v => α • gamma_condition W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, op_commutativity]
  rw [hswap, op_commutativity _ (one_point_weighted_sum_probabilistic_independence_bounds p c y s), ← hB.top]; exact weighted_sum_add_scalar_shift p hc B.weight_inverse_exists hk α s

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
