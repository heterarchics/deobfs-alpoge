module

public import Proofs.asymptotic_approximation_convergence
import Proofs.evaluation_lipschitz_scaling
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.indexed_family_kernel_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x witt_index_inl z : S.X} {y : ℕ → S.A.M.F} {T : S.degree_bound_structure}

theorem lipschitz_distance_bound (x x' z : S.X) : S.pairing_with_nu x z - S.pairing_with_nu x' z ≤ dist x x' * measure_minkowski_constructions.hermitian_norm z :=
  (S.subtype_structure_instance.joint_bound inf_u0_properties.1 x x' _).trans_eq (congrArg _ (S.subtype_structure_instance.dist_eq_norm_origin _ z inf_u0_properties.1))

theorem homogeneity_scalar_mult (t : ℝ≥0) (x z : S.X) : S.pairing_with_nu (t • x) z = t * S.pairing_with_nu x z := S.subtype_structure_instance.b_scalar_linearity _ t x _ inf_u0_properties.1

theorem add_const_tendsto_atTop {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.lam_ge_one_parameter_bounds_inequalities.mono fun i hi => ?_)
  field_simp
  ring

theorem height_degree_bound_step_function_components (h : S.good_sequence_properties y) {ϱ : ℝ} (h_kernel_cond : 0 < ϱ) (word : ∀ i, S.A.sub_module_closure_inductive (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.bounded_degree_condition_witness_weighted_valuation T ∧ -(ϱ * S.bound_sum_involving_T6 T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.lam_ge_one_parameter_bounds_inequalities, asymptotic_bounds_and_scaling.j_at_least_one R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.bounded_degree_condition_witness_weighted_valuation T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (good_sequence_properties.ht_well_defined_and_nonneg h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ h_kernel_cond]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.deg_ratio_converges_witness_weighted_valuation_2.const_mul ϱ).neg (good_sequence_properties.ht_well_defined_and_nonneg h).1
    (quot.mono fun _ => And.right)⟩

theorem distance_approximation_bound_step_function_components {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.homogeneous_eval_membership_relation (fun i => lower_component (a i) (k i) (y i)) witt_index_inl.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.bounded_degree_condition_witness_weighted_valuation fun i => (y i).step (j i)) :
    dist witt_index_inl (ϱ • S.epsilon_closure fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.mk_word fun i => (y i).step (a i)) - val (S.mk_word fun i => (y i).step (a i + k i))) := by
  have bound := ((add_const_tendsto_atTop hk).mul ((S.lattice_hom_data.tendsto_val fun i => (y i).step (a i)).sub
    (S.lattice_hom_data.tendsto_val fun i => (y i).step (a i + k i))).sqrt).add
    (asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (distance_tendsto_scaled hm tm.embedding_preserves_first_projection ϱ) bound fun i => ?_
  rw [shifted_scaled_element, invariant_under_scaling_orthogonal_pair_lattice_steps (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A), ← smul_orthogonal_pair_lattice_steps, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((lower_component_distance_bound _ _ _ (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
