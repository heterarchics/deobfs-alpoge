module
public import Proofs.zeta_frobenius_convergence
import Proofs.sub_unit_predicate_lattice
import Proofs.step_function_lattice_metric

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section triple_complementary_flag
variable (p : ℕ) [Fact p.Prime]

theorem q_power_nonzero_monotone_retraction_generator_3 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem nnreal_pow_tendsto_atTop : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def approximation_step_frobenius_approximation_convergence (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • trunc_id_of_bounded (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem scaling_commutation (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f z = trunc_id_of_bounded (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (q_power_nonzero_monotone_retraction_generator_3 p f) _

theorem approximation_step_satisfies_condition (f : ℕ) (z : M.F) : is_step_function_matrix_step_filtration_foundations ((p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f z) (p ^ f * f) :=
  scaling_commutation p f z ▸ trunc_satisfies_bound _ _

theorem dist_lift_bound (f : ℕ) (z : M.F) : dist (approximation_step_frobenius_approximation_convergence p f z) z ≤ √M.top_val / p ^ f + dist z (z.is_rat_trunc f) := by
  have hc := q_power_nonzero_monotone_retraction_generator_3 p f
  refine (dist_triangle_right _ _ (z.is_rat_trunc f)).trans (add_le_add ?_ le_rfl)
  rw [approximation_step_frobenius_approximation_convergence, trunc_id_of_bounded, Nat.cast_mul, Nat.cast_pow, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_3 hc]
  nth_rw 2 [← inv_smul_smul₀ hc (z.is_rat_trunc f)]
  grw [normed_smul_metric_space.dist_smul_nnreal, dist_comm, step_function_structure_entropy_decomposition_determinant.approx_point_within_delta]
  simp [finite_strict_complete_distance.val_eq_M_val, div_eq_inv_mul]

theorem lift_tendsto_identity (z : M.F) : Tendsto (fun f => approximation_step_frobenius_approximation_convergence p f z) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (dist_lift_bound p · z) ?_
  simpa using ((tendsto_const_nhds (x := √M.top_val)).div_atTop (nnreal_pow_tendsto_atTop p)).add
    (step_function_structure_entropy_decomposition_determinant.shift_approximates_x z)

theorem step_preserved_under_approximation {𝒟 : Set (matrix_over_unit M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (approximation_step_frobenius_approximation_convergence p f z).step a ∈ 𝒟 := by
  rw [approximation_step_frobenius_approximation_convergence, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero (q_power_nonzero_monotone_retraction_generator_3 p f)), trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs <;> simp_all [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (q_power_nonzero_monotone_retraction_generator_3 p f)]
end triple_complementary_flag

section Node
omit [Field K]
def slope_at_prime (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem enumeration_mem_approximation_step_and_fiber_data (N : Finset (OnePoint K)) (v : Fin N.card) : slope_at_prime N v ∈ N := (N.equivFin.symm v).2

theorem every_point_is_cube_root {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, slope_at_prime N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [slope_at_prime]⟩

theorem sum_over_onepoint_restriction {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (slope_at_prime N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem one_point_cross_ratio_nonzero {a b : OnePoint K} (h : a ≠ b) :
    matrix_from_fin3 a 0 0 * matrix_from_fin3 b 0 1 ≠ matrix_from_fin3 a 0 1 * matrix_from_fin3 b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all [matrix_from_fin3, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure fiber_data_structure (f : ℕ) (y : OnePoint K → weight_support_and_adic_conditions M) (D : matrix_step_function_data_structure M N.card) : Prop where
  g : D.g = fun v => matrix_from_fin3 (tensor_decomposition_full p f (slope_at_prime N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (slope_at_prime N v)
  fib : ∀ s, D.mk_step_function_data.support_pair (def_height_bounds_and_constructions_3 (tensor_decomposition_full p f s)) = (p : ℝ≥0) ^ f • limit_of_frobenius_twists p N y s

theorem existence_of_D_for_scaled_family (f : ℕ) {y : OnePoint K → weight_support_and_adic_conditions M} (hy : ∀ v ∈ N, ∃ R, is_step_function_matrix_step_filtration_foundations ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, fiber_data_structure p N f y D := by
  classical
  choose! R hR using hy
  let D : matrix_step_function_data_structure M N.card :=
    { g := fun v => matrix_from_fin3 (tensor_decomposition_full p f (slope_at_prime N v))
      det := fun v => by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]
      reduced_matrix_construction := fun v w hvw => one_point_cross_ratio_nonzero fun h => hvw <| N.equivFin.symm.injective <|
        Subtype.val_injective (Function.LeftInverse.injective ((chain_threshold_structure.up_one_order_equiv K p).up_then_down_is_id f) h)
      z := fun v => (p : ℝ≥0) ^ f • y (slope_at_prime N v)
      R := fun v => R (slope_at_prime N v)
      int := fun v => hR _ (enumeration_mem_approximation_step_and_fiber_data N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← sum_scaling]
  refine (zeta_equals_divisor_eval_general (p := p) (N := N.image (tensor_decomposition_full p f))
    (z := fun v => (p : ℝ≥0) ^ f • y ((chain_threshold_structure.up_one_order_equiv K p).up f v)) (s := tensor_decomposition_full p f s) D
    (fun v => tensor_decomposition_full p f (slope_at_prime N v)) (fun w => ?_) (fun v => ?_) (fun v => ?_)).symm
  · aesop (add safe forward every_point_is_cube_root, safe enumeration_mem_approximation_step_and_fiber_data)
  · exact (one_point_orthogonality_iff_eq _ _).2 rfl
  · rw [chain_threshold_structure.up_then_down_is_id]

theorem fiber_data_exists_scaled (f : ℕ) (z : OnePoint K → weight_support_and_adic_conditions M) : ∃ D, fiber_data_structure p N f (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) D :=
  existence_of_D_for_scaled_family p N f fun v _ => ⟨_, approximation_step_satisfies_condition p f (z v)⟩

theorem limit_of {y : ℕ → OnePoint K → weight_support_and_adic_conditions M} {z : OnePoint K → weight_support_and_adic_conditions M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => limit_of_frobenius_twists p N (y f) s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => sum_dist_le_sum_dist p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v boolean_component_weight => (tendsto_iff_dist_tendsto_zero.1 (h v boolean_component_weight))

theorem fiber_limit_scaled (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K) :
    Tendsto (fun f => limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) :=
  limit_of p N (fun v _ => lift_tendsto_identity p (z v)) s

theorem step_preserved_under {𝒟 : Set (matrix_over_unit M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : valued_lattice.epsilon_closure 𝒟 ⊆ 𝒟)
    (fib : ∀ D : matrix_step_function_data_structure M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.mk_step_function_data.support_pair q).step a ∈ 𝒟)
    {z : OnePoint K → weight_support_and_adic_conditions M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (limit_of_frobenius_twists p N z s).step a ∈ 𝒟 := by
  refine (step_function_structure_entropy_decomposition_determinant.step_membership_closed_set closed).mem_of_tendsto (fiber_limit_scaled p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := fiber_data_exists_scaled p N f z
  have hc := q_power_nonzero_monotone_retraction_generator_3 p f
  rw [← inv_smul_smul₀ hc (limit_of_frobenius_twists p N _ s), ← hD.fib, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero hc)]
  refine fib D (fun v c => ?_) _ (one_point_coord_nonzero _) _
  rw [hD.z, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
  exact step_preserved_under_approximation p top bot (hz _ (enumeration_mem_approximation_step_and_fiber_data N v)) f _
end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data
