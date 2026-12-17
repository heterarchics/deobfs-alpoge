module

public import Proofs.frobenius_twist_limit
import Proofs.orthogonal_pair_congruence
import Proofs.modular_lattice_step_metric

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section triple_complementary_flag
variable (p : ℕ) [Fact p.Prime]

theorem q_power_nonzero_monotone_retraction_generator_2 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem real_pow_tendsto_atTop : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def approximation_step_frobenius_approximation_convergence (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • step_function_truncate (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem approximation_step_scaled_identity (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f z = step_function_truncate (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (q_power_nonzero_monotone_retraction_generator_2 p f) _

theorem approximation_step_satisfies_condition (f : ℕ) (z : M.F) : is_step_function_matrix_step_filtration_foundations ((p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f z) (p ^ f * f) :=
  approximation_step_scaled_identity p f z ▸ exists_bounded_of_nat _ _

theorem dist_approx_bound_embedding_weighted_sum_approximation (f : ℕ) (z : M.F) : dist (approximation_step_frobenius_approximation_convergence p f z) z ≤ √M.top_val / p ^ f + dist z (z.truncate_step f) := by
  have round : dist (approximation_step_frobenius_approximation_convergence p f z) (z.truncate_step f) ≤ √M.top_val / p ^ f := by
    have of_target := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.truncate_step f)
    conv_lhs => rw [← inv_smul_smul₀ (q_power_nonzero_monotone_retraction_generator_2 p f) (z.truncate_step f)]
    rw [approximation_step_frobenius_approximation_convergence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, step_function_truncate, Nat.cast_mul, Nat.cast_pow, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_2 (q_power_nonzero_monotone_retraction_generator_2 p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact of_target.trans_eq (one_mul _)
  linarith [dist_triangle_right (approximation_step_frobenius_approximation_convergence p f z) z (z.truncate_step f)]

theorem tendsto_z_v (z : M.F) : Tendsto (fun f => approximation_step_frobenius_approximation_convergence p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_approx_bound_embedding_weighted_sum_approximation p f z) ?_)
  simpa using ((real_pow_tendsto_atTop p).const_div_atTop √M.top_val).add (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps z)

theorem approximation_step_preserves_domain {𝒟 : Set (matrix_over_unit M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (approximation_step_frobenius_approximation_convergence p f z).step a ∈ 𝒟 := by
  rw [approximation_step_frobenius_approximation_convergence, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero (q_power_nonzero_monotone_retraction_generator_2 p f)), step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite,
    step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (q_power_nonzero_monotone_retraction_generator_2 p f)]
  split_ifs
  exacts [top, hz _, bot]
end triple_complementary_flag

section Node
omit [Field K]
def twisted_filtration (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem enumeration_mem_approximation_step_and_fiber_data (N : Finset (OnePoint K)) (v : Fin N.card) : twisted_filtration N v ∈ N := (N.equivFin.symm v).2

theorem section_index_decomposition {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, twisted_filtration N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [twisted_filtration]⟩

theorem enumeration_sum_reindex {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (twisted_filtration N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem one_point_det_nonzero_measure_minkowski_constructions {a b : OnePoint K} (h : a ≠ b) :
    one_point_to_matrix_matrix_step_filtration_foundations a 0 0 * one_point_to_matrix_matrix_step_filtration_foundations b 0 1 ≠ one_point_to_matrix_matrix_step_filtration_foundations a 0 1 * one_point_to_matrix_matrix_step_filtration_foundations b 0 0 := by
  cases a <;> cases b <;> simp_all [one_point_to_matrix_matrix_step_filtration_foundations, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure fiber_data_structure (f : ℕ) (y : OnePoint K → weight_support_and_adic_conditions M) (D : matrix_step_function_data_structure M N.card) : Prop where
  g : D.g = fun v => one_point_to_matrix_matrix_step_filtration_foundations (tensor_decomposition_full p f (twisted_filtration N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (twisted_filtration N v)
  fib : ∀ s, D.mk_step_function_data.ef (scaled_base_point (tensor_decomposition_full p f s)) = (p : ℝ≥0) ^ f • limit_of_frobenius_twists p N y s

theorem fiber_data_exists (f : ℕ) {y : OnePoint K → weight_support_and_adic_conditions M} (hy : ∀ v ∈ N, ∃ R, is_step_function_matrix_step_filtration_foundations ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, fiber_data_structure p N f y D := by
  classical
  choose R hR using fun v => hy _ (enumeration_mem_approximation_step_and_fiber_data N v)
  have inj : Function.Injective fun v => tensor_decomposition_full p f (twisted_filtration N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((chain_threshold_structure.iterated_frobenius K p).up_down_id_one_point f) h))
  let D : matrix_step_function_data_structure M N.card :=
    { g v := one_point_to_matrix_matrix_step_filtration_foundations (tensor_decomposition_full p f (twisted_filtration N v))
      det v := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
      reduced_matrix_construction _ _ h := one_point_det_nonzero_measure_minkowski_constructions (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (twisted_filtration N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← agg_scaled_by_prime_power p N y s f]
  refine (eq_of_divisor_data_no_bound p _ _ _ D (fun v => tensor_decomposition_full p f (twisted_filtration N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (one_point_orthogonality_iff_eq _ _).2 rfl) fun v => by rw [chain_threshold_structure.up_down_id_one_point]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := section_index_decomposition hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (enumeration_mem_approximation_step_and_fiber_data N v)

theorem fiber_data_exists_scaled (f : ℕ) (z : OnePoint K → weight_support_and_adic_conditions M) : ∃ D, fiber_data_structure p N f (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) D :=
  fiber_data_exists p N f fun v _ => ⟨_, approximation_step_satisfies_condition p f (z v)⟩

theorem fiber_limit_continuous {y : ℕ → OnePoint K → weight_support_and_adic_conditions M} {z : OnePoint K → weight_support_and_adic_conditions M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => limit_of_frobenius_twists p N (y f) s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_agg_le_sum_dist p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v boolean_component_weight => tendsto_iff_dist_tendsto_zero.1 (h v boolean_component_weight)

theorem fiber_limit_scaled (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K) :
    Tendsto (fun f => limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) :=
  fiber_limit_continuous p N (fun v _ => tendsto_z_v p (z v)) s

theorem fiber_step_closure {𝒟 : Set (matrix_over_unit M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : valued_lattice.epsilon_closure 𝒟 ⊆ 𝒟)
    (fib : ∀ D : matrix_step_function_data_structure M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.mk_step_function_data.ef q).step a ∈ 𝒟)
    {z : OnePoint K → weight_support_and_adic_conditions M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (limit_of_frobenius_twists p N z s).step a ∈ 𝒟 := by
  refine (step_function_structure_entropy_decomposition_determinant.closed_step_preimage closed).mem_of_tendsto (fiber_limit_scaled p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := fiber_data_exists_scaled p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (q_power_nonzero_monotone_retraction_generator_2 p f)]
    exact approximation_step_preserves_domain p top bot (hz _ (enumeration_mem_approximation_step_and_fiber_data N v)) f _
  rw [← inv_smul_smul₀ (q_power_nonzero_monotone_retraction_generator_2 p f) (limit_of_frobenius_twists p N _ s), ← hD.fib, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero (q_power_nonzero_monotone_retraction_generator_2 p f))]
  exact fib D steps _ (pair_s_one_ne_zero _) _
end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data
