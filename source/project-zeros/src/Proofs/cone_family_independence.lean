module

public import Proofs.filter_moment_lower_bound
public import Proofs.three_point_sieve
public import Proofs.filter_construction_orthogonality
public import Proofs.sieve_weight_constructions
import Proofs.cone_construction_properties
import Proofs.cone_decomposition_validity
import Proofs.cone_distance_identity
import Proofs.det_truncation_invariance
import Proofs.filter_interval_cone
import Proofs.zmod_digit_extraction
import Proofs.equidistribution_relabeling
import Proofs.independence_factorization
import Proofs.cone_eval_mod_p
import Proofs.cone_approximation_bounds_2
import Proofs.group_action_independence
import Proofs.product_mmf_pairing
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.kernel_equivariance_local
import Proofs.approximation_independence
import Proofs.finset_sum_pair_ops
import Proofs.equidistribution_independence
import Proofs.projection_renaming_subgroup
import Proofs.antipodal_normed_cone
import Proofs.normed_cone_structure
import Proofs.step_function_integration
import Proofs.scaled_sum_independence
import Proofs.event_probability_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.approximation_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)

theorem independent_projection_outer_measure_and_shift_bounds {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : product_finite_type → σ → Γ} (hF : uniform_random_variable F)
    (α : σ) : uniform_random_variable fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem reduction_commutes_with_coefficient {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    residual_map p m (binomial_power_matrix (v : ZMod (p ^ n)) x i) = binomial_power_matrix (v : ZMod (p ^ m)) (fun l => residual_map p m (x l)) i := by
  simp only [equals_cast_hom hmn, binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem restriction_x {r m n : ℕ} (hmn : m ≤ n) {a : mono_data r} (ha : all_satisfy_predicate m a) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) :
    cone_family_by_option_int S n a Z v = cone_family_by_option_int S m a (fun ω i => residual_map p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [cone_family_by_option_int, cone_reversed_coefficients, additive_combinatorics_sieve.Cone.cone_module_from_family]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    exact (additive_combinatorics_sieve.Cone.cone_level_compatibility S (ha (Fin.rev α)) hmn (independent_projection_outer_measure_and_shift_bounds one_point_weighted_sum_probabilistic_independence_bounds α)).2
  | some u =>
    simp only [cone_family_by_option_int, cone_with_integer_shift, additive_combinatorics_sieve.Cone.cone_module_from_family]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    rw [(additive_combinatorics_sieve.Cone.cone_level_compatibility S (ha α) hmn (independent_projection_outer_measure_and_shift_bounds (spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _) α)).2]
    congr 1
    funext ω
    exact reduction_commutes_with_coefficient hmn u (Z ω) α

theorem scalar_mult_preserves_condition_approximation_distance_bounds_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (k : ℕ) : decreasing_truncated_sequence_prop n (k • a) := by
  have h := spectral_character_approximation.cone_approximation_bounds_2.scalar_mul_preserves_bound ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem indicator_satisfies_condition {m : ℕ} {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) :
    all_satisfy_predicate m (decreasing_scalar_cone_sequence m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  scalar_mult_preserves_condition_approximation_distance_bounds_2 (spectral_character_approximation.Filter.filter_interval_cone_indicators.cone_unit_satisfies jacket_instance m) _

theorem linear_in_first_arg {r n : ℕ} {a : mono_data r} (ha : all_satisfy_predicate n a) (c : ℝ≥0) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) : cone_family_by_option_int S n (c • a) Z v = c • cone_family_by_option_int S n a Z v := by
  cases v with
  | none => exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (fun i => ha (Fin.rev i)) c one_point_weighted_sum_probabilistic_independence_bounds
  | some u => exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S ha c (spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)

theorem finite_sum_preserves_independence_approximation_distance_bounds_2 {Γ : Type} {Z : product_finite_type → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, stabilizer_of_coloring Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact weighted_triple_approximation.indep_add_mem (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem is_independent_approximation_distance_bounds_2 {κ r n : ℕ} (tag_of : ℝ≥0) {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥)
    {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hrn : r ≤ n) :
    stabilizer_of_coloring Z (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) := by
  unfold filter_construction_sieve_constructions_3
  refine entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.construction_preserves_property_product_mmf_pairing (fun x _ => finite_sum_preserves_independence_approximation_distance_bounds_2 _ _ fun k _ => ?_) _
  refine stabilizer_of_coloring.mono (spectral_character_approximation.cone_evaluation_bounds.cone_eval_is_nonneg S (fun i => ?_) (independent_projection_outer_measure_and_shift_bounds one_point_weighted_sum_probabilistic_independence_bounds k) _) fun ω ω' h => by rw [h]
  exact spectral_character_approximation.cone_approximation_bounds_2.scalar_mul_preserves_bound (additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds.property_upward_closed (indicator_satisfies_condition jacket_instance i) hrn) _

theorem reduction_invariance {κ r n : ℕ} (hrn : r ≤ n) (tag_of : ℝ≥0) {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥)
    {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    filter_construction_sieve_constructions_3 S tag_of 𝒥 Z = filter_construction_sieve_constructions_3 S tag_of 𝒥 (fun ω k i => residual_map p r (Z ω k i)) := by
  unfold filter_construction_sieve_constructions_3
  congr 1
  funext x
  refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
  exact restriction_x S hrn (fun i => spectral_character_approximation.cone_approximation_bounds_2.scalar_mul_preserves_bound (indicator_satisfies_condition jacket_instance i) _) (independent_projection_outer_measure_and_shift_bounds one_point_weighted_sum_probabilistic_independence_bounds k) _

theorem of_identity (v : Fin 3) : mk_renaming_perm (Q_to_B v) = 5 * (complement_weight v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [mk_renaming_perm, Q_to_B, complement_weight, A, Real.coe_toNNReal'] <;> norm_num

theorem main_identity_approximation_distance_bounds_2 {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥)
    {E : product_finite_type → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : uniform_random_variable E) :
    fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => (ϖ * mk_renaming_perm (Q_to_B (three_point_index p x))) • span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)) = filter_construction_sieve_constructions_3 S (5 * ϖ) 𝒥 E := by
  unfold filter_construction_sieve_constructions_3
  congr 1
  funext x
  rw [scalar_mul_sum_commutes]
  refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      decreasing_scalar_cone_sequence m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← linear_in_first_arg S (indicator_satisfies_condition jacket_instance) _ (independent_projection_outer_measure_and_shift_bounds hE k), of_identity]
  congr 2
  ring

end Digits

section section_name_20

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ]

theorem filter_map_smul_approximation_distance_bounds_2 (Z : product_finite_type → Γ) (c : ℝ≥0) (z : W.M.F) : preserves_truncation Z (c • z) = c • preserves_truncation Z z := by
  have hp := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 z
  have hp1 : stabilizer_of_coloring Z (preserves_truncation Z z) := hp.1
  have hp2 : inner_product_form z (preserves_truncation Z z) = norm_from_origin (preserves_truncation Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, stabilizer_of_coloring Z u → inner_product_form z u ≤ inner_product_form (preserves_truncation Z z) u := fun u hu => hp.2.2.1 u hu
  refine renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 ((fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ hp1)
    (fun v boolean_component_weight => ?_) ?_
  · rw [normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp3 v boolean_component_weight) (NNReal.coe_nonneg c)
  · rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.smul_invariant_dist, hp2]
    exact le_of_eq (by ring)

theorem dense_filter_scalar_mul [W.IsDense] {X : product_finite_type → Γ} (hX : uniform_random_variable X) {u : W.M.F} (hu : stabilizer_of_coloring X u) (θ c : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps W (c * θ) (c • u) = c • step_indicator_diff_orthogonal_pair_lattice_steps W θ u := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hcu : stabilizer_of_coloring X (c • u) := (fixed_set_of_cocycle_nonempty_closed X).1.smul c _ hu
  rw [eq_G_minus hB hcu (c * θ), eq_G_minus hB hu θ, mul_smul, ← normed_smul_metric_space.smul_dist_add, filter_map_smul_approximation_distance_bounds_2]

end section_name_20

section valid_modular_assignment

theorem reduction_preserves_property {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → product_finite_type → ZMod (p ^ n)} {V : σ → product_finite_type → ℤ} (h : valid_modular_assignment τ E V) :
    valid_modular_assignment τ (fun α ω => residual_map p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun ω hω => ?_) (h.2 α)⟩
  · refine entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence.indep_map_bijective h.1 (fun x α => residual_map p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact reduction_additive hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show residual_map p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [equals_cast_hom hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show residual_map p m (E α ω) = slice_by_fixed_q (p ^ m) (V α) ω
    rw [he]
    simp only [slice_by_fixed_q, equals_cast_hom hmn, map_intCast]

end valid_modular_assignment

end spectral_character_approximation.Filter.approximation_distance_bounds
