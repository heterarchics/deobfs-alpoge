module
public import Proofs.truncated_gauge_approximation
import Proofs.zmod_reduction_lift
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ}
structure cone_approximation_data (D : dense_data_structure W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, modular_function_space W j
  prime_bound_2 : 7 ≤ p
  weighted_step_function : measurable_bdd_above_on_Ico p γ
  flat_case_split : ∀ k, approximation_data_field_sieve_construction D (δ k) (X k)
  lim : Tendsto (fun k => l2_distance_squared p γ (δ k)) atTop (𝓝 0)
variable {D : dense_data_structure W} {γ γ' : ℝ → ℝ≥0}
def cone_approximation_data.Z (A : cone_approximation_data D γ) (j : ℕ) : modular_function_space W j := fun E => limUnder atTop fun k => A.X k j E
theorem tendsto_preserves_relation {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, corner_distance_structure Ξ (x k) (y k)) : corner_distance_structure Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [corner_distance_structure] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (busemann_nonneg _ _ _)
  linarith [h k, busemann_triangle_ineq Ξ a (x k) b, busemann_triangle_ineq Ξ (x k) (y k) b, busemann_le_dist Ξ a (x k),
    busemann_le_dist Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {a b : Y} {x y : ℕ → Y}
omit [katet_metric_space Y] in
theorem tendsto_midpoint (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => inner_product_form (x k) (y k)) atTop (𝓝 (inner_product_form a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendsto_add_seq (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => op_lipschitz _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem nonempty_approx_sequence_for_prime_ge_7 (hp : 7 ≤ p) (h : approximation_transfer_3 p γ) : Nonempty (cone_approximation_data D γ) := by
  choose δ X F lt using fun k : ℕ => approximate_by_rational D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem dist_of_shifted_measures (hp : 7 ≤ p) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (h : measurable_bdd_above_on_Ico p γ)
    (h' : measurable_bdd_above_on_Ico p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * l2_distance_squared p γ γ' := by
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, inner_product_shift_one hp hE h h hj, inner_product_shift_one hp hE h' h' hj,
    inner_product_shift_one hp hE h h' hj, distance_identity_module_map_teichmuller h h', min_self]
  ring
namespace cone_approximation_data
variable (A : cone_approximation_data D γ) {E : product_finite_type → ZMod (p ^ n)}
theorem low_converges_to_limit (hj : j ≤ n) (hE : uniform_random_variable E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * l2_distance_squared p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← dist_of_shifted_measures (D := D) A.prime_bound_2 hE A.weighted_step_function (A.flat_case_split k).weighted_step_function hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem X_converges_to_Z_z_section_convergence_3 {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.flat_case_split k).dist_low_eq_up A.prime_bound_2 (A.flat_case_split k') le_rfl hE
    rwa [up_j_identity, up_j_identity] at e
  have c := (A.low_converges_to_limit le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem X_up_converges_to_Z_up (hj : j ≤ n) (hE : uniform_random_variable E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.X_converges_to_Z_z_section_convergence_3 (hE.comp (reduction_injective_probabilistic_independence_bounds hj))
theorem approx_pull_preserves (hj : j ≤ n) (hE : uniform_random_variable E) : corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) ((A.Z j).up n E) (low D n γ j E) :=
  tendsto_preserves_relation (A.X_up_converges_to_Z_up hj hE) (A.low_converges_to_limit hj hE) fun k => (A.flat_case_split k).Z_satisfies_relation A.prime_bound_2 hj hE
theorem Z_satisfies_relation {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) :
    corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W j E) (A.Z j E) (digit_weighted_sum D j (fun _ => γ) E) := by
  have h := A.approx_pull_preserves le_rfl hE
  rwa [up_j_identity, low,
    cone_pairing_decomposition.product_distribution_equal_weights (γ' := fun _ => γ) (fun i hi => by simp [truncated_gauge, hi]) E] at h
theorem cross_sum_p_adic (A' : cone_approximation_data D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    inner_product_form ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  rw [← inner_product_shift_one (D := D) A.prime_bound_2 hE A.weighted_step_function A'.weighted_step_function hj]
  exact tendsto_nhds_unique (tendsto_midpoint (A.X_up_converges_to_Z_up hj hE) (A'.X_up_converges_to_Z_up hj' hE)) <|
    (tendsto_midpoint (A.low_converges_to_limit hj hE) (A'.low_converges_to_limit hj' hE)).congr fun k =>
    ((A.flat_case_split k).invariant_x A.prime_bound_2 (A'.flat_case_split k) hj hj' hE).symm
theorem top_val {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : inner_product_form (kernel_quotient_path_construction W E) (A.Z j E) = j * integral_single p γ := by
  rw [← height_formula (D := D) A.prime_bound_2 hE A.weighted_step_function le_rfl]
  refine tendsto_nhds_unique (tendsto_midpoint tendsto_const_nhds (A.X_converges_to_Z_z_section_convergence_3 hE)) ?_
  refine (tendsto_midpoint tendsto_const_nhds (A.low_converges_to_limit le_rfl hE)).congr fun k => ?_
  have e := (A.flat_case_split k).top_val A.prime_bound_2 le_rfl hE
  rw [up_j_identity] at e
  exact e.symm
theorem zero_2 {E : product_finite_type → ZMod (p ^ 0)} (hE : uniform_random_variable E) : A.Z 0 E = 0 := by
  have h := A.cross_sum_p_adic A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [up_j_identity, norm_sq_eq_sq_norm] at h
  simpa [norm_from_origin] using h
theorem output_satisfies (j : ℕ) : eqv_and_measurable_structure (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.X_converges_to_Z_z_section_convergence_3 hE))
    ((A.X_converges_to_Z_z_section_convergence_3 (hE.loc_action g)).congr fun k => ((A.flat_case_split k).eqv j g E hE).symm)
  apply_satisfies _ hE := bounded_element_implies_property A.prime_bound_2 hE (fun _ => A.weighted_step_function) (A.Z_satisfies_relation hE)
omit [W.IsDense] in
theorem stdBasis_x (β : (ZMod (p ^ j))ˣ) {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.flat_case_split k).unit j β E hE)
theorem shift_label (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_3.1 (cone_pairing_decomposition.independence_add_scalar_multiple hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (tendsto_add_seq (A.X_up_converges_to_Z_up hj h₃) (A.X_up_converges_to_Z_up hj' h₂))
    ((tendsto_add_seq (A.X_up_converges_to_Z_up hj h₁) (A.X_up_converges_to_Z_up hj' h₂)).congr fun k =>
      ((A.flat_case_split k).sh n j j' i hj hj' hi E E' hE).symm)
theorem Z_equals_X_unique {X : ∀ j, modular_function_space W j} (F : approximation_data_field_sieve_construction D γ X) {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.X_converges_to_Z_z_section_convergence_3 hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.low_converges_to_limit le_rfl hE)).congr fun k => ?_
  have e := (A.flat_case_split k).dist_low_eq_up A.prime_bound_2 F le_rfl hE
  rw [up_j_identity, up_j_identity] at e
  exact e.symm
end cone_approximation_data
end entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
