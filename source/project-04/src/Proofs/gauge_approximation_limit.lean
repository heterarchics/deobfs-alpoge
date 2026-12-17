module
public import Proofs.truncated_gauge_approximation_2
import Proofs.zmod_gauss_sum_reduction

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ}

structure approximation_data_truncated_gauge_approximation (D : dense_data_structure W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, reduction_structure_residue_map_module_structure W j
  prime_bound : 7 ≤ p
  invariant_extends_to_all_levels : measurable_bdd_above_condition p γ
  fg_implies_finite_span : ∀ k, good_tuple_structure_truncated_gauge_approximation D (δ k) (X k)
  lim : Tendsto (fun k => l2_distance_squared p γ (δ k)) atTop (𝓝 0)

variable {D : dense_data_structure W} {γ γ' : ℝ → ℝ≥0}

def approximation_data_truncated_gauge_approximation.Z (A : approximation_data_truncated_gauge_approximation D γ) (j : ℕ) : reduction_structure_residue_map_module_structure W j := fun E => limUnder atTop fun k => A.X k j E

theorem relation_closed_under_limits_truncated_gauge_approximation_2 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, witt_congruence_pair Ξ (x k) (y k)) : witt_congruence_pair Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (seminorm_nonneg_probabilistic_independence_bounds _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := seminorm_triangle_inequality_probabilistic_independence_bounds Ξ a (x k) b
    rw [(h k).parallel_busemann_eq] at h₁
    linarith [seminorm_le_dist Ξ a (x k), seminorm_le_dist Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {a b : Y} {x y : ℕ → Y}
omit [katet_metric_space Y] in
theorem inner_product_tendsto (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => inner_product_form (x k) (y k)) atTop (𝓝 (inner_product_form a b)) := by
  have := ((normed_smul_metric_space.inner_continuous_normed_cone_structure_2 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem box2_op_continuous (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((normed_smul_metric_space.infop_continuous (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem approximation_data_exists_truncated_gauge_approximation (hp : 7 ≤ p) (h : approximation_transfer_3 p γ) : Nonempty (approximation_data_truncated_gauge_approximation D γ) := by
  choose δ X F lt using fun k : ℕ => approximate_by_valid D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem quotient_distance_formula (hp : 7 ≤ p) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * l2_distance_squared p γ γ' := by
  rw [dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, pairing_shift_mixed hp hE h h hj, pairing_shift_mixed hp hE h' h' hj, pairing_shift_mixed hp hE h h' hj,
    l2_distance_expansion h h', min_self]
  ring

namespace approximation_data_truncated_gauge_approximation
variable (A : approximation_data_truncated_gauge_approximation D γ) {E : product_finite_type → ZMod (p ^ n)}

theorem low_converges (hj : j ≤ n) (hE : uniform_random_variable E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← quotient_distance_formula (D := D) A.prime_bound hE A.invariant_extends_to_all_levels (A.fg_implies_finite_span _).invariant_extends_to_all_levels hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem X_converges_to_Z_z_section_convergence_2 {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.low_converges (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.fg_implies_finite_span a).lift_dist_eq_dist A.prime_bound (A.fg_implies_finite_span b) le_rfl hE
  rw [up_j_is_identity, up_j_is_identity] at this
  exact this.trans_lt (hN a ha b hb)
theorem up_converges (hj : j ≤ n) (hE : uniform_random_variable E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.X_converges_to_Z_z_section_convergence_2 (lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hE)

theorem approx_preserved_under_up_map (hj : j ≤ n) (hE : uniform_random_variable E) : witt_congruence_pair (taylor_expand_map W n E) ((A.Z j).up n E) (low D n γ j E) :=
  relation_closed_under_limits_truncated_gauge_approximation_2 (A.up_converges hj hE) (A.low_converges hj hE) fun k => (A.fg_implies_finite_span k).of_target A.prime_bound hj hE
theorem of_target {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : witt_congruence_pair (taylor_expand_map W j E) (A.Z j E) (digit_weighted_sum D j (fun _ => γ) E) := by
  have := A.approx_preserved_under_up_map le_rfl hE
  rwa [up_j_is_identity, low, cone_pairing_decomposition.multi_convolution_profile_equality (γ' := fun _ => γ) fun i hi => by simp [truncated_gauge, hi]] at this

theorem gram_matrix_of_function (A' : approximation_data_truncated_gauge_approximation D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    inner_product_form ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  rw [← pairing_shift_mixed (D := D) A.prime_bound hE A.invariant_extends_to_all_levels A'.invariant_extends_to_all_levels hj]
  refine tendsto_nhds_unique (inner_product_tendsto (A.up_converges hj hE) (A'.up_converges hj' hE)) ?_
  simp only [fun k => (A.fg_implies_finite_span k).up_n_eq_low_iff A.prime_bound (A'.fg_implies_finite_span k) hj hj' hE]
  exact inner_product_tendsto (A.low_converges hj hE) (A'.low_converges hj' hE)

theorem top_val {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : inner_product_form (kernel_quotient_path_construction W E) (A.Z j E) = j * integral_single p γ := by
  rw [← cardinality_of_low_set (D := D) A.prime_bound hE A.invariant_extends_to_all_levels le_rfl, ← up_j_is_identity (A.Z j)]
  refine tendsto_nhds_unique (inner_product_tendsto tendsto_const_nhds (A.up_converges le_rfl hE)) ?_
  simp only [fun k => (A.fg_implies_finite_span k).top_val A.prime_bound le_rfl hE]
  exact inner_product_tendsto tendsto_const_nhds (A.low_converges le_rfl hE)

theorem zero_2 {E : product_finite_type → ZMod (p ^ 0)} (hE : uniform_random_variable E) : A.Z 0 E = 0 := by
  have := A.gram_matrix_of_function A le_rfl le_rfl hE
  rw [up_j_is_identity, dist_self_eq_norm_sq, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem Z_equiv (j : ℕ) : eqv_and_measurable_structure (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.X_converges_to_Z_z_section_convergence_2 hE).const_smul g) ?_
    simp only [fun k => (A.fg_implies_finite_span k).eqv j g E hE]
    exact A.X_converges_to_Z_z_section_convergence_2 (hE.loc_rename g)
  phi_satisfies_property E hE := member_implies_property_truncated_gauge_approximation A.prime_bound hE (fun _ => A.invariant_extends_to_all_levels) (A.of_target hE)

omit [W.IsDense] in
theorem mem_and_inv_mem_implies_reduction_nonzero (β : (ZMod (p ^ j))ˣ) {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.fg_implies_finite_span k).unit j β E hE]

theorem shift_label (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  refine tendsto_nhds_unique (box2_op_continuous (A.up_converges hj (indep_pair_iff_probabilistic_independence_bounds_2.1 (cone_pairing_decomposition.independent_add_multiple hE _)).1)
    (A.up_converges hj' h₂)) ?_
  simp only [fun k => (A.fg_implies_finite_span k).sh n j j' i hj hj' hi E E' hE]
  exact box2_op_continuous (A.up_converges hj h₁) (A.up_converges hj' h₂)

theorem z_function_agrees_with_X {X : ∀ j, reduction_structure_residue_map_module_structure W j} (F : good_tuple_structure_truncated_gauge_approximation D γ X) {E : product_finite_type → ZMod (p ^ j)} (hE : uniform_random_variable E) : A.Z j E = X j E := by
  rw [← up_j_is_identity (A.Z j), ← up_j_is_identity (X j)]
  refine tendsto_nhds_unique (A.up_converges le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.fg_implies_finite_span k).lift_dist_eq_dist A.prime_bound F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.low_converges le_rfl hE)

end approximation_data_truncated_gauge_approximation

end entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
