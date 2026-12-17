module
public import Proofs.truncated_gauge_approximation
import Proofs.zmod_gauss_sum_reduction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ}
structure cone_approximation_data (D : dense_data_structure W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, divisibility_structure W j
  prime_bound_3 : 7 ≤ p
  is_orthogonal_to_span_generalized : measurable_bdd_above_on_Ico p γ
  height_bind_le : ∀ k, compatible_family_truncated_gauge_approximation D (δ k) (X k)
  lim : Tendsto (fun k => l2_distance_squared p γ (δ k)) atTop (𝓝 0)
variable {D : dense_data_structure W} {γ γ' : ℝ → ℝ≥0}
def cone_approximation_data.Z (A : cone_approximation_data D γ) (j : ℕ) : divisibility_structure W j := fun E => limUnder atTop fun k => A.X k j E
theorem tendsto_preserves_relation {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, witt_congruence_pair Ξ (x k) (y k)) : witt_congruence_pair Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [witt_congruence_pair] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (busemann_nonneg _ _ _)
  linarith [h k, busemann_triangle_ineq Ξ a (x k) b, busemann_triangle_ineq Ξ (x k) (y k) b, busemann_le_dist Ξ a (x k),
    busemann_le_dist Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {a b : Y} {x y : ℕ → Y}
omit [katet_metric_space Y] in
theorem binary_op_continuous (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => fin_sum_inclusion (x k) (y k)) atTop (𝓝 (fin_sum_inclusion a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem op_box_continuous (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem nonempty_approx_sequence_for_prime_ge_7 (hp : 7 ≤ p) (h : polynomial_function_family p γ) : Nonempty (cone_approximation_data D γ) := by
  choose δ X F lt using fun k : ℕ => approximate_by_rational D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem dist_low_squared_formula (hp : 7 ≤ p) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) (h : measurable_bdd_above_on_Ico p γ)
    (h' : measurable_bdd_above_on_Ico p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * l2_distance_squared p γ γ' := by
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, inner_product_truncated_pair hp hE h h hj, inner_product_truncated_pair hp hE h' h' hj,
    inner_product_truncated_pair hp hE h h' hj, distance_identity_module_map_teichmuller h h', min_self]
  ring
namespace cone_approximation_data
variable (A : cone_approximation_data D γ) {E : saturation_set → ZMod (p ^ n)}
theorem low_converges_to_limit (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * l2_distance_squared p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← dist_low_squared_formula (D := D) A.prime_bound_3 hE A.is_orthogonal_to_span_generalized (A.height_bind_le k).is_orthogonal_to_span_generalized hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem X_converges_to_Z_z_section_convergence_3 {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.height_bind_le k).dist_low_eq_up A.prime_bound_3 (A.height_bind_le k') le_rfl hE
    rwa [up_j_identity, up_j_identity] at e
  have c := (A.low_converges_to_limit le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem X_up_converges_to_Z_up (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.X_converges_to_Z_z_section_convergence_3 (hE.comp (reduction_injective_probabilistic_independence_bounds hj))
theorem equivalence_preserved_under_extension (hj : j ≤ n) (hE : proper_analytic_action_data E) : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) ((A.Z j).up n E) (low D n γ j E) :=
  tendsto_preserves_relation (A.X_up_converges_to_Z_up hj hE) (A.low_converges_to_limit hj hE) fun k => (A.height_bind_le k).Z_satisfies_relation A.prime_bound_3 hj hE
theorem Z_satisfies_relation {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) :
    witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W j E) (A.Z j E) (digit_weighted_sum D j (fun _ => γ) E) := by
  have h := A.equivalence_preserved_under_extension le_rfl hE
  rwa [up_j_identity, low,
    cone_pairing_decomposition.product_distribution_equal_weights (γ' := fun _ => γ) (fun i hi => by simp [truncated_gauge, hi]) E] at h
theorem inner_product_of_Z_up (A' : cone_approximation_data D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : proper_analytic_action_data E) :
    fin_sum_inclusion ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  rw [← inner_product_truncated_pair (D := D) A.prime_bound_3 hE A.is_orthogonal_to_span_generalized A'.is_orthogonal_to_span_generalized hj]
  exact tendsto_nhds_unique (binary_op_continuous (A.X_up_converges_to_Z_up hj hE) (A'.X_up_converges_to_Z_up hj' hE)) <|
    (binary_op_continuous (A.low_converges_to_limit hj hE) (A'.low_converges_to_limit hj' hE)).congr fun k =>
    ((A.height_bind_le k).invariant_2 A.prime_bound_3 (A'.height_bind_le k) hj hj' hE).symm
theorem lift_sum_formula {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) : fin_sum_inclusion (gamma_condition W E) (A.Z j E) = j * integral_single p γ := by
  rw [← height_formula (D := D) A.prime_bound_3 hE A.is_orthogonal_to_span_generalized le_rfl]
  refine tendsto_nhds_unique (binary_op_continuous tendsto_const_nhds (A.X_converges_to_Z_z_section_convergence_3 hE)) ?_
  refine (binary_op_continuous tendsto_const_nhds (A.low_converges_to_limit le_rfl hE)).congr fun k => ?_
  have e := (A.height_bind_le k).lift_sum_formula A.prime_bound_3 le_rfl hE
  rw [up_j_identity] at e
  exact e.symm
theorem integrable_zero_2 {E : saturation_set → ZMod (p ^ 0)} (hE : proper_analytic_action_data E) : A.Z 0 E = 0 := by
  have h := A.inner_product_of_Z_up A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [up_j_identity, norm_sq_eq_sq_norm] at h
  simpa [p_adic_norm_formula] using h
theorem Z_is_equivalence (j : ℕ) : eqv_and_measurable_structure (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.X_converges_to_Z_z_section_convergence_3 hE))
    ((A.X_converges_to_Z_z_section_convergence_3 (hE.loc_action g)).congr fun k => ((A.height_bind_le k).eqv j g E hE).symm)
  valid_implies_well_formed _ hE := bounded_element_implies_property A.prime_bound_3 hE (fun _ => A.is_orthogonal_to_span_generalized) (A.Z_satisfies_relation hE)
omit [W.IsDense] in
theorem lift_mul_invariance (β : (ZMod (p ^ j))ˣ) {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.height_bind_le k).unit j β E hE)
theorem coprimality_of_Z_up (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_3.1 (cone_pairing_decomposition.independence_add_scalar_multiple hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (op_box_continuous (A.X_up_converges_to_Z_up hj h₃) (A.X_up_converges_to_Z_up hj' h₂))
    ((op_box_continuous (A.X_up_converges_to_Z_up hj h₁) (A.X_up_converges_to_Z_up hj' h₂)).congr fun k =>
      ((A.height_bind_le k).sh n j j' i hj hj' hi E E' hE).symm)
theorem Z_equals_X_unique {X : ∀ j, divisibility_structure W j} (F : compatible_family_truncated_gauge_approximation D γ X) {E : saturation_set → ZMod (p ^ j)} (hE : proper_analytic_action_data E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.X_converges_to_Z_z_section_convergence_3 hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.low_converges_to_limit le_rfl hE)).congr fun k => ?_
  have e := (A.height_bind_le k).dist_low_eq_up A.prime_bound_3 F le_rfl hE
  rw [up_j_identity, up_j_identity] at e
  exact e.symm
end cone_approximation_data
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
