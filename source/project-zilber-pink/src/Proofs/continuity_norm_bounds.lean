module
public import Proofs.jordan_block_expansion
public import Proofs.valuation_preserving_map
public import Proofs.admissible_valuation_limit
public import Proofs.projective_line_sum_identities
import Proofs.sub_unit_predicate_lattice
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace teichmuller_eval_continuity
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
private theorem q_map_nat_eq_pow (f : ℕ) : (chain_threshold_structure.main_conclusion_under_induction K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem additive_map_sum_over_finset {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) (s : OnePoint K) : fin_sum_inclusion (limit_of_frobenius_twists p N z s) n' = ∑ v ∈ N, fin_sum_inclusion (z v) n' := by
  have hh := (hn.bilinear_form_tau_equivalence _).1 (closeness_preserved_under_frobenius_sum p N z s hn hk)
  have hsum : ∑ v ∈ N, fin_sum_inclusion (z v) n' = -∑ v ∈ N, fin_sum_inclusion (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v boolean_component_weight => by linarith [(hn.bilinear_form_tau_equivalence _).1 (hk v boolean_component_weight)]
  linarith [sum_seminorm_le_seminorm_sum p N z s n, sum_seminorm_le_seminorm_sum p N z s n']
theorem norm_sq_independent_of_base_point {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    p_adic_norm_formula (limit_of_frobenius_twists p N z s ⊞₂ a • n') ^ 2 = p_adic_norm_formula (limit_of_frobenius_twists p N z s' ⊞₂ a • n') ^ 2 := by
  rw [norm_sq_expansion, norm_sq_expansion, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, additive_map_sum_over_finset hn hk,
    additive_map_sum_over_finset hn hk, norm_independent_of_basepoint_probabilistic_independence_bounds_3 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem continuous_of_lipschitz_by_finite_coords {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem continuous_sq_norm {X : Type*} [MetricSpace X] [normed_smul_metric_space X] : Continuous fun x : X => p_adic_norm_formula x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem continuous_in_z_teichmuller_eval_continuity_2 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => omega_comap p N z :=
  continuous_of_lipschitz_by_finite_coords N fun z z' => (limit_satisfies_property p N z).limit_is_lipschitz (limit_satisfies_property p N z')
theorem continuous_eval_at_base_point (s : OnePoint K) : Continuous fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.box_sum_over_finite_set s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using martingale_type_via_monotone_linear_growth.distance_bound_via_approximation_data_sieve_approximation_bounds_2 ξ η s : LipschitzWith 1 fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.box_sum_over_finite_set s).continuous
theorem continuous_in_xi (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : Continuous fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.proj_map_x f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using martingale_type_via_monotone_linear_growth.dist_map_lipschitz ξ η f s c : LipschitzWith 1 fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.proj_map_x f s c).continuous
theorem continuous_in_z_teichmuller_eval_continuity_3 (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => limit_of_frobenius_twists p N z s :=
  continuous_of_lipschitz_by_finite_coords N fun z z' => sum_dist_le_sum_dist p N z z' s
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem teichmuller_lift_continuous [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => lift_along_embedding p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j)) ^ 2 + ∑ a, ∑ b, p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_linear_fiber_function z a b)) ^ 2 -
    p * (p_adic_norm_formula z₀ ^ 2 + ∑ j, ∑ a, p_adic_norm_formula (z j a) ^ 2)
def transformed_z (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (omega_comap p (one_point_embedding_finset p K) (lift_fiber_function (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z) z j)).proj_map_x f OnePoint.infty c
def rhs (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  p_adic_norm_formula (limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p (transformed_z f c z)) s ⊞₂ (p : ℝ≥0) • ((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z') ^ 2
theorem continuous_in_z_teichmuller_eval_continuity_4 (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => omega_comap p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j) := by
  refine (continuous_in_z_teichmuller_eval_continuity_2 (p := p) _).comp (teichmuller_lift_continuous
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem continuous_in_z_teichmuller_eval_continuity_5 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => omega_comap p (one_point_embedding_finset p K) (lift_linear_fiber_function z a b) := by
  refine (continuous_in_z_teichmuller_eval_continuity_2 (p := p) _).comp (teichmuller_lift_continuous
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem continuous_lhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_sq_norm.comp (continuous_in_z_teichmuller_eval_continuity_4 z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_sq_norm.comp (continuous_in_z_teichmuller_eval_continuity_5 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => continuous_sq_norm.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem continuous_rhs (f : ℕ) (c : pair_with_step_bound M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => transformed_z (K := K) f c z j :=
    (continuous_in_xi f OnePoint.infty c).comp (continuous_in_z_teichmuller_eval_continuity_4 _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p (transformed_z f c z)) s :=
    (continuous_in_z_teichmuller_eval_continuity_3 _ s).comp (teichmuller_lift_continuous (y := transformed_z f c) hj)
  have := (continuous_sq_norm (X := filtration_structure_filtration_weight_decomposition M)).comp ((op_continuous (X := filtration_structure_filtration_weight_decomposition M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z'))))
  exact this
theorem rhs_independent_of_s_teichmuller_eval_continuity_3 (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := norm_sq_independent_of_base_point (c.weight_inverse_exists.smul _) (fun _ _ => c.weight_inverse_exists.mirror_smul_pair (martingale_type_via_monotone_linear_growth.proj_map_integrality _ _ _ _) _) _ s s'

section step_function_is_staircase
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) (e : ℕ)
include hy
theorem finer_sum_scaling (s : OnePoint K) : limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • y t) s =
    ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R (factorization_exponent_stability_result p e s) := by
  have hQ : (chain_threshold_structure.main_conclusion_under_induction K p).Q e ≠ 0 := (chain_threshold_structure.q_positive _ e).ne'
  have h1 : limit_of_frobenius_twists p (one_point_embedding_finset p K) (fun v => (p : ℝ≥0) ^ e • lift_along_embedding p (fun t => ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • y t) v)
      (factorization_exponent_stability_result p e s) = (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • y t) s :=
    sum_scaling_zmod p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • lift_along_embedding p (fun t => ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • y t) v) = lift_along_embedding p y := by
    funext v; simp only [lift_along_embedding, smul_smul, ← q_map_nat_eq_pow (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, zeta_equals_partial_zeta_bounded p (one_point_embedding_finset p K) (lift_along_embedding p y) _ fun v _ => hy _] at h1
  rw [h1, ← q_map_nat_eq_pow (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem scaled_eq_scalar_mul : omega_comap p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • y t) =
    ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).prime_power_vanishing.martingale_from_chain (chain_threshold_structure.main_conclusion_under_induction K p) e := by
  refine martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => ?_
  rw [limit_component_identity, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula, finer_sum_scaling hy e s]
  rfl
theorem of_scaled : p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ • y t)) =
    ((chain_threshold_structure.main_conclusion_under_induction K p).Q e)⁻¹ * p_adic_norm_formula (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R OnePoint.infty) := by
  rw [circumcenter_eq_via_one_point p _ _ OnePoint.infty, finer_sum_scaling hy e, norm_smul_nnreal]
  rfl
end step_function_is_staircase
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem Q_succ_smul_eq_q_smul_Q (Λ : chain_threshold_structure K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [chain_threshold_structure.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem xi_shift_invariance_teichmuller_eval_continuity_3 {Λ : chain_threshold_structure K} (ξ : martingale_type_via_monotone_linear_growth Λ M) (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (i : ℕ) (c' : pair_with_step_bound M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.proj_map_x (f + i) s c' = ξ.proj_map_x f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.map_invariant_under_z_shift f s c c' 0 (by simp [hz, chain_threshold_structure.Q, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]) (by simp [hz', chain_threshold_structure.Q, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self])
  | succ i ih =>
    rw [← add_assoc, ξ.map_invariant_under_z_shift (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, Q_succ_smul_eq_q_smul_Q, Int.cast_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]; rfl)
      (by rw [hz', Q_succ_smul_eq_q_smul_Q, Int.cast_zero, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]; rfl),
      ξ.proj_map_q_step_invariance, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem inv_Q_smul_Q_smul (f i : ℕ) (x : M.F) :
    ((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • x = ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • (chain_threshold_structure.main_conclusion_under_induction K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, q_map_nat_eq_pow, q_map_nat_eq_pow, q_map_nat_eq_pow, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem scaling_compat_teichmuller_eval_continuity_2 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    lift_fiber_function (t • z₀) (fun j a => t • z j a) j = lift_along_embedding p fun u => t • u.elim z₀ (z j) := by
  unfold lift_fiber_function; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem scaling_compat_teichmuller_eval_continuity_3 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    lift_linear_fiber_function (fun j a => t • z j a) a b = lift_along_embedding p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold lift_linear_fiber_function; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem elim_z_has_bound_R (P : integral_data p M) (j t : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem elim_z_shifted_has_bound_R (P : integral_data p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    is_step_function_matrix_step_filtration_foundations (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem scaled_eq_scaled {f i : ℕ} {c : pair_with_step_bound M} {P : integral_data p M} (hz : P.c.z = (chain_threshold_structure.main_conclusion_under_induction K p).Q i • c.z) (j) :
    lift_fiber_function (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z) (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.z j a) j =
      lift_along_embedding p fun u => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [inv_Q_smul_Q_smul f i c.z, ← hz, scaling_compat_teichmuller_eval_continuity_2]
section integral_data
variable {f i : ℕ} {c : pair_with_step_bound M} {P : integral_data p M} (hz : P.c.z = (chain_threshold_structure.main_conclusion_under_induction K p).Q i • c.z)
  (hz' : P.c.z' = (chain_threshold_structure.main_conclusion_under_induction K p).Q i • c.z')
include hz in
theorem lhs_expansion_formula_teichmuller_eval_continuity_3 : lhs (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z) (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.z j a) =
    (((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, p_adic_norm_formula (P.eval_fiber_at_infinity j) ^ 2 + ∑ a, ∑ b, p_adic_norm_formula (P.eval_linear_fiber_at_infinity a b) ^ 2 -
      p * (p_adic_norm_formula P.c.z ^ 2 + ∑ j, ∑ a, p_adic_norm_formula (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_fiber_function (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z)
      (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.z j a) j)) = ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ * p_adic_norm_formula (P.eval_fiber_at_infinity j) := by
    rw [scaled_eq_scaled hz j]; exact of_scaled (elim_z_has_bound_R P j) (f + i)
  have ho (a b : ZMod p) : p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_linear_fiber_function (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ * p_adic_norm_formula (P.eval_linear_fiber_at_infinity a b) := by
    rw [scaling_compat_teichmuller_eval_continuity_3]; exact of_scaled (elim_z_shifted_has_bound_R P a b) (f + i)
  have h0 : p_adic_norm_formula (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z) = ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ * p_adic_norm_formula P.c.z := by
    rw [inv_Q_smul_Q_smul f i c.z, ← hz, norm_smul_nnreal]
  unfold lhs
  simp only [hs, ho, h0, norm_smul_nnreal, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem scaled_eq_scaled_H (j : OnePoint (ZMod p)) : transformed_z f c (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.z j a) j =
    ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.H j := by
  unfold transformed_z; rw [scaled_eq_scaled hz j, scaled_eq_scalar_mul (elim_z_has_bound_R P j) (f + i),
    ← xi_shift_invariance_teichmuller_eval_continuity_3 _ f OnePoint.infty c i P.c hz hz', martingale_type_via_monotone_linear_growth.proj_map_smul, step_function_structure_matrix_step_filtration_foundations.map_commutes_with_group_action_martingale_evaluation_projection_properties]; rfl
include hz hz' in
theorem rhs_at_infinity_formula (hH : ∀ j, is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * p_adic_norm_formula P.mf_from_embedding_finsupp ^ 2 := by
  have hc : (p : ℝ≥0) • ((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z' = ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [inv_Q_smul_Q_smul f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (scaled_eq_scaled_H (f := f) hz hz'), finer_sum_scaling hH (f + i), hc, ← box_equivariant, norm_smul_nnreal, mul_pow]; rfl
end integral_data

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_scaled_to_x_teichmuller_eval_continuity_3 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ •
    trunc_id_of_bounded (p ^ (f + i) * (A + i)) ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • trunc_id_of_bounded (p ^ (f + i) * (A + i)) ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i) • x)) x
      ≤ ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ * √(lift_sum_formula (lattice_relation_data M)) + dist (x.is_rat_trunc ((A : ℝ≥0) + i)) x := by
    have hQ : (chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i) ≠ 0 := (chain_threshold_structure.q_positive _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [q_map_nat_eq_pow]
      push_cast
      ring
    rw [trunc_id_of_bounded, hR, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_3 hQ]
    set q := (chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i)
    set w := x.is_rat_trunc ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).quantize_step 1 0 one_pos) w ≤ q⁻¹ * √(lift_sum_formula (lattice_relation_data M)) := calc
      _ = dist (q⁻¹ • (q • w).quantize_step 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
        gcongr
        exact (step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_matrix_eq_4 : Tendsto (fun i : ℕ => ((((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [q_map_nat_eq_pow, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.is_rat_trunc ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (h_matrix_eq_4.mul_const √(lift_sum_formula (lattice_relation_data M))).add hc
def approx (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : integral_data p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).weight_inverse_exists,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := trunc_id_of_bounded (p ^ (f + i) * (c.R + i)) ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i) • z j a)
  int _ _ := trunc_satisfies_bound _ _
theorem approx_main_inequality (count : ∀ P : integral_data p M, ∑ j, p_adic_norm_formula (P.eval_fiber_at_infinity j) ^ 2 + ∑ a, ∑ b, p_adic_norm_formula (P.eval_linear_fiber_at_infinity a b) ^ 2 -
      p * (p_adic_norm_formula P.c.z ^ 2 + ∑ j, ∑ a, p_adic_norm_formula (P.z j a) ^ 2) ≤ p_adic_norm_formula P.mf_from_embedding_finsupp ^ 2)
    (hH : ∀ (P : integral_data p M) j, is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hle (i : ℕ) : lhs (((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z) (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [lhs_expansion_formula_teichmuller_eval_continuity_3 (P := approx f c z i) rfl, rhs_at_infinity_formula rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((chain_threshold_structure.main_conclusion_under_induction K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_scaled_to_x_teichmuller_eval_continuity_3 f c.R (z j a)
  rw [rhs_independent_of_s_teichmuller_eval_continuity_3 f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((continuous_lhs _).tendsto z).comp hw)
    (((continuous_rhs f c OnePoint.infty).tendsto z).comp hw) hle
end teichmuller_eval_continuity
end entropy_decomposition_determinant.probabilistic_independence_bounds
