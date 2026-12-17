module

public import Proofs.jordan_block_gauss_sum
public import Proofs.val_preserving_map_projection
public import Proofs.admissible_valuation_limit
public import Proofs.onepoint_zmod_evaluation
import Proofs.orthogonal_pair_congruence

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace teichmuller_eval_continuity
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_eval_additive {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' (z v)) (s : OnePoint K) : inner_product_form (limit_of_frobenius_twists p N z s) n' = ∑ v ∈ N, inner_product_form (z v) n' := by
  have sum : ∑ v ∈ N, inner_product_form (z v) n + ∑ v ∈ N, inner_product_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v frame_derivative_formula => (hn.step_decomposition_iff _).1 (hk v frame_derivative_formula)
  linarith [sum_eval_le_agg_eval p N z s n, sum_eval_le_agg_eval p N z s n', hn.mirror_inner_product_nonpos (limit_of_frobenius_twists p N z s)]

theorem norm_sq_independent_of_basepoint {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p N z s ⊞₂ a • n') ^ 2 = norm_from_origin (limit_of_frobenius_twists p N z s' ⊞₂ a • n') ^ 2 := by
  rw [norm_add_sq_x, norm_add_sq_x, bregman_smul_right, bregman_smul_right, sum_eval_additive hn hk, sum_eval_additive hn hk,
    norm_independent_of_basepoint_probabilistic_independence_bounds_2 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem norm_sq_continuous_teichmuller_eval_continuity {X : Type*} [MetricSpace X] [normed_smul_metric_space X] : Continuous fun x : X => norm_from_origin x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem eval_map_continuous_in_z (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => limit_under_at_top_construction p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (satisfies_admissibility p N z').tree_dist_le_step_dist (satisfies_admissibility p N z)) ?_
  simpa using lim.tendsto z

theorem component_continuous_in_dual (s : OnePoint K) : Continuous fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.ef s :=
  (LipschitzWith.mk_one fun ξ η => transcendental_extension_transcendental_valuation_approximation_2.dist_le_of_map ξ η s).continuous

theorem twisted_component_continuous (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : Continuous fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.proj_map_2 f s c :=
  (LipschitzWith.mk_one fun ξ η => transcendental_extension_transcendental_valuation_approximation_2.proj_map_dist_nonexpanding ξ η f s c).continuous

theorem eval_at_point_continuous (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => limit_of_frobenius_twists p N z s := by
  simp only [← eval_at_point_probabilistic_independence_bounds]
  exact (component_continuous_in_dual s).comp (eval_map_continuous_in_z N)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem teichmuller_lift_continuous [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => lift_along_embedding p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]

def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, norm_from_origin (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j)) ^ 2 + ∑ a, ∑ b, norm_from_origin (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_linear_fiber_function z a b)) ^ 2 -
    p * (norm_from_origin z₀ ^ 2 + ∑ j, ∑ a, norm_from_origin (z j a) ^ 2)

def twisted_eval_teichmuller_eval_continuity (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_fiber_function (((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z) z j)).proj_map_2 f OnePoint.infty c

def rhs (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  norm_from_origin (limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p (twisted_eval_teichmuller_eval_continuity f c z)) s ⊞₂ (p : ℝ≥0) • ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z') ^ 2

theorem eval_slice_continuous (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j) :=
  (eval_map_continuous_in_z _).comp (teichmuller_lift_continuous fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem eval_pair_continuous (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_linear_fiber_function z a b) :=
  (eval_map_continuous_in_z _).comp (teichmuller_lift_continuous fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem lhs_continuous (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => norm_sq_continuous_teichmuller_eval_continuity.comp (eval_slice_continuous z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      norm_sq_continuous_teichmuller_eval_continuity.comp (eval_pair_continuous a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      norm_sq_continuous_teichmuller_eval_continuity.comp (continuous_apply_apply j a))))

theorem rhs_continuous_in_one_point (f : ℕ) (c : pair_with_step_bound M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p (twisted_eval_teichmuller_eval_continuity f c z)) s := (eval_at_point_continuous _ s).comp
    (teichmuller_lift_continuous fun j => (twisted_component_continuous f _ c).comp (eval_slice_continuous _ j))
  have box := infop_continuous.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z')))
  exact norm_sq_continuous_teichmuller_eval_continuity.comp box

theorem rhs_independent_of_s_teichmuller_eval_continuity_2 (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact norm_sq_independent_of_basepoint c.H_dominates_image (fun v _ => transcendental_extension_transcendental_valuation_approximation_2.proj_map_integrality _ f _ c) _ s s'

section step_function_is_staircase
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) (e : ℕ)
include hy

theorem scaled_rhs_eval_eq_smul (s : OnePoint K) : limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ • y t) s =
    ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ • evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R (punctured_nhdb_image_power p e s) := by
  have hQ : (chain_threshold_structure.iterated_frobenius K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((chain_threshold_structure.iterated_frobenius K p).q_positive e).ne'
  have fr := agg_scaled_by_prime_power_zmod p (lift_along_embedding p fun t => ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, lift_along_embedding, smul_inv_smul₀ ne] at fr
  rw [← eq_of_bounded_valuation p _ (lift_along_embedding p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem scaled_eq_smul : limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ • y t) =
    ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ • (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).mk_step_function_data.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) e :=
  transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => by rw [eval_at_point_probabilistic_independence_bounds, scaled_rhs_eval_eq_smul hy, transcendental_extension_transcendental_valuation_approximation_2.scalar_multiplication_commutes_with_evaluation]; rfl

theorem scaled_eq_scalar_product : norm_from_origin (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_along_embedding p fun t => ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ • y t)) =
    ((chain_threshold_structure.iterated_frobenius K p).Q e)⁻¹ * norm_from_origin (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R OnePoint.infty) := by
  rw [invariant_under_point p _ _ OnePoint.infty, scaled_rhs_eval_eq_smul hy, norm_smul_normed_cone_structure]
  rfl
end step_function_is_staircase

omit [Algebra (ZMod p) K] in
theorem xi_shift_invariance_teichmuller_eval_continuity_2 {Λ : chain_threshold_structure K} (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (i : ℕ) (c' : pair_with_step_bound M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.proj_map_2 (f + i) s c' = ξ.proj_map_2 f s c := by
  induction i generalizing c' with
  | zero => exact ξ.proj_map_z_equiv_invariance f s c c' 0 (by simpa [chain_threshold_structure.Q] using hz) (by simpa [chain_threshold_structure.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, chain_threshold_structure.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.proj_map_q_step_invariance (f + i)]
    refine ξ.proj_map_z_equiv_invariance _ s _ c' 0 ?_ ?_
    · simpa [pair_with_step_bound.smul, step] using hz
    · simpa [pair_with_step_bound.smul, step] using hz'

section integral_data
variable {f i : ℕ} {c : pair_with_step_bound M} {P : integral_data p M} (hz : P.c.z = (chain_threshold_structure.iterated_frobenius K p).Q i • c.z)
  (hz' : P.c.z' = (chain_threshold_structure.iterated_frobenius K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem inv_q_smul_smul (f i : ℕ) (x : M.F) :
    ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • x = ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ • (chain_threshold_structure.iterated_frobenius K p).Q i • x := by
  rw [smul_smul, show (chain_threshold_structure.iterated_frobenius K p).Q (f + i) = (chain_threshold_structure.iterated_frobenius K p).Q f * (chain_threshold_structure.iterated_frobenius K p).Q i by
    simp [chain_threshold_structure.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((chain_threshold_structure.iterated_frobenius K p).q_positive i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem scaled_eq_teichmuller_eval_continuity_2 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    lift_fiber_function (t • z₀) (fun j a => t • z j a) j = lift_along_embedding p fun u => t • u.elim z₀ (z j) :=
  congrArg (lift_along_embedding p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem scaled_eq_teichmuller_eval_continuity_3 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    lift_linear_fiber_function (fun j a => t • z j a) a b = lift_along_embedding p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (lift_along_embedding p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem elim_bound_by_R (P : integral_data p M) (j t : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem lhs_expansion_formula_teichmuller_eval_continuity_2 : lhs (((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z) (fun j a => ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ • P.z j a) =
    (((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, norm_from_origin (P.eval_fiber_at_infinity j) ^ 2 + ∑ a, ∑ b, norm_from_origin (P.eval_linear_fiber_at_infinity a b) ^ 2 -
      p * (norm_from_origin P.c.z ^ 2 + ∑ j, ∑ a, norm_from_origin (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (norm_from_origin <| limit_under_at_top_construction p (one_point_embedding_finset p K) ·) (scaled_eq_teichmuller_eval_continuity_2 _ P.c.z P.z j)).trans
    (scaled_eq_scalar_product (elim_bound_by_R P j) (f + i))
  have off := fun a b => (congrArg (norm_from_origin <| limit_under_at_top_construction p (one_point_embedding_finset p K) ·) (scaled_eq_teichmuller_eval_continuity_3 _ P.z a b)).trans
    (scaled_eq_scalar_product (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [inv_q_smul_smul f i, ← hz, lhs]
  simp only [star, off, norm_smul_normed_cone_structure, mul_pow, ← Finset.mul_sum, integral_data.eval_fiber_at_infinity, integral_data.eval_linear_fiber_at_infinity]
  simp only [lift_fiber_function, lift_linear_fiber_function, NNReal.coe_inv]
  ring

include hz hz' in
theorem scaled_eq_smul_H (j : OnePoint (ZMod p)) : twisted_eval_teichmuller_eval_continuity f c (fun j a => ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ • P.z j a) j =
    ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ • P.H j := by
  rw [twisted_eval_teichmuller_eval_continuity, inv_q_smul_smul f i, ← hz, scaled_eq_teichmuller_eval_continuity_2, scaled_eq_smul (elim_bound_by_R P j), transcendental_extension_transcendental_valuation_approximation_2.proj_map_smul,
    ← xi_shift_invariance_teichmuller_eval_continuity_2 _ f _ c i P.c hz hz', step_function_structure_matrix_step_filtration_foundations.proj_map_bounded_element]
  rfl

include hz hz' in
theorem rhs_infty_eq_norm_sq (hH : ∀ j, is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * norm_from_origin P.V_sum ^ 2 := by
  rw [rhs, funext (scaled_eq_smul_H hz hz'), scaled_rhs_eval_eq_smul hH, inv_q_smul_smul f i, ← hz', smul_comm, ← smul_sup_x, norm_smul_normed_cone_structure, mul_pow]
  rfl
end integral_data

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_scaled_to_x_teichmuller_eval_continuity_2 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ •
    step_function_truncate (p ^ (f + i) * (A + i)) ((chain_threshold_structure.iterated_frobenius K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.is_unit_dilation (A + i : ℕ))) atTop (𝓝 0) :=
    (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have digit_weight : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.top_val) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.top_val
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using digit_weight.add clip))
  have ne := ((chain_threshold_structure.iterated_frobenius K p).q_positive (f + i)).ne'
  have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos ((chain_threshold_structure.iterated_frobenius K p).Q (f + i) • x.is_unit_dilation (A + i : ℕ))
  refine (dist_triangle _ (x.is_unit_dilation (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [step_function_truncate, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (chain_threshold_structure.iterated_frobenius K p).Q (f + i) from rfl, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_2 ne,
    ← inv_smul_smul₀ ne (x.is_unit_dilation (A + i : ℕ)), normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, inv_smul_smul₀ ne, dist_comm]
  simp only [chain_threshold_structure.Q, chain_threshold_structure.iterated_frobenius, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

def approx (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : integral_data p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).H_dominates_image,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := step_function_truncate (p ^ (f + i) * (c.R + i)) ((chain_threshold_structure.iterated_frobenius K p).Q (f + i) • z j a)
  int _ _ := exists_bounded_of_nat _ _

theorem lhs_le_rhs_main (count : ∀ P : integral_data p M, ∑ j, norm_from_origin (P.eval_fiber_at_infinity j) ^ 2 + ∑ a, ∑ b, norm_from_origin (P.eval_linear_fiber_at_infinity a b) ^ 2 -
      p * (norm_from_origin P.c.z ^ 2 + ∑ j, ∑ a, norm_from_origin (P.z j a) ^ 2) ≤ norm_from_origin P.V_sum ^ 2)
    (hH : ∀ (P : integral_data p M) j, is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have lim : Tendsto (fun i j a => ((chain_threshold_structure.iterated_frobenius K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_scaled_to_x_teichmuller_eval_continuity_2 f c.R (z j a)
  rw [rhs_independent_of_s_teichmuller_eval_continuity_2 f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((lhs_continuous _).tendsto z).comp lim)
    (((rhs_continuous_in_one_point f c _).tendsto z).comp lim) fun i => ?_
  refine ((lhs_expansion_formula_teichmuller_eval_continuity_2 (P := approx f c z i) rfl).trans_le ?_).trans_eq (rhs_infty_eq_norm_sq rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end teichmuller_eval_continuity
end entropy_decomposition_determinant.probabilistic_independence_bounds
