import Proofs.manifold_chart_structure
import Proofs.operator_completion_tendsto

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory Polynomial
open UniformSpace hiding ball
open scoped ContDiff InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace analytic_diophantine_approximation
section loc
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem partial_deriv_sub {f g : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) (k : Fin n) : power_basis_from_adjoin k (fun z => f z - g z) y = power_basis_from_adjoin k f y - power_basis_from_adjoin k g y := by
  rw [power_basis_from_adjoin, power_basis_from_adjoin, power_basis_from_adjoin, fderiv_fun_sub p q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  module
theorem continuous_linear_map_commutes_with_partial_deriv (B : V →L[ℂ] V) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (k : Fin n) : B (power_basis_from_adjoin k f y) = 0 := by
  have e : ∀ v, B (fderiv ℝ f y v) = 0 := bounded_linear_map_fderiv_zero B p z
  rw [power_basis_from_adjoin, map_smul, map_add, map_smul, e, e, smul_zero, add_zero, smul_zero]
variable [FiniteDimensional ℂ V] {G : clifford_module_structure n V}
theorem eval_shift_hom (eta2_over_eta3_cubed : clifford_module_axioms) (k l : Fin n) (v : V) : G.b l (G.b' k v) + G.b' k (G.b l v) = if l = k then v else 0 := by
  have h := DFunLike.congr_fun ((eta2_over_eta3_cubed n V G).1 (conjugate_clm (eval_composed_with_w_is_zero l)) (Pi.single k 1)).2.1 v
  have e : (1 / 2 : ℂ) * (conjugate_clm (eval_composed_with_w_is_zero l) (Pi.single k 1 : E n) + I * conjugate_clm (eval_composed_with_w_is_zero l) (I • (Pi.single k 1 : E n))) = if l = k then 1 else 0 := by
    show (1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single k 1 : E n) l) + I * starRingEnd ℂ (I * (Pi.single k 1 : E n) l)) = _
    rw [Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I, mul_neg, I_mul_I]
      norm_num
    · rw [mul_zero, map_zero, mul_zero, add_zero, mul_zero]
  rw [e] at h
  refine h.trans ?_
  show (if l = k then (1 : ℂ) else 0) • v = _
  rw [ite_smul, one_smul, zero_smul]
theorem bprime_of_eq_partial_deriv (eta2_over_eta3_cubed : clifford_module_axioms) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, ∀ j, G.b' j (f x) = 0) (k : Fin n) : G.b' k (G.b_evaluation f y) = power_basis_from_adjoin k f y := by
  have e : ∀ l, G.b' k (G.b l (power_basis_from_adjoin l f y)) = if l = k then power_basis_from_adjoin l f y else 0 := fun l => by
    have := eval_shift_hom (G := G) eta2_over_eta3_cubed k l (power_basis_from_adjoin l f y)
    rwa [continuous_linear_map_commutes_with_partial_deriv (G.b' k) p (z.mono fun _ h => h k), map_zero, zero_add] at this
  rw [clifford_module_structure.b_evaluation, map_sum, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
variable {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z)
def complex_projection_composed_with_inclusion (x : Z.M) : K.S →ₗ[ℂ] V := LinearMap.proj (R := ℂ) (φ := fun _ => V) x ∘ₗ K.ι
def hermitian_ratio (c : refined_local_solution_data n Z.M) (y : E n) : K.S →ₗ[ℂ] V := (G.Γ (toP c y) : V →ₗ[ℂ] V) ∘ₗ complex_projection_composed_with_inclusion K (c.symm y)
variable (H : full_hypotheses)
include H
theorem H_det_one (s : K.S) : K.ι (K.P.N s) = (fun x => G.N (K.ι s x)) ∧ K.ι (K.P.h s) = fun x => G.h (K.ι s x) :=
  ⟨funext ((H.operator_lift_algebra n V G Z K).1 (fun _ => G.N) ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 _ List.mem_cons_self) s),
    funext ((H.operator_lift_algebra n V G Z K).1 (fun _ => G.h) ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) s)⟩
theorem sum_is_type_fn (s : K.S) {c : refined_local_solution_data n Z.M} (h : complex_differentiable_chart c) {y : E n} (m : y ∈ c.target) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c h).1 y m).1
theorem bprime_vanishes_on_shifted_rep (s : K.S) {c : refined_local_solution_data n Z.M} (h : complex_differentiable_chart c) {y : E n} (m : y ∈ c.target) (j : Fin n) : G.b' j (G.rep (K.ι (probability_x n 0 (K.P.N - K.P.h) s)) c y) = 0 := by
  obtain ⟨d1, -, d2, -⟩ := (H.ring_hom_valuation_descend n V G Z).2.1 c ((H.D1 n Z).1 c h).1 y m
  have d3 := ((H.ring_hom_valuation_descend n V G Z).2.2.1 c h y m).2.2.1
  have e : G.rep (K.ι (probability_x n 0 (K.P.N - K.P.h) s)) c y = probability_x n 0 (G.N - G.h) (G.rep (K.ι s) c y) := (intertwining_aeval_smooth_approximation_and_intertwining (hermitian_ratio K c y) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => by
    have a1 : G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) := by rw [(H_det_one K H s).1, (d1 fun _ => G.N).2.1 (K.ι s), d3]
    have a2 : G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by rw [(H_det_one K H s).2, (d1 fun _ => G.h).2.1 (K.ι s), d2]
    exact (map_sub (hermitian_ratio K c y) (K.P.N s) (K.P.h s)).trans (congrArg₂ (· - ·) a1 a2 :)) (Lagrange.basis (Finset.range (n + 1)) (pair_index_to_nat n) 0) s :)
  rw [e]
  refine ((H.derivation_commutator_bounds n V G).2.2.1 _).1 ?_ j
  have := ((H.A1 _ n (G.N - G.h)).2.2.1 (H.derivation_commutator_bounds n V G).1).1 0 0
  rw [if_pos rfl] at this
  exact (DFunLike.congr_fun this (G.rep (K.ι s) c y) :)
theorem shift (s : K.S) : K.P.d_minus (probability_x n 0 (K.P.N - K.P.h) s) = probability_x n 1 (K.P.N - K.P.h) (K.P.d_minus s) := by
  obtain ⟨-, -, -, -, -, -, -, -, period_matrix_col0, -, period_matrix_col1, -⟩ := H.symmetry_condition K.S K.P ((H.ideal_witness_finite_set_property n V G Z).2 K).1.1
  have g : is_nodal_root n (to_end (K.P.N - K.P.h)) := (aeval_toLinearMap_compat _ _).trans (LinearMap.ext fun s => K.inj (funext fun x => by
    have := intertwining_aeval_smooth_approximation_and_intertwining (complex_projection_composed_with_inclusion K x) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => (map_sub (complex_projection_composed_with_inclusion K x) (K.P.N s) (K.P.h s)).trans
      (congrArg₂ (· - ·) (congrFun (H_det_one K H s).1 x) (congrFun (H_det_one K H s).2 x) :)) (Lagrange.nodal (Finset.range (n + 1)) (pair_index_to_nat n)) s
    rw [show aeval (G.N - G.h) (Lagrange.nodal (Finset.range (n + 1)) (pair_index_to_nat n)) = 0 from (H.derivation_commutator_bounds n V G).1] at this
    exact this.trans (congrFun (map_zero K.ι) x).symm))
  have w : weight_data (to_end (K.P.N - K.P.h)) K.P.d_minus (-2) := by
    show (to_end K.P.N - to_end K.P.h) * K.P.d_minus - K.P.d_minus * (to_end K.P.N - to_end K.P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, show to_end K.P.N * K.P.d_minus - K.P.d_minus * to_end K.P.N = _ from period_matrix_col0, show to_end K.P.h * K.P.d_minus - K.P.d_minus * to_end K.P.h = _ from period_matrix_col1, ← sub_smul]
    exact congrArg (· • K.P.d_minus) (by norm_num : (-1 - 1 : ℂ) = -2)
  have := ((((H.A1 _ n _).2.2.1 g).2.2.2.2.2.2.1 _ w).2.1 0).symm
  rw [probability_x, probability_x, aeval_toLinearMap_compat, aeval_toLinearMap_compat] at this
  exact (DFunLike.congr_fun this s :)
theorem of_target {t : ℕ → K.S} {a : K.S} (h1 : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0)) (h2 : Tendsto (fun j => K.P.d_minus (t j) - a) atTop (𝓝 0))
    {c : refined_local_solution_data n Z.M} (h : complex_differentiable_chart c) (ty : ∀ j, ∀ y ∈ c.target, ∀ k, G.b' k (G.rep (K.ι (t j)) c y) = 0) {y₀ : E n} (m : y₀ ∈ c.target) {f : E n → V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.b_evaluation f y = G.rep (K.ι a) c y) :
    ∃ (U : Set (E n)) (F : E n → V), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ContDiffOn ℝ ∞ F U ∧ (∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U) ∧
      Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0) := by
  have ht : ∀ᶠ y in 𝓝 y₀, y ∈ c.target := c.open_target.mem_nhds m
  obtain ⟨r, poly_f, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and ht)
  obtain ⟨R, rfl⟩ : ∃ R, r = 3 * R := ⟨r / 3, by ring⟩
  have cross_ratio_field : 0 < R := by linarith
  have s2 : closedBall y₀ (2 * R) ⊆ ball y₀ (3 * R) := closedBall_subset_ball (by linarith)
  have s1 : ball y₀ R ⊆ closedBall y₀ (2 * R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨C, -, hC⟩ := (H.quadratic_form_bounds_and_norm_estimates n V G Z K).2.2.1 c _ ((H.D1 n Z).1 c h).1 (isCompact_closedBall y₀ (2 * R)) fun y u => (hr _ (s2 u)).2
  have mollified_bound : ∀ (s : K.S) (g : E n → V) (M : ℝ), (∀ y ∈ ball y₀ (2 * R), ‖g y‖ ≤ M * ‖G.rep (K.ι s) c y‖) → ∫ y in ball y₀ (2 * R), ‖g y‖ ^ 2 ≤ M ^ 2 * C * ‖s‖ ^ 2 := fun s g M l => by
    have co : ContinuousOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := fun y u => ((sum_is_type_fn K H s h (hr _ (s2 u)).2).continuousAt.norm.pow 2).continuousWithinAt
    have i : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := co.integrableOn_compact (isCompact_closedBall _ _)
    rw [mul_assoc]
    exact (mono measurableSet_ball (i.mono_set ball_subset_closedBall) l).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) ball_subset_closedBall.eventuallyLE).trans (hC s).1) (sq_nonneg M))
  have cd : ∀ j, ∀ y ∈ ball y₀ (3 * R), ContDiffAt ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - f y) y := fun j y u => (sum_is_type_fn K H _ h (hr _ u).2).sub (hr _ u).1.1
  obtain ⟨w, period_matrix_col0, period_matrix_col1, M, third_moment_residual⟩ := H.E7 n V y₀ R (fun j y => G.rep (K.ι (t j)) c y - f y) cross_ratio_field (fun j y u => (cd j y u).contDiffWithinAt)
    (fun ε e => ((sq_bound_via_sum h1 (1 ^ 2 * C)).eventually (eventually_le_nhds e)).mono fun p l => (mollified_bound (t p.1 - t p.2) _ 1 fun y _ => by
      rw [one_mul, sub_sub_sub_cancel_right]
      exact (congrArg norm (map_sub (hermitian_ratio K c y) (t p.1) (t p.2))).ge).trans l)
    fun k => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => mollified_bound (K.P.d_minus (t j) - a) _ ‖G.b' k‖ fun y u => by
      have u' := s2 (ball_subset_closedBall u)
      have p := (sum_is_type_fn K H (t j) h (hr _ u').2).differentiableAt (by simp)
      have q := (hr _ u').1.1.differentiableAt (by simp)
      have nb : ∀ᶠ x in 𝓝 y, x ∈ ball y₀ (3 * R) := isOpen_ball.mem_nhds u'
      rw [partial_deriv_sub p q, ← bprime_of_eq_partial_deriv H.field_torsion_bound p (nb.mono fun x v => ty j x (hr _ v).2), ← bprime_of_eq_partial_deriv H.field_torsion_bound q (nb.mono fun x v => (hr _ v).1.2.1), (hr _ u').1.2.2,
        ← ((H.operator_lift_algebra n V G Z K).2.2.2.2.2.2.2.2 c (t j) h y (hr _ u').2).1, ← map_sub]
      exact ((G.b' k).le_opNorm _).trans_eq (congrArg (‖G.b' k‖ * ‖·‖) (map_sub (hermitian_ratio K c y) (K.P.d_minus (t j)) a).symm)) (sq_bound_via_sum h2 _)
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have fourth_moment_residual : ContDiffOn ℝ ∞ w (ball y₀ R) := (H.e_two_arg_function (E n) V w _ isOpen_ball period_matrix_col0).restrict_scalars ℝ
  refine ⟨ball y₀ R, fun y => f y + w y, isOpen_ball, mem_ball_self cross_ratio_field, fun y u => (hr _ (s2 (s1 u))).2,
    ContDiffOn.add (fun y u => (hr _ (s2 (s1 u))).1.1.contDiffWithinAt) fourth_moment_residual, fun j => ?_, by simpa only [sub_sub] using period_matrix_col1⟩
  have co : ContinuousOn (fun y => G.rep (K.ι (t j)) c y - f y) (closedBall y₀ (2 * R)) := fun y u => (cd j y (s2 u)).continuousAt.continuousWithinAt
  simp only [← sub_sub]
  exact state_join_map (isCompact_closedBall _ _) isOpen_ball s1 co fourth_moment_residual.continuousOn third_moment_residual
theorem span_power {t : ℕ → K.S} {c : refined_local_solution_data n Z.M} (h : complex_differentiable_chart c) {U A : Set (E n)} {F : E n → V} {χ : E n → ℝ} (o : IsOpen U) (s1 : A ⊆ U) (s2 : U ⊆ c.target) (s_component_2 : compact_support_smooth A χ)
    (d : ContDiffOn ℝ ∞ F U) (i : ∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U)
    (l : Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0)) : ∃ (τ : ℕ → K.S) (s : K.S), Tendsto τ atTop (𝓝 s) ∧
      ∀ j x, K.ι (τ j) x = c.source.indicator (fun x => χ (c x)) x • K.ι (t j) x := by
  have sc := ((H.D1 n Z).1 c h).1
  have delta_commutes_with_frac_ring_poly_relation_properties_3 : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → compact_support_smooth A fun y => χ y • g y := fun g u =>
    (H.symmetric_maps_and_von_mangoldt_structure.2 n V A U g s_component_2.1 o s1 u).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ s_component_2
  have ex : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ∃ s, K.ι s = G.ext c fun y => χ y • g y := fun g u =>
    (K.range _).2 ((H.D2 n V G Z).2.2.2 c A _ sc (s1.trans s2) (delta_commutes_with_frac_ring_poly_relation_properties_3 g u)).1
  have index_encoding : ∀ j, ContDiffOn ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - F y) U := fun j => ContDiffOn.sub (fun y u => (sum_is_type_fn K H _ h (s2 u)).contDiffWithinAt) d
  obtain ⟨s, hs⟩ := ex F d
  choose τ hτ using fun j => ex _ (index_encoding j)
  obtain ⟨C, -, hC⟩ := (H.quadratic_form_bounds_and_norm_estimates n V G Z K).2.2.1 c A sc s_component_2.1 (s1.trans s2)
  have z : Tendsto τ atTop (𝓝 0) := squeeze_zero_norm (fun j => (hC (τ j)).2 _ (delta_commutes_with_frac_ring_poly_relation_properties_3 _ (index_encoding j)) (hτ j)) (step_indicator_diff_orthogonal_pair_lattice_steps s_component_2.1 o s1 s_component_2.2.1.continuous s_component_2.2.2 i l C)
  refine ⟨fun j => τ j + s, s, by simpa only [zero_add] using z.add_const s, fun j x => ?_⟩
  show K.ι (τ j + s) x = _
  rw [map_add, Pi.add_apply, hτ, hs, clifford_module_structure.ext, clifford_module_structure.ext]
  by_cases u : x ∈ c.source
  · rw [Set.indicator_of_mem u, Set.indicator_of_mem u, Set.indicator_of_mem u, ← map_add, ← smul_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
      ← (((H.D2 n V G Z).1 (K.ι (t j)) x).2 c sc u).1]
  · rw [Set.indicator_of_notMem u, Set.indicator_of_notMem u, Set.indicator_of_notMem u, add_zero, zero_smul]
end loc
end analytic_diophantine_approximation
open analytic_diophantine_approximation

theorem main_implication_from_models_and_conditions : full_hypotheses → analytic_extension_into_cone := fun H n V _ _ _ G Z K u a ⟨s, l1, sum_type_cardinality_bound⟩ e1 e2 hl => by
  have t1 : Tendsto (fun j => ((probability_x n 0 (K.P.N - K.P.h) (s j) : K.S) : Completion K.S)) atTop (𝓝 u) := transfer_ideal_transfer _ l1 e1
  have t2 : Tendsto (fun j => K.P.d_minus (probability_x n 0 (K.P.N - K.P.h) (s j))) atTop (𝓝 a) := by
    have := ((probability_x n 1 (K.P.N - K.P.h)).continuous.tendsto a).comp (tendsto_coe_completion sum_type_cardinality_bound)
    rw [e2] at this
    exact this.congr fun j => (shift K H (s j)).symm
  choose c f h m hf using hl
  choose U F o m' pointwise_subset_of_family_eq d i l using fun x => of_target K H (cauchy_difference_tendsto_zero t1) (tendsto_sub_nhds_zero_iff.2 t2) (h x) (fun j y v k => bprime_vanishes_on_shifted_rep K H (s j) (h x) v k) ((c x).map_source (m x)) (hf x)
  obtain ⟨r, x, A, χ, p, q⟩ := H.symmetric_maps_and_von_mangoldt_structure.1 n Z c U fun x => ⟨h x, m x, (o x).mem_nhds (m' x)⟩
  choose τ w z e using fun k => span_power K H (h (x k)) (χ := fun y => χ k y ^ 2) (o _) (q k) (pointwise_subset_of_family_eq _)
    ⟨(p.test k).1, (p.test k).2.1.pow 2, fun y v => (congrArg (· ^ 2) ((p.test k).2.2 y v)).trans (zero_pow two_ne_zero)⟩ (d _) (i _) (l _)
  have bound_on_bind_one_pow_height_bound_parameters : Tendsto (fun j => probability_x n 0 (K.P.N - K.P.h) (s j)) atTop (𝓝 (∑ k, w k)) := (tendsto_finsum z).congr fun j => K.inj (funext fun y => by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ => e k j y, ← Finset.sum_smul, p.sum y, one_smul])
  exact ⟨_, tendsto_nhds_unique (((Completion.continuous_coe K.S).tendsto _).comp bound_on_bind_one_pow_height_bound_parameters) t1, adjoint_tendsto_identity (H.symmetry_condition K.S K.P ((H.ideal_witness_finite_set_property n V G Z).2 K).1.1).1.adj bound_on_bind_one_pow_height_bound_parameters t2⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
