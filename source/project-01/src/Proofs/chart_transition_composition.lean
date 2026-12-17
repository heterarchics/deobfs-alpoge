import Proofs.chart_compatibility_connection
import Proofs.smooth_lift_fderiv
import Proofs.contdiff_fderiv_smoothness
import Proofs.manifold_chain_rule

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace inductive_hypothesis
variable {n : ℕ} {Z X : compact_riemannian_manifold_data n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : refined_local_solution_data n Z.M} {c' d' : refined_local_solution_data n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : eventually_differentiable f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem eventually_differentiable_implies {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : eventually_differentiable f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem eventually_eq_composition_chart {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem chart_map_at_point (h : z ∈ c.source) : implies_loc ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem eval_polynomial_at (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem pair_chartAt (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.c_prime_is_valid z, X.c_prime_is_valid _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem bound_q_P (hc : z ∈ c.source) (hd : z ∈ d.source) : implies_loc ψ c c' =ᶠ[𝓝 (c z)] implies_loc ψ d c' ∘ (d ∘ c.symm) := by
  refine eventually_eq_composition_chart hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem block_count_with_ceil (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    implies_loc ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ implies_loc ψ c c' := by
  refine eventually_eq_composition_chart hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem toP_is_polar (C : extended_hypotheses_spectral_sl2_analytic_3) (hc : complex_differentiable_chart c) (h : z ∈ c.source) : commutes_with_I (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem non_degeneracy_transfer_matrix_transcendence (C : extended_hypotheses_spectral_sl2_analytic_3) (hc : complex_differentiable_chart c) (hd : complex_differentiable_chart d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (to_matrix (toP c (c z))).det = (to_matrix (toP d (d z))).det * (to_matrix (sqrt_eight_lambda_eta c d (c z))).det := by
  obtain ⟨a1, -, -, a_le_t_minus_invR_times_J_with_Q, -⟩ := C.D1 n Z
  obtain ⟨-, -, card_le_two_pow_threshold, -, -, poly_struct_invariance⟩ := a_le_t_minus_invR_times_J_with_Q c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(poly_struct_invariance hc hd).1, ?_⟩
  rw [card_le_two_pow_threshold, ((C.germ_at_zero n).1 _ (toP_is_polar C hd h2)).2.2.1, Matrix.det_mul]

theorem complex_diff_implies_smooth (C : extended_hypotheses_spectral_sl2_analytic_3) {f : E n → E n} {y : E n} (h : eventually_differentiable f y) :
    DifferentiableAt ℂ (fun y => (to_matrix (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact complex_smooth_fderiv_properties.integrated_counting_function ((C.e_two_arg_function _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem triple_span_set (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (implies_loc ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (implies_loc ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (implies_loc ψ c d') (c z) :=
    (hd'.comp (c z) (non_degeneracy_transfer_matrix_transcendence C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (bound_q_P h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (implies_loc ψ c d' (c z)) := by
    rw [chart_map_at_point h.2.2.1]; exact (non_degeneracy_transfer_matrix_transcendence C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (block_count_with_ceil hψ.1 h.2.2.1 p.2.2.2)

theorem c_prime_is_valid (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) : eventually_differentiable (implies_loc ψ c c') (c z) :=
  eventually_differentiable_implies h.2.2.1 ((eval_polynomial_at hψ.1 h).mono fun _ q => triple_span_set C hψ q)

theorem is_polar (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (z : Z.M) : commutes_with_I (ring_hom_prod_det_eq ψ z) := fun v => smooth_chain_rule_orientation.linear_map_preserves_reduction (triple_span_set C hψ (pair_chartAt ψ z)) v

theorem chart_map_fderiv_chain_rule (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (implies_loc ψ d d') (d z) ∘L sqrt_eight_lambda_eta c d (c z) = sqrt_eight_lambda_eta c' d' (c' (ψ z)) ∘L fderiv ℝ (implies_loc ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (implies_loc ψ d d') (fderiv ℝ (implies_loc ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((triple_span_set C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (sqrt_eight_lambda_eta c d (c z)) (c z) :=
    ((non_degeneracy_transfer_matrix_transcendence C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (bound_q_P h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (sqrt_eight_lambda_eta c' d' (c' (ψ z))) (implies_loc ψ c c' (c z)) := by
    rw [chart_map_at_point h.2.2.1]; exact ((non_degeneracy_transfer_matrix_transcendence C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (implies_loc ψ c c') (fderiv ℝ (implies_loc ψ c c') (c z)) (c z) := ((triple_span_set C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (block_count_with_ceil hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem toP_equals_transition_map (h : z ∈ c.source) : toP c (c z) = sqrt_eight_lambda_eta c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem F_b_relation (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) :
    ring_hom_prod_det_eq ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (implies_loc ψ c c') (c z) := by
  rw [toP_equals_transition_map h.2.2.1, toP_equals_transition_map h.2.2.2]
  exact chart_map_fderiv_chain_rule C hψ h (pair_chartAt ψ z)

def weighted_root_sum (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : refined_local_solution_data n Z.M) (c' : refined_local_solution_data n X.M) (y : E n) : ℂ :=
  (to_matrix (toP c' (implies_loc ψ c c' y))).det * F (c.symm y)

theorem pullback_density_weight_eval (h : z ∈ c.source) : weighted_root_sum ψ F c c' (c z) = (to_matrix (toP c' (c' (ψ z)))).det * F z := by
  unfold weighted_root_sum
  rw [chart_map_at_point h, c.left_inv h]

theorem pullback_density_weight_differentiable (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (weighted_root_sum ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (weighted_root_sum ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (non_degeneracy_transfer_matrix_transcendence C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : eventually_differentiable (d' ∘ c'.symm) (c' (ψ z)) := eventually_differentiable_implies h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (non_degeneracy_transfer_matrix_transcendence C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (to_matrix (fderiv ℝ (d' ∘ c'.symm) y)).det) (implies_loc ψ c c' (c z)) := by
    rw [chart_map_at_point h.2.2.1]; exact complex_diff_implies_smooth C h2
  refine (h1.mul (h3.comp (c z) (triple_span_set C hψ h))).congr_of_eventuallyEq (eventually_eq_composition_chart h.2.2.1 ?_)
  filter_upwards [eval_polynomial_at hψ.1 h, eval_polynomial_at hψ.1 p] with x q r
  show weighted_root_sum ψ F c c' (c x) = weighted_root_sum ψ F d d' (d (c.symm (c x))) * (to_matrix (sqrt_eight_lambda_eta c' d' (implies_loc ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, pullback_density_weight_eval q.2.2.1, pullback_density_weight_eval r.2.2.1, chart_map_at_point q.2.2.1, (non_degeneracy_transfer_matrix_transcendence C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem jacobian_determinant_identity_chart_transitions_and_pullback_densities (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) : (to_matrix (toP c (c z))).det * (F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det) =
    weighted_root_sum ψ F c c' (c z) * (to_matrix (fderiv ℝ (implies_loc ψ c c') (c z))).det := by
  have k : (to_matrix (ring_hom_prod_det_eq ψ z ∘L toP c (c z))).det = (to_matrix (toP c' (c' (ψ z)) ∘L fderiv ℝ (implies_loc ψ c c') (c z))).det := by
    rw [F_b_relation C hψ h]
  rw [((C.germ_at_zero n).1 _ (is_polar C hψ z)).2.2.1, ((C.germ_at_zero n).1 _ (toP_is_polar C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [pullback_density_weight_eval h.2.2.1]
  linear_combination F z * k

theorem top (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) :
    eventually_differentiable (pullback_scalar_scaled (fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det) c) (c z) := by
  refine eventually_differentiable_implies h.2.2.1 ((eval_polynomial_at hψ.1 h).mono fun x q => ?_)
  refine ((pullback_density_weight_differentiable C hψ q).mul (complex_diff_implies_smooth C (c_prime_is_valid C hψ q))).congr_of_eventuallyEq (eventually_eq_composition_chart q.2.2.1 ((eval_polynomial_at hψ.1 q).mono fun x' r => ?_))
  show (to_matrix (toP c (c x'))).det * (F (c.symm (c x')) * (to_matrix (ring_hom_prod_det_eq ψ (c.symm (c x')))).det) =
    weighted_root_sum ψ F c c' (c x') * (to_matrix (fderiv ℝ (implies_loc ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact jacobian_determinant_identity_chart_transitions_and_pullback_densities C hψ r

theorem identity_map_determinant_one : to_matrix (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [to_matrix, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem primrec_fst_of_tuple {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem matrix_content (C : extended_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.ring_hom_valuation_descend n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (pull_map X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : sq_matrix n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (pull_map X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := pull_map X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => weighted_root_sum ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := weighted_root_sum ψ F c c') (pullback_density_weight_differentiable C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖weighted_root_sum ψ F c c' (c x)‖ ^ 2 / (pull_map X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.germ_at_zero n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [eval_polynomial_at hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, height_plus_one_le_two_pow_bit⟩ := (C.germ_at_zero n).1 _ (toP_is_polar C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [pullback_density_weight_eval q.2.2.1, pull_map, c'.left_inv q.2.2.2, (height_plus_one_le_two_pow_bit _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : extended_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((to_matrix (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (implies_loc ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (continuous_linear_map c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, auxiliary_lie_divisor_coefficient_bound⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (to_matrix (toP c' (c' (ψ z)))).det * (to_matrix (continuous_linear_map c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.germ_at_zero n).1 _ l.1).2.2.1, i, identity_map_determinant_one, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (ring_hom_prod_det_eq ψ z) = G.Γ (fderiv ℝ (implies_loc ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, F_b_relation C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (ring_hom_prod_det_eq ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (implies_loc ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((to_matrix (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (implies_loc ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (continuous_linear_map c' (c' (ψ z))) G.top)))
  have sc : (to_matrix (toP c' (c' (ψ z)))).det * F z * (to_matrix (continuous_linear_map c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, clifford_module_structure.over, map_smul, k', (auxiliary_lie_divisor_coefficient_bound _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem finite_set_enumerable (C : extended_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) (hc : complex_differentiable_chart c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, connection_exists_locally ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.bundle_endomorphism_rep (G.prod_connection_maps l) c') (c' x) ∧
      G.b_evaluation (fun y => G.bundle_endomorphism_rep (G.prod_connection_maps l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, bound_on_bind_one_pow_height_bound_parameters, -⟩ := C.ring_hom_valuation_descend n V G X
  have sum_is_type_fn := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.bundle_endomorphism_rep (G.prod_connection_maps []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' sum_is_type_fn y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (threshold_at_least_one_diophantine_approximation.well_defined_ae G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [clifford_module_structure.b_evaluation, power_basis_from_adjoin]
  | cons ν l ih =>
    intro x hx
    obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, trivial_type_class, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, schanuel_constants ν c' W x := ⟨_, (C.complex_smooth_fderiv_properties n X c0 c' x h0.1 hc h0.2.1 hx).1 ν trivial_type_class h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.prod_connection_maps (ν :: l) = (fun x => G.a_component (ν x)) * G.prod_connection_maps l := funext fun x => by simp [clifford_module_structure.prod_connection_maps]
    have e : G.bundle_endomorphism_rep (G.prod_connection_maps (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.a_component (fderiv ℝ W y) * G.bundle_endomorphism_rep (G.prod_connection_maps l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' sum_is_type_fn y hy).1 _).2.2, ((bound_on_bind_one_pow_height_bound_parameters c' hc y hy).2.2.2.2.2.2.1 ν).1, (threshold_at_least_one_diophantine_approximation.well_defined_smooth_coefficients_and_intertwining G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.a_component (fderiv ℝ W y)) (c' x) := (threshold_at_least_one_diophantine_approximation.cont_diff_G_component_1 G).contDiffAt.comp _ (threshold_at_least_one_diophantine_approximation.fderiv_comp_T_n w)
    refine ⟨(s1.mul choice_I2_lower_bound).congr_of_eventuallyEq e,
      (threshold_at_least_one_diophantine_approximation.well_defined_ae G (f' := fun y => G.a_component (fderiv ℝ W y) (G.bundle_endomorphism_rep (G.prod_connection_maps l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.weighted_finsupp_sum_def n V G _ _ (primrec_fst_of_tuple G.top choice_I2_lower_bound)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [choice_alpha_exponential_bound, map_zero])

end inductive_hypothesis

theorem context_implies_transfer_property : extended_hypotheses_spectral_sl2_analytic_3 → transfer_property_spectral_sl2_analytic := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.c_prime_is_valid z, mem_chart_source _ z, inductive_hypothesis.top C hψ (inductive_hypothesis.pair_chartAt ψ z)⟩, inductive_hypothesis.is_polar C hψ,
    continuous_iff_continuousAt.2 fun z => inductive_hypothesis.matrix_content C G hψ (inductive_hypothesis.pair_chartAt ψ z), fun c c' z h => ⟨inductive_hypothesis.c_prime_is_valid C hψ h,
      inductive_hypothesis.eventually_differentiable_implies h.2.2.1 ((inductive_hypothesis.eval_polynomial_at hψ.1 h).mono fun x q => inductive_hypothesis.pullback_density_weight_differentiable C hψ q), inductive_hypothesis.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨inductive_hypothesis.primrec_fst_of_tuple G.top (inductive_hypothesis.finite_set_enumerable C G h.2.1 l hl x hx).1, (inductive_hypothesis.finite_set_enumerable C G h.2.1 l hl x hx).2⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
