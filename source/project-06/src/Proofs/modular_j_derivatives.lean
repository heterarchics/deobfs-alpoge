module

public import Proofs.quadratic_relation_sl2z
public import Proofs.modular_construction_holds

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace modular_forms_core.B
noncomputable section

theorem analytic_iterated_derivative_formula {H : ℂ → ℂ} {z₀ : ℂ} (hH : AnalyticAt ℂ H z₀) (μ : ℕ) : ∀ (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ),
    (∀ ν, F (ν + 1) =ᶠ[𝓝 z₀] fun z => H z * deriv (F ν) z) → AnalyticAt ℂ G z₀ →
    (F 0 =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ μ * G z) →
    F μ z₀ = μ.factorial * (H z₀ ^ μ * G z₀) ∧ ∀ ν < μ, F ν z₀ = 0 := by
  induction μ with
  | zero => exact fun F G _ _ e => ⟨by simpa using e.self_of_nhds, by simp⟩
  | succ μ ih =>
    intro F G h hG e
    have hG' := hG.deriv
    obtain ⟨a, b⟩ := ih (fun ν => F (ν + 1)) (fun z => H z * ((μ + 1) * G z + (z - z₀) * deriv G z))
      (fun ν => h _) (by fun_prop) (by
        filter_upwards [h 0, e.deriv, hG.eventually_analyticAt] with z a b c
        rw [a, b, ((((hasDerivAt_id' z).sub_const z₀).fun_pow (μ + 1)).fun_mul
          c.differentiableAt.hasDerivAt).deriv]
        simp only [Nat.add_sub_cancel]
        push_cast; ring)
    refine ⟨by rw [a, Nat.factorial_succ]; push_cast; ring, ?_⟩
    rintro (_ | ν) l
    · simpa using e.self_of_nhds
    · exact b ν (by omega)

variable {p A : ℕ} {f : ℍ → ℂ} {τ : ℍ}

def modular_j_invariant_p_integrality_derivatives (τ : ℍ) : ℂ := E₄ τ * E₆ τ * (discriminant τ)⁻¹
def normalized_j_derivative_factor (p : ℕ) (τ : ℍ) : ℂ := p * (2 * π * Complex.I)⁻¹ * modular_j_invariant_p_integrality_derivatives τ
def weighted_j_derivative (p : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ := normalized_j_derivative_factor p τ * deriv (fun z => f (ofComplex z)) τ
def j_invariant_shifted_product (τ : ℍ) : ℂ := modular_j_invariant_ratio τ * (modular_j_invariant_ratio τ - 1728)
def base_parameter_b {R : Type} [CommRing R] (c : ℕ → ℤ) (A : ℕ) (β : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), ((i : R) - A) * β i * c (n - i)

theorem mdiff_implies_analytic (h : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

theorem integer_coefficient_representation_of_j_invariant (hp : 0 < p) : ∃ c : ℕ → ℤ, qparam_expansion_property p p modular_j_invariant_p_integrality_derivatives fun n => c n := by
  obtain ⟨a, ha⟩ := e4_has_integer_power_series p hp
  obtain ⟨b, hb⟩ := e6_has_integer_power_series p hp
  obtain ⟨d, -, hd⟩ := exists_integral_power_series_for_discriminant_inverse p hp
  have := (ha.mul hp hb).mul hp hd
  rw [← map_mul, ← map_mul] at this
  refine ⟨fun n => PowerSeries.coeff n (a * b * d), ?_, fun τ => by
    simpa only [PowerSeries.coeff_map, eq_intCast, zero_add, modular_j_invariant_p_integrality_derivatives] using this τ⟩
  have h4 := UpperHalfPlane.mdifferentiable_iff.1 E₄.holo'
  have reduction_coordinate_height_dichotomy := UpperHalfPlane.mdifferentiable_iff.1 E₆.holo'
  refine UpperHalfPlane.mdifferentiable_iff.2 ((h4.mul reduction_coordinate_height_dichotomy).mul (DifferentiableOn.inv
    ((((h4.pow 3).sub (reduction_coordinate_height_dichotomy.pow 2)).div_const 1728).congr fun z _ => ?_) fun z _ => discriminant_ne_zero _))
  exact discriminant_eq_E₄_cube_sub_E₆_sq _

theorem j_invariant_is_mdiff : MDiff modular_j_invariant_p_integrality_derivatives := (integer_coefficient_representation_of_j_invariant one_pos).elim fun _ h => h.1

theorem derivative_of_theta_times_j_invariant (p : ℕ) (τ : ℍ) : normalized_j_derivative_factor p τ * deriv (fun z => modular_j_invariant_ratio (ofComplex z)) τ = -p * j_invariant_shifted_product τ := by
  have := Complex.two_pi_I_ne_zero
  have := discriminant_ne_zero τ
  rw [(derivative_of_j_invariant τ).deriv, j_invariant_shifted_product, j_invariant_minus_1728_formula_valuation_height_bounds_5_2, modular_j_invariant_ratio, normalized_j_derivative_factor, modular_j_invariant_p_integrality_derivatives]
  generalize 2 * π * Complex.I = w at *
  field_simp

theorem vanishing_of_at_zero_of (h : j_invariant_shifted_product τ = 0) : modular_j_invariant_p_integrality_derivatives τ = 0 := by
  have := discriminant_ne_zero τ
  rw [j_invariant_shifted_product, j_invariant_minus_1728_formula_valuation_height_bounds_5_2, modular_j_invariant_ratio] at h
  simpa [modular_j_invariant_p_integrality_derivatives, this] using h

theorem p_deriv_preserves_congruence (hp : 0 < p) {b : ℕ → ℂ} (hb : qparam_expansion_property p A f b) :
    qparam_expansion_property p A (fun τ => p * (2 * π * Complex.I)⁻¹ * deriv (fun z => f (ofComplex z)) τ)
      fun k => ((k : ℂ) - A) * b k := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · refine UpperHalfPlane.mdifferentiable_iff.2 ((((UpperHalfPlane.mdifferentiable_iff.1 hb.1).deriv
      isOpen_upperHalfPlaneSet).const_mul (p * (2 * π * Complex.I)⁻¹)).congr fun z hz => ?_)
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    rfl
  intro τ
  set F : ℂ → ℂ := fun z => f (ofComplex z) with hf
  have hq : ∀ (k : ℕ) (z : ℂ), HasDerivAt (fun w => qParam p w ^ k)
      (2 * π * Complex.I * k / p * qParam p z ^ k) z := fun k z => by
    have e : ∀ w : ℂ, qParam p w ^ k = Complex.exp (2 * π * Complex.I * k / p * w) := fun w => by
      rw [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * π * Complex.I * k / p)).cexp
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hτ' : (τ' : ℂ).im = τ.im / 2 := by simp [τ']
  have h1 := Complex.hasSum_deriv_of_summable_norm (F := fun k w => b k * qParam p w ^ k)
    (hb.2 τ').summable.norm
    (fun k w _ => ((hq k w).const_mul (b k)).differentiableAt.differentiableWithinAt)
    (isOpen_lt (continuous_const (y := τ.im / 2)) Complex.continuous_im)
    (fun k w hw => by
      simp only [norm_mul, norm_pow, norm_qParam, hτ']
      have hw' : τ.im / 2 < w.im := hw
      gcongr _ * Real.exp (?_ / _) ^ k
      nlinarith [Real.pi_pos]) (z := τ) (half_lt_self τ.im_pos)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun w => ∑' k, b k * qParam p w ^ k) =ᶠ[𝓝 (τ : ℂ)] fun w => qParam p w ^ A * F w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simpa only [hf, ofComplex_apply_of_im_pos hz] using (hb.2 ⟨z, hz⟩).tsum_eq
  rw [homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq, ((hq A τ).fun_mul (mdiff_implies_analytic hb.1 τ).differentiableAt.hasDerivAt).deriv] at h1
  simp only [((hq _ (τ : ℂ)).const_mul _).deriv] at h1
  have hπ := Complex.two_pi_I_ne_zero
  generalize 2 * π * Complex.I = w at *
  convert (h1.mul_left (p * w⁻¹)).sub ((hb.2 τ).mul_left (A : ℂ)) using 1
  · funext k
    field_simp
  · simp only [← hf, ofComplex_apply]
    field_simp
    ring

theorem shift_congruence_parameter (hp : 0 < p) {c : ℕ → ℤ} (hc : qparam_expansion_property p p modular_j_invariant_p_integrality_derivatives fun n => c n) {b : ℕ → ℂ}
    (hb : qparam_expansion_property p A f b) : qparam_expansion_property p (A + p) (weighted_j_derivative p f) (base_parameter_b c A b) := by
  have : NeZero p := ⟨hp.ne'⟩
  have := (p_deriv_preserves_congruence hp hb).mul hc
  rwa [show (_ * modular_j_invariant_p_integrality_derivatives : ℍ → ℂ) = weighted_j_derivative p f from funext fun τ => mul_right_comm _ _ _] at this

theorem operator_preserves_mdiff (h : MDiff f) : MDiff (weighted_j_derivative p f) := by
  refine UpperHalfPlane.mdifferentiable_iff.2 ((((UpperHalfPlane.mdifferentiable_iff.1 j_invariant_is_mdiff).const_mul
    (p * (2 * π * Complex.I)⁻¹)).mul ((UpperHalfPlane.mdifferentiable_iff.1 h).deriv
      isOpen_upperHalfPlaneSet)).congr fun z hz => ?_)
  simp only [Function.comp_apply, Pi.mul_apply, weighted_j_derivative, normalized_j_derivative_factor, ofComplex_apply_of_im_pos hz]
  rfl

theorem iterate_operator_preserves_mdiff (h : MDiff f) (ν : ℕ) : MDiff ((weighted_j_derivative p)^[ν] f) := by
  induction ν with
  | zero => exact h
  | succ ν ih => rw [Function.iterate_succ_apply']; exact operator_preserves_mdiff ih

theorem sl2_action_formula_and_cocycle (g : SL(2, ℤ)) (τ : ℍ) : ((g 1 0 : ℂ) * τ + g 1 1 ≠ 0 ∧
    ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1)) ∧ perm_preserves_agreement_sets g.1 τ (g • τ) := by
  have e : ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := by
    simpa using coe_specialLinearGroup_apply g τ
  have d : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := fun z => (g • τ).ne_zero (by rw [e, z, div_zero])
  exact ⟨⟨d, e⟩, by simp, by rw [e, mul_div_cancel₀ _ d]⟩

theorem chain_rule_sl2_action (g : SL(2, ℤ)) (τ : ℍ) : ∃ d : ℂ, ∀ f : ℍ → ℂ,
    DifferentiableAt ℂ (fun z => f (ofComplex z)) (g • τ : ℍ) →
    deriv (fun z => f (g • ofComplex z)) τ = deriv (fun z => f (ofComplex z)) (g • τ : ℍ) * d := by
  have a := (((hasDerivAt_id' (τ : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).fun_div
    (((hasDerivAt_id' (τ : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)) (sl2_action_formula_and_cocycle g τ).1.1
  refine ⟨_, fun f h => Eq.trans (EventuallyEq.deriv_eq ?_)
    (h.hasDerivAt.comp_of_eq (τ : ℂ) a (sl2_action_formula_and_cocycle g τ).1.2).deriv⟩
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  rw [ofComplex_apply_of_im_pos hz, ← ofComplex_apply (g • (⟨z, hz⟩ : ℍ)), (sl2_action_formula_and_cocycle g _).1.2]
  rfl

theorem sl2_invariant (g : SL(2, ℤ)) (τ : ℍ) : j_invariant_shifted_product (g • τ) = j_invariant_shifted_product τ := by simp only [j_invariant_shifted_product, j_invariant_sl2z_invariance_valuation_height_bounds_5_2]

theorem operator_commutes_with_sl2_action (hp : 0 < p) (h : MDiff f) (g : SL(2, ℤ)) :
    weighted_j_derivative p (fun τ => f (g • τ)) = fun τ => weighted_j_derivative p f (g • τ) := by
  funext τ
  obtain ⟨d, hd⟩ := chain_rule_sl2_action g τ
  have a := hd modular_j_invariant_ratio (derivative_of_j_invariant _).differentiableAt
  simp only [j_invariant_sl2z_invariance_valuation_height_bounds_5_2] at a
  have b := derivative_of_theta_times_j_invariant p τ
  have c := derivative_of_theta_times_j_invariant p (g • τ)
  rw [weighted_j_derivative, weighted_j_derivative, hd f (mdiff_implies_analytic h _).differentiableAt, mul_left_comm, mul_comm]
  congr 1
  by_cases z : j_invariant_shifted_product τ = 0
  · rw [normalized_j_derivative_factor, normalized_j_derivative_factor, vanishing_of_at_zero_of z, vanishing_of_at_zero_of ((sl2_invariant g τ).trans z), mul_zero, zero_mul]
  · rw [sl2_invariant] at c
    refine mul_right_cancel₀ (right_ne_zero_of_mul (c ▸ mul_ne_zero (by simpa using hp.ne') z)) ?_
    rw [c, ← b, a]; ring

theorem iterate_operator_commutes_with_sl2 (hp : 0 < p) (h : MDiff f) (g : SL(2, ℤ)) (ν : ℕ) :
    (weighted_j_derivative p)^[ν] (fun τ => f (g • τ)) = fun τ => (weighted_j_derivative p)^[ν] f (g • τ) := by
  induction ν with
  | zero => rfl
  | succ ν ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, operator_commutes_with_sl2_action hp (iterate_operator_preserves_mdiff h ν)]

theorem iterate_operator_linear {κ : Type} [Fintype κ] (c : κ → ℂ) {b : κ → ℍ → ℂ} (h : ∀ k, MDiff (b k)) (ν : ℕ) :
    (weighted_j_derivative p)^[ν] (fun τ => ∑ k, c k * b k τ) = fun τ => ∑ k, c k * (weighted_j_derivative p)^[ν] (b k) τ := by
  induction ν with
  | zero => rfl
  | succ ν ih =>
    funext τ
    simp only [Function.iterate_succ_apply', ih]
    rw [weighted_j_derivative, deriv_fun_sum fun k _ => (mdiff_implies_analytic (iterate_operator_preserves_mdiff (h k) ν) τ).differentiableAt.const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [deriv_const_mul_field, mul_left_comm, weighted_j_derivative]

theorem iterate_operator_scalar_mul (c : ℂ) (h : MDiff f) (ν : ℕ) :
    (weighted_j_derivative p)^[ν] (fun τ => c * f τ) = fun τ => c * (weighted_j_derivative p)^[ν] f τ := by
  simpa using iterate_operator_linear (p := p) (κ := Unit) (fun _ => c) (fun _ => h) ν

theorem vanishing_order_and_iterate_formula (p : ℕ) (h : MDiff f) {μ : ℕ} (o : analytic_order f τ = μ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G τ ∧ G τ ≠ 0 ∧
    ((fun z => f (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)] fun z => (z - τ) ^ μ * G z) ∧
    (weighted_j_derivative p)^[μ] f τ = μ.factorial * (normalized_j_derivative_factor p τ ^ μ * G τ) ∧ ∀ ν < μ, (weighted_j_derivative p)^[ν] f τ = 0 := by
  obtain ⟨G, a, b, c⟩ := (mdiff_implies_analytic h τ).analyticOrderAt_eq_natCast.1 o
  refine ⟨G, a, b, c, ?_⟩
  have := analytic_iterated_derivative_formula (H := fun z => normalized_j_derivative_factor p (ofComplex z)) (analyticAt_const.mul (mdiff_implies_analytic j_invariant_is_mdiff τ)) μ
    (fun ν z => (weighted_j_derivative p)^[ν] f (ofComplex z)) G (fun ν => by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      rw [Function.iterate_succ_apply', weighted_j_derivative, ofComplex_apply_of_im_pos hz]) a c
  simpa only [ofComplex_apply] using this

theorem iterate_formula_via_limit (hp : 0 < p) (h : MDiff f) {μ : ℕ} (o : analytic_order f τ = μ) (j : j_invariant_shifted_product τ ≠ 0) : ∃ ρ : ℂ, ρ ≠ 0 ∧
    Tendsto (fun t => f t / (modular_j_invariant_ratio t - modular_j_invariant_ratio τ) ^ μ) (𝓝[≠] τ) (𝓝 ρ) ∧
    (weighted_j_derivative p)^[μ] f τ = μ.factorial * ((-p) ^ μ * (ρ * j_invariant_shifted_product τ ^ μ)) := by
  obtain ⟨G, a, b, c, d, -⟩ := vanishing_order_and_iterate_formula p h o
  have e := derivative_of_theta_times_j_invariant p τ
  have n := right_ne_zero_of_mul (e ▸ mul_ne_zero (by simpa using hp.ne') j)
  have t : Tendsto ((↑) : ℍ → ℂ) (𝓝[≠] τ) (𝓝[≠] τ) :=
    continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun z hz q => hz (UpperHalfPlane.ext q)
  have s := hasDerivAt_iff_tendsto_slope.1 (derivative_of_j_invariant τ).differentiableAt.hasDerivAt
  refine ⟨_, div_ne_zero b (pow_ne_zero μ n), (((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
    (s.pow μ) (pow_ne_zero μ n)).comp t).congr' ?_, ?_⟩
  · filter_upwards [t.eventually (c.filter_mono nhdsWithin_le_nhds)] with z hz
    simp only [ofComplex_apply] at hz
    simp only [Function.comp, Pi.div_apply, slope_def_field, ofComplex_apply, hz, div_pow, div_div_eq_mul_div,
      mul_comm]
  · rw [d, mul_left_comm ((-p : ℂ) ^ μ), ← mul_pow, ← e, mul_pow]
    field_simp

theorem discriminant_inverse_norm_bound (τ : ℍ) (h : 1 / 2 ≤ τ.im) : ‖(discriminant τ)⁻¹‖ ≤ 4 * exp (2 * π * τ.im) := by
  rw [norm_inv]
  refine (inv_anti₀ (by positivity) (discriminant_norm_lower_bound_valuation_height_bounds_5_2 τ h)).trans (le_of_eq ?_)
  rw [neg_mul, neg_mul, exp_neg]; field_simp

theorem iterated_derivative_log_bound (hp : 0 < p) (h : MDiff f) (fd : τ ∈ ModularGroup.fd) {μ μ' : ℕ} (o : analytic_order f τ = μ') (j : j_invariant_shifted_product τ ≠ 0)
    {ξ : ℂ} (e : (weighted_j_derivative p)^[μ] f τ = μ.factorial * ξ) (h_k_witness : ξ ≠ 0) (z : ∀ ν < μ, (weighted_j_derivative p)^[ν] f τ = 0) {K l : ℝ}
    (K0 : 0 ≤ K) (s : ∀ t, log ‖f t‖ ≤ K * (log⁺ ‖modular_j_invariant_ratio t‖ + l)) :
    log ‖ξ‖ ≤ μ * (log p + 10 ^ 5 + log⁺ ‖modular_j_invariant_ratio τ‖) + K * (log⁺ ‖modular_j_invariant_ratio τ‖ + 110000 + l) := by
  obtain ⟨G, a, b, c, d, d'⟩ := vanishing_order_and_iterate_formula p h o
  have pair_zero_eq_encode_decode_state : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have n := left_ne_zero_of_mul (derivative_of_theta_times_j_invariant p τ ▸ mul_ne_zero (by simpa using hp.ne') j)
  obtain rfl : μ = μ' := le_antisymm (not_lt.1 fun l => mul_ne_zero (pair_zero_eq_encode_decode_state _) (mul_ne_zero (pow_ne_zero _ n) b)
    (d.symm.trans (z _ l))) (not_lt.1 fun l => mul_ne_zero (pair_zero_eq_encode_decode_state _) h_k_witness (e.symm.trans (d' _ l)))
  obtain rfl := mul_left_cancel₀ (pair_zero_eq_encode_decode_state _) (e.symm.trans d)
  have pi := pi_lt_four
  have pi' := pi_gt_three
  have i : 3 / 4 ≤ τ.im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd fd
    nlinarith [τ.im_pos]
  have case_bound := (abs_le.1 (j_invariant_six_properties_conjunction.2.2.1 τ fd)).1
  have interleaved_element_construction : ∀ w ∈ Metric.closedBall (τ : ℂ) (1 / 4), 1 / 2 ≤ w.im ∧ w.im ≤ τ.im + 1 / 4 := fun w hw => by
    have := abs_le.1 ((Complex.abs_im_le_norm (w - τ)).trans (mem_closedBall_iff_norm.1 hw))
    rw [Complex.sub_im, coe_im] at this
    constructor <;> linarith
  have c1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => f (ofComplex z))
    (c := τ) (R := 1 / 4) (C := exp (K * (log⁺ ‖modular_j_invariant_ratio τ‖ + 110000 + l))) μ (by norm_num)
    (DifferentiableOn.diffContOnCl_ball (UpperHalfPlane.mdifferentiable_iff.1 h) fun w hw =>
      lt_of_lt_of_le (by norm_num) (interleaved_element_construction w hw).1) fun w hw => by
      obtain ⟨period_matrix_col0, between_points_inequality⟩ := interleaved_element_construction w (Metric.sphere_subset_closedBall hw)
      rw [ofComplex_apply_of_im_pos (show 0 < w.im by linarith)]
      generalize boolean_component_weight : (⟨w, _⟩ : ℍ) = v
      rw [show w.im = v.im by rw [← boolean_component_weight]; rfl] at period_matrix_col0 between_points_inequality
      refine (le_exp_log _).trans (exp_le_exp.2 ((s v).trans ?_))
      gcongr
      have : ‖modular_j_invariant_ratio v‖ ≤ exp (108000 + 2 * π * v.im) := by
        rw [modular_j_invariant_ratio, div_eq_mul_inv, norm_mul, norm_pow, exp_add]
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (e4_norm_bound_large_im v period_matrix_col0) 3) (discriminant_inverse_norm_bound v period_matrix_col0) (norm_nonneg _)
          (by norm_num)).trans ?_
        rw [← mul_assoc]
        gcongr
        linarith [add_one_le_exp 108000]
      refine (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) this).trans ?_
      rw [posLog_apply, log_exp]
      exact max_le (by linarith [posLog_nonneg (x := ‖modular_j_invariant_ratio τ‖)]) (by nlinarith)
  rw [(analytic_iterated_derivative_formula (H := fun _ => 1) analyticAt_const μ (fun ν => iteratedDeriv ν fun z => f (ofComplex z)) G
    (fun ν => by simp [iteratedDeriv_succ]) a (by simpa using c)).1, one_pow, one_mul, norm_mul,
    Complex.norm_natCast, mul_div_assoc, mul_le_mul_iff_right₀ (by positivity), one_div, inv_pow,
    div_inv_eq_mul] at c1
  have nonzero_weight_existence_main_implication_chains_2 : ‖E₆ τ‖ ≤ 200 := by
    have a1 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
      rw [discriminant_eq_E₄_cube_sub_E₆_sq]; ring
    have a2 := norm_sub_le (E₄ τ ^ 3) (1728 * discriminant τ)
    have a3 := pow_le_pow_left₀ (norm_nonneg _) (e4_norm_bound_large_im τ (by linarith)) 3
    have a_le_t_minus_invR_times_J_with_Q := discriminant_norm_upper_bound τ (by linarith)
    have ackermann_bound_by_A : exp (-2 * π * τ.im) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    rw [← a1, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat] at a2
    nlinarith
  have c2 : ‖normalized_j_derivative_factor p τ‖ * 4 ≤ exp (log p + 10 ^ 5 + log⁺ ‖modular_j_invariant_ratio τ‖) := by
    have a1 : ‖(2 * π * Complex.I)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, norm_of_nonneg pi_pos.le]
      linarith
    rw [normalized_j_derivative_factor, modular_j_invariant_p_integrality_derivatives, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
    calc _ ≤ p * 1 * (30 * 200 * (4 * exp (2 * π * τ.im))) * 4 := by
          gcongr
          exacts [e4_norm_bound_large_im τ (by linarith), discriminant_inverse_norm_bound τ (by linarith)]
      _ = p * (96000 * exp (2 * π * τ.im)) := by ring
      _ ≤ p * (exp 96000 * exp (2 * π * τ.im)) := by gcongr; linarith [add_one_le_exp 96000]
      _ ≤ _ := by
          rw [add_assoc, exp_add (log p), exp_log (by positivity), ← exp_add]
          gcongr _ * exp ?_
          linarith
  rw [log_le_iff_le_exp (norm_pos_iff.2 h_k_witness), exp_add, exp_nat_mul, norm_mul, norm_pow]
  calc _ ≤ ‖normalized_j_derivative_factor p τ‖ ^ μ * (exp (K * (log⁺ ‖modular_j_invariant_ratio τ‖ + 110000 + l)) * 4 ^ μ) := by gcongr
    _ = (‖normalized_j_derivative_factor p τ‖ * 4) ^ μ * exp (K * (log⁺ ‖modular_j_invariant_ratio τ‖ + 110000 + l)) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem relation_transitivity_p_integrality_derivatives {X : int_matrix_2x2} {τ' : ℍ} (c : no_nontrivial_self_pairs τ) (h : perm_preserves_agreement_sets X τ τ') : no_nontrivial_self_pairs τ' := by
  intro Y hY
  obtain ⟨k, e⟩ := c _ (H.relation_trans_composition (H.relation_adjugate_swap h) (H.relation_trans_composition hY h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : int_matrix_2x2) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate] at this
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at this
    rw [this, smul_comm]
  have eval_rename_sum_inr_eq_aeval_map := smul_right_injective _ h.1.ne' e2
  have a := fun i j => congrFun (congrFun eval_rename_sum_inr_eq_aeval_map i) j
  have a0 := a 0 0
  refine ⟨Y 0 0, smul_right_injective _ h.1.ne' (eval_rename_sum_inr_eq_aeval_map.trans ?_)⟩
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at a0
  simp only [smul_smul, a0]

theorem nonvanishing_under_condition_p_integrality_derivatives (c : no_nontrivial_self_pairs τ) : j_invariant_shifted_product τ ≠ 0 := by
  intro h
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨g, e⟩ := same_image_implies_SL2Z_equivalence (h.trans j_invariant_vanishes_at_rho.symm)
    obtain ⟨k, e⟩ := relation_transitivity_p_integrality_derivatives c (e ▸ (sl2_action_formula_and_cocycle g τ).2) !![0, -1; 1, 1] ⟨by simp, by simp; linear_combination -ρ_sq⟩
    simpa using congrFun (congrFun e 1) 0
  · obtain ⟨g, e⟩ := same_image_implies_SL2Z_equivalence ((sub_eq_zero.1 h).trans equals_1728.symm)
    obtain ⟨k, e⟩ := relation_transitivity_p_integrality_derivatives c (e ▸ (sl2_action_formula_and_cocycle g τ).2) !![0, -1; 1, 0] ⟨by simp, by simp⟩
    simpa using congrFun (congrFun e 1) 0

end
end modular_forms_core.B
