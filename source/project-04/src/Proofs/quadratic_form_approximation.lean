import Proofs.cone_bound_implication_chain
import Proofs.derivation_stability_relations
import Proofs.scalar_closure_factorization

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

open derivation_stability_relation scalar_closure_local_factorization

variable {N M : ℕ}

private theorem homogeneous_poly_eval_smul_cone_bound_implication_chain {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : complex_vector_main_multivariable_approximation N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem multivariate_polynomial_differentiable (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : complex_vector_main_multivariable_approximation N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem positive_norm_nonzero {x : complex_vector_main_multivariable_approximation N} (hx : x ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp [squared_norm_sum_main_multivariable_approximation, mul_pow, Finset.mul_sum]

private theorem cone_squared_norm_nonnegativity (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def quadratic_form_main_multivariable_approximation (ρ : ℝ) (y x : complex_vector_main_multivariable_approximation N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - squared_norm_sum_main_multivariable_approximation ((squared_norm_sum_main_multivariable_approximation y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem quadratic_form_continuous_main_multivariable_approximation_2 (ρ : ℝ) (y : complex_vector_main_multivariable_approximation N) : Continuous (quadratic_form_main_multivariable_approximation ρ y) := by
  show Continuous fun x => quadratic_form_main_multivariable_approximation ρ y x
  simp only [quadratic_form_main_multivariable_approximation, squared_norm_sum_main_multivariable_approximation, dotProduct]
  fun_prop

private theorem quadratic_form_scalar_mul_main_multivariable_approximation_2 (ρ : ℝ) (y x : complex_vector_main_multivariable_approximation N) (c : ℂ) :
    quadratic_form_main_multivariable_approximation ρ y (c • x) = ‖c‖ ^ 2 * quadratic_form_main_multivariable_approximation ρ y x := by
  have h1 : (squared_norm_sum_main_multivariable_approximation y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((squared_norm_sum_main_multivariable_approximation y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (squared_norm_sum_main_multivariable_approximation y : ℂ) x, mul_smul]
  rw [quadratic_form_main_multivariable_approximation, quadratic_form_main_multivariable_approximation, h1, norm_sq_smul_norm_sq_properties_and_scaling, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem quadratic_form_diag (ρ : ℝ) (y : complex_vector_main_multivariable_approximation N) (c : ℂ) :
    quadratic_form_main_multivariable_approximation ρ y (c • y) = ρ * ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y ^ 2 := by
  have h_eval_pair : star y ⬝ᵥ y = (squared_norm_sum_main_multivariable_approximation y : ℂ) := by
    simp [dotProduct, squared_norm_sum_main_multivariable_approximation, Complex.conj_mul']
  have h0 : (squared_norm_sum_main_multivariable_approximation y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, h_eval_pair, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [quadratic_form_main_multivariable_approximation, h0, dotProduct_smul, h_eval_pair, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (cone_squared_norm_nonnegativity y)]
  simp [squared_norm_sum_main_multivariable_approximation]
  ring

private theorem quadratic_form_monotone_in_rho {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : complex_vector_main_multivariable_approximation N) : quadratic_form_main_multivariable_approximation ρ y x ≤ quadratic_form_main_multivariable_approximation ρ' y x := by
  unfold quadratic_form_main_multivariable_approximation
  gcongr

private theorem variance_triangle_inequality (u v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (u + v) ≤ 2 * squared_norm_sum_main_multivariable_approximation u + 2 * squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem variance_le_norm_sq (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem norm_le_sqrt_norm_sq (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem residual_variance_bounds {y x : complex_vector_main_multivariable_approximation N} (hy : 0 < squared_norm_sum_main_multivariable_approximation y) {ρ : ℝ} (hρ : ρ ≤ squared_norm_sum_main_multivariable_approximation y / 4)
    (hx : 0 < quadratic_form_main_multivariable_approximation ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / squared_norm_sum_main_multivariable_approximation y ∧
      1 / (4 * squared_norm_sum_main_multivariable_approximation y) ≤ squared_norm_sum_main_multivariable_approximation ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold quadratic_form_main_multivariable_approximation at hx
  set l := star y ⬝ᵥ x with h_l_eq
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [cone_squared_norm_nonnegativity ((squared_norm_sum_main_multivariable_approximation y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (squared_norm_sum_main_multivariable_approximation y : ℂ) • Z - y
  have hW : (squared_norm_sum_main_multivariable_approximation y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have linear_le_tower : 0 < ‖l‖ ^ 2 := by positivity
  have squared_norm_bound_3 : squared_norm_sum_main_multivariable_approximation W < ρ := by
    rw [hW, norm_sq_smul_norm_sq_properties_and_scaling] at hx
    nlinarith
  have h_squared_norm_mul : squared_norm_sum_main_multivariable_approximation ((squared_norm_sum_main_multivariable_approximation y : ℂ) • Z) = squared_norm_sum_main_multivariable_approximation y ^ 2 * squared_norm_sum_main_multivariable_approximation Z := by
    rw [norm_sq_smul_norm_sq_properties_and_scaling, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have bound_monotone_exponent := variance_triangle_inequality W y
  have hlo := variance_triangle_inequality ((squared_norm_sum_main_multivariable_approximation y : ℂ) • Z) (-W)
  rw [show W + y = (squared_norm_sum_main_multivariable_approximation y : ℂ) • Z by simp [W], h_squared_norm_mul] at bound_monotone_exponent
  rw [show (squared_norm_sum_main_multivariable_approximation y : ℂ) • Z + -W = y by simp [W], h_squared_norm_mul,
    show squared_norm_sum_main_multivariable_approximation (-W) = squared_norm_sum_main_multivariable_approximation W by simpa using norm_sq_smul_norm_sq_properties_and_scaling (-1) W] at hlo
  have h0 := cone_squared_norm_nonnegativity W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem schwarz_lemma_bound_main_multivariable_approximation (hG : weight_bound_properties) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ squared_norm_sum_main_multivariable_approximation y / 4) : ∃ K : ℝ, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < quadratic_form_main_multivariable_approximation ρ y (X z)) → normalized_schur_complement (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < squared_norm_sum_main_multivariable_approximation y := positive_norm_nonzero hy
  refine ⟨48 * N, fun X s hs hX h_ball_bound => ?_⟩
  set l : complex_vector_main_multivariable_approximation N → ℂ := fun x => star y ⬝ᵥ x with h_l_eq
  have h_log_nonneg_11 : Differentiable ℂ l := by
    simp only [h_l_eq, dotProduct]
    fun_prop
  set Z : ℂ → complex_vector_main_multivariable_approximation N := fun z => (l (X z))⁻¹ • X z with z_def_3
  have hb := fun z hz => residual_variance_bounds hny hρ (h_ball_bound z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have h_le_bound : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := h_log_nonneg_11.comp_differentiableOn hX
  have h_diff_on_ball_4 : DifferentiableOn ℂ Z (ball 0 s) :=
    (h_le_bound.inv fun z hz => (hb z hz).1).smul hX
  have h_z_nonneg : DifferentiableAt ℂ Z 0 := h_diff_on_ball_4.differentiableAt (isOpen_ball.mem_nhds h0s)
  have h_last_bound_2 : DifferentiableAt ℂ (fun z => l (X z)) 0 := h_le_bound.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have homogeneous_poly_deriv_at_zero : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((h_last_bound_2.hasDerivAt.smul h_z_nonneg.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have h_log_height_nonneg_3 : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, h_lower_bound_6, hb_third_component⟩ := hb 0 h0s
  have norm_sum_pos : 0 < squared_norm_sum_main_multivariable_approximation (Z 0) := lt_of_lt_of_le (by positivity) hb_third_component
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, squared_norm_sum_main_multivariable_approximation] at norm_sum_pos
  obtain ⟨-, -, h_deriv_ne, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : normalized_schur_complement (X 0) (deriv X 0) = normalized_schur_complement (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← h_log_height_nonneg_3, ← homogeneous_poly_deriv_at_zero] at h1
    exact h1
  set T := Real.sqrt (3 / squared_norm_sum_main_multivariable_approximation y)
  have pfaffian_as_determinant_of_submatrix : 0 < s / 2 := half_pos hs
  have h_psi_prop_2 : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ pfaffian_as_determinant_of_submatrix.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pfaffian_as_determinant_of_submatrix (h_diff_on_ball_4.mono nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).diffContOnCl
    (C := T) fun z hz => (norm_le_sqrt_norm_sq _).trans (Real.sqrt_le_sqrt
      (hb z (h_psi_prop_2 (sphere_subset_closedBall hz))).2.1)
  have iterated_tower_bounds_2 : T ^ 2 = 3 / squared_norm_sum_main_multivariable_approximation y := Real.sq_sqrt (by positivity)
  have modular_difference_expression_derivative : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := variance_le_norm_sq (deriv Z 0)
  have hfd := h_deriv_ne
  rw [hf]
  calc normalized_schur_complement (Z 0) (deriv Z 0) ≤ squared_norm_sum_main_multivariable_approximation (deriv Z 0) / squared_norm_sum_main_multivariable_approximation (Z 0) := hfd
    _ ≤ squared_norm_sum_main_multivariable_approximation (deriv Z 0) * (4 * squared_norm_sum_main_multivariable_approximation y) := by
        rw [div_le_iff₀ norm_sum_pos]
        have := cone_squared_norm_nonnegativity (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at hb_third_component
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * squared_norm_sum_main_multivariable_approximation y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, iterated_tower_bounds_2]
        field_simp
        ring

private theorem variance_eq_zero_iff {x : complex_vector_main_multivariable_approximation N} (hx : squared_norm_sum_main_multivariable_approximation x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem cone_scalar_decomposition_main_multivariable_approximation (orbit_separation : cone_regularization_property) {n : ℕ} {C : Cone N n} {x : complex_vector_main_multivariable_approximation N} (hx : x ∈ C.cone_set) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.cone_set ∧ squared_norm_sum_main_multivariable_approximation (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := positive_norm_nonzero hx.1
  have hs : (Real.sqrt (squared_norm_sum_main_multivariable_approximation x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (squared_norm_sum_main_multivariable_approximation x), hs, (((orbit_separation N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [norm_sq_smul_norm_sq_properties_and_scaling, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem cone_separation_by_quadratic_form (orbit_separation : cone_regularization_property) {n : ℕ} {C : Cone N n} {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set)
    {Q : complex_vector_main_multivariable_approximation N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.cone_set, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (q_in_witt_ideal : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.cone_set, 0 ≤ quadratic_form_main_multivariable_approximation ρ y x → ¬ Q x := by
  set Z := {x ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation x = 1} ∩ {x | Q x} with z_def_3
  have morphism_evaluation_at_points : IsCompact Z := (orbit_separation N n C).1.inter_right hQ
  set g : complex_vector_main_multivariable_approximation N → ℝ := fun x => squared_norm_sum_main_multivariable_approximation ((squared_norm_sum_main_multivariable_approximation y : ℂ) • x - (star y ⬝ᵥ x) • y) with g_def
  set f : complex_vector_main_multivariable_approximation N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with hf_def
  have h_weight_eq : ∀ ρ x, quadratic_form_main_multivariable_approximation ρ y x = ρ * f x - g x := fun ρ x => rfl
  have alg_elem_in_bot_over_alg_closed : Continuous g := by
    have h1 := quadratic_form_continuous_main_multivariable_approximation_2 0 y
    have : g = fun x => - quadratic_form_main_multivariable_approximation 0 y x := by funext x; simp [h_weight_eq, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (quadratic_form_continuous_main_multivariable_approximation_2 1 y).add alg_elem_in_bot_over_alg_closed
    have : f = fun x => quadratic_form_main_multivariable_approximation 1 y x + g x := by funext x; simp [h_weight_eq]
    rw [this]; exact h1
  have h_u_mem : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := variance_eq_zero_iff h.symm
    have hny : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (positive_norm_nonzero hy.1).ne'
    have hxy : x = ((squared_norm_sum_main_multivariable_approximation y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (squared_norm_sum_main_multivariable_approximation y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [squared_norm_sum_main_multivariable_approximation] at hx1
    exact q_in_witt_ideal _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, rho_negative⟩ : ∃ ρ > 0, ∀ x ∈ Z, quadratic_form_main_multivariable_approximation ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | kernel_nonzero
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨witt_index_inl, hxm, exists_orthogonal_nilpotent_element⟩ := morphism_evaluation_at_points.exists_isMinOn kernel_nonzero alg_elem_in_bot_over_alg_closed.continuousOn
    obtain ⟨xM, h_extra_51, hmax⟩ := morphism_evaluation_at_points.exists_isMaxOn kernel_nonzero hfc.continuousOn
    have hm := h_u_mem witt_index_inl hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g witt_index_inl / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [h_weight_eq]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g witt_index_inl ≤ g x := exists_orthogonal_nilpotent_element hx
    have h3 : g witt_index_inl / (f xM + 1) * f x ≤ g witt_index_inl / (f xM + 1) * f xM := by gcongr
    have h4 : g witt_index_inl / (f xM + 1) * f xM < g witt_index_inl := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := cone_scalar_decomposition_main_multivariable_approximation orbit_separation hx
  have h_q_plus_one_bound : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := rho_negative _ ⟨⟨hx1, hn1⟩, h_q_plus_one_bound⟩
  rw [hxs, quadratic_form_scalar_mul_main_multivariable_approximation_2] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem cone_map_separation_bound (orbit_separation : cone_regularization_property) {n : ℕ} {C : Cone N n} {S Δ : Set (complex_vector_main_multivariable_approximation M)}
    (h_s_exists : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (valuation_quadratic_bounds : separated_set_condition S Δ) {A : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (complex_vector_main_multivariable_approximation N)}
    (hU : IsOpen U) (analytic_bound : ∀ x ∈ C.cone_set ∩ U, A x ∈ S) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (hyU : y ∈ U)
    (ay_notin_delta : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (h_ball_bound : ∀ x ∈ C.cone_set, 0 ≤ quadratic_form_main_multivariable_approximation ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.cone_set, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.cone_set, quadratic_form_main_multivariable_approximation ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, chain_of_boxes S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation x = 1} ∩ {x | quadratic_form_main_multivariable_approximation ρ y x = 0} with h_k_def_2
  have hK : IsCompact K := (orbit_separation N n C).1.inter_right (isClosed_eq (quadratic_form_continuous_main_multivariable_approximation_2 ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), chain_of_boxes S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, h_exp_growth⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := cone_scalar_decomposition_main_multivariable_approximation orbit_separation hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, h_exp_growth, ?_⟩
    · show quadratic_form_main_multivariable_approximation ρ y (s⁻¹ • x) = 0
      rw [quadratic_form_scalar_mul_main_multivariable_approximation_2, hw, mul_zero]
    · have h2 := relation_scalar_mul_right hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have h_in_weighted_set : xs ∈ C.cone_set := hxs.1.1
  have xs_in_open_set : xs ∈ U := h_ball_bound xs h_in_weighted_set (le_of_eq hxs.2.symm)
  have h_tendsto_composed : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.cone_set] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ ε > 0, ∃ L < ε, chain_of_boxes S L (A y) (A xs) := by
    intro ε hε
    have aeval_height_bound_height_valuation_bounds := h_tendsto_composed.eventually (relation_local_bound_homogeneous orbit_separation h_s_exists hA hAs hU analytic_bound h_in_weighted_set xs_in_open_set (half_pos hε))
    have h_j_bound_5 : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, from_membership, transfer_prop_a⟩ := (aeval_height_bound_height_valuation_bounds.and h_j_bound_5).exists
    obtain ⟨L', hL', h_second_component_8⟩ := (from_membership 1 one_ne_zero).2
    rw [one_smul] at h_second_component_8
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], relation_additive_transitivity (hch (φ k)) h_second_component_8⟩
  rcases valuation_quadratic_bounds (A y) (analytic_bound y ⟨hy, hyU⟩) (A xs) (analytic_bound xs ⟨h_in_weighted_set, xs_in_open_set⟩) house_zero_eq_zero_house_function_and_theta_polynomials with ⟨c, hc⟩ | ⟨h_approx_growth, -⟩
  · obtain ⟨μ, hμ, hx_mem_3⟩ := hinj xs h_in_weighted_set xs_in_open_set c hc
    have h1 : quadratic_form_main_multivariable_approximation ρ y xs = 0 := hxs.2
    rw [hx_mem_3, quadratic_form_diag] at h1
    have hny := positive_norm_nonzero hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y ^ 2 := by positivity
    linarith
  · exact ay_notin_delta h_approx_growth

private theorem log_inequality_small_s {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem scalar_mul_preserves_cone (orbit_separation : cone_regularization_property) {n : ℕ} (C : Pair N n) {x : complex_vector_main_multivariable_approximation N} (hx : x ∈ C.nondegenerate_locus)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.nondegenerate_locus := by
  have hcx : c • x ∈ C.cone_set := (((orbit_separation N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.busemann_retraction_structure x V := by
    have := (((orbit_separation N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [eval_polynomial_family, Pi.smul_apply, smul_eq_mul, homogeneous_poly_eval_smul_cone_bound_implication_chain (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem main_theorem_prop_chain_d : prop_chain_a_main_multivariable_approximation := by
  intro hG orbit_separation N n M e e' C S Δ a₀ b h hS0 h_s_exists valuation_quadratic_bounds he hb ha hloc hab y hy hhy ay_notin_delta
  set A : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation M := fun x i => MvPolynomial.eval x (a₀ i) with ha_def_2
  set B : complex_vector_main_multivariable_approximation M → complex_vector_main_multivariable_approximation N := fun q l => MvPolynomial.eval q (b l) with b_def
  have normalized_cross_term : Differentiable ℂ A := differentiable_pi.2 fun i => multivariate_polynomial_differentiable (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, homogeneous_poly_eval_smul_cone_bound_implication_chain (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, homogeneous_poly_eval_smul_cone_bound_implication_chain (hb l)]
  have hBA : ∀ x ∈ C.cone_set, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have h_iterated_filter_mem : ∀ x ∈ C.nondegenerate_locus, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (scalar_closure_membership hS0 h_s_exists haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (complex_vector_main_multivariable_approximation N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.iterated_boundary_list l) ≠ 0}
    with submatrix_def
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have analytic_bound : ∀ x ∈ C.cone_set ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases h_iterated_filter_mem x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have h_cone_admissibility : ∀ x ∈ C.cone_set, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.cone_set := fun x hx c hc =>
    (((orbit_separation N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.cone_set, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (scalar_mul_preserves_cone orbit_separation C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (h_cone_admissibility x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, h_psi_prop_4, h_separation⟩ := cone_separation_by_quadratic_form orbit_separation hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < squared_norm_sum_main_multivariable_approximation y := positive_norm_nonzero hy.1.1
  set ρ := min ρ₁ (squared_norm_sum_main_multivariable_approximation y / 4) with h_rho_def_3
  have h_delta_bound_4 : 0 < ρ := lt_min h_psi_prop_4 (by positivity)
  have h_ball_bound : ∀ x ∈ C.cone_set, 0 ≤ quadratic_form_main_multivariable_approximation ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (h_separation x hx (hw.trans (quadratic_form_monotone_in_rho (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.cone_set, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, h_lower_bound_2⟩ := cone_map_separation_bound orbit_separation h_s_exists valuation_quadratic_bounds normalized_cross_term hAs hU analytic_bound hy.1 hyU ay_notin_delta h_delta_bound_4 h_ball_bound hinj
  obtain ⟨ε, hε0, epsilon_minus_one_mem, h_log_ineq⟩ := log_inequality_small_s (half_pos hδ)
  obtain ⟨K, hK⟩ := schwarz_lemma_bound_main_multivariable_approximation hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < quadratic_form_main_multivariable_approximation ρ y y := by
    have h1 := quadratic_form_diag ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have h_eventually_in_poly : ∀ᶠ x in 𝓝 y, 0 < quadratic_form_main_multivariable_approximation ρ y x :=
    (quadratic_form_continuous_main_multivariable_approximation_2 ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have h_eventually_in_u := relation_local_bound_homogeneous orbit_separation h_s_exists normalized_cross_term hAs hU analytic_bound hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at h_eventually_in_u
  filter_upwards [h_eventually_in_poly, h_eventually_in_u] with x hx1 hx2
  intro X hX h_log_height_nonneg_3
  have mem_weighted_set : x ∈ C.cone_set := h_log_height_nonneg_3 ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → complex_vector_main_multivariable_approximation M := fun z => A (X z) with h_theta_zero_linear
  have hF : DifferentiableOn ℂ F (ball 0 1) := normalized_cross_term.comp_differentiableOn hX.1
  have formally_smooth_5 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => h_iterated_filter_mem _ (hX.2 z hz)
  have h_continuous_lift_exists : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → complex_vector_main_multivariable_approximation M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have block_sign_matrix : Differentiable ℂ fun x : complex_vector_main_multivariable_approximation N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => multivariate_polynomial_differentiable (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      block_sign_matrix.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have h_nonvanishing_8 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz h_mem_u h0 =>
    hS0 (h0 ▸ analytic_bound (X z) ⟨(hX.2 z hz).1, h_mem_u⟩)
  have hxU : x ∈ U := h_ball_bound x mem_weighted_set hx1.le
  have hF0 : F 0 ≠ 0 := h_nonvanishing_8 0 (mem_ball_self one_pos) (h_log_height_nonneg_3 ▸ hxU)
  obtain ⟨G, h_log_height_bound_10, h_log_height_7, h_option_equiv_eq⟩ := factor_through_subvariety_2 hS0 h_s_exists hF formally_smooth_5 h_continuous_lift_exists hF0 (r := 1 / 2) (by norm_num)
  have h_lt_cssup : ε / 2 < 1 / 2 := by linarith
  have opaque_X_property_from_group_data : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < quadratic_form_main_multivariable_approximation ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have coordinate_satisfies_H : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => quadratic_form_main_multivariable_approximation ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (quadratic_form_continuous_main_multivariable_approximation_2 ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => coordinate_satisfies_H t ht)
    have h_log_bound_10 : (0 : ℝ) ∈ Icc (quadratic_form_main_multivariable_approximation ρ y (X (((1 : ℝ) : ℂ) • z))) (quadratic_form_main_multivariable_approximation ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [h_log_height_nonneg_3] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont h_log_bound_10
    set w : ℂ := (t : ℂ) • z with h_w_def_2
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := coordinate_satisfies_H t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have h_x_in_weighted_set_2 : X w ∈ C.cone_set := (hX.2 w hw1).1
    have h_intro_61 : X w ∈ U := h_ball_bound _ h_x_in_weighted_set_2 (le_of_eq hwt.symm)
    obtain ⟨nat_div_ceil_inequality, h_aeval_eq_submodule, h_poly_weight_bounded⟩ := h_option_equiv_eq w (ball_subset_ball h_lt_cssup.le hw) (h_nonvanishing_8 w hw1 h_intro_61)
    obtain ⟨c0, hc0, h_min_spec⟩ := h_option_equiv_eq 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 mem_weighted_set c0 hc0).1
    have height_invariance_under_field_embedding : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      h_log_height_bound_10.comp (by fun_prop) height_invariance_under_field_embedding
    have h_last_hyp_3 : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => h_log_height_7 _ (height_invariance_under_field_embedding z' hz')
    have exists_lift_with_decomposition : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := relation_log_bound_unit_ball (fun z' => G ((1 / 2 : ℂ) * z')) hD h_last_hyp_3 (a := 2 * w) (c := 1)
      (exists_lift_with_decomposition.trans epsilon_minus_one_mem) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, h_min_spec]
      simp [F, h_log_height_nonneg_3]
    have algebra_map_prod : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = nat_div_ceil_inequality • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, h_poly_weight_bounded]
    rw [hD0, algebra_map_prod] at hch₂
    have hch := relation_additive_transitivity hch₁ hch₂
    have ideal_restriction_norm_bound := h_lower_bound_2 (X w) h_x_in_weighted_set_2 hwt nat_div_ceil_inequality h_aeval_eq_submodule _ hch
    have nonvanishing_log_representation := h_log_ineq ‖(2 : ℂ) * w‖ (norm_nonneg _) exists_lift_with_decomposition
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs opaque_X_property_from_group_data
  rwa [h_log_height_nonneg_3] at this

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
