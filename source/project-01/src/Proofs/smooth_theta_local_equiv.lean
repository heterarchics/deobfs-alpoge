import Proofs.analytic_local_inverse

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.elementary_equivalence
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure smooth_nonvanishing_theta_structure (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  injective_linear_preserves_rank : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  sum_of_coefficients : ∀ (w : E) (a b : ι), ∃ Q, periodicity_data 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def strong_nondegeneracy {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, periodicity_data k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def span_set (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem smooth_nonvanishing_theta_structure.exists_nonzero_component_smooth_theta_and_homogeneous_polynomials {φ : E → ι → ℂ} (h : smooth_nonvanishing_theta_structure φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.injective_linear_preserves_rank z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem smooth_nonvanishing_theta_structure.relation_sum_backward {φ : E → ι → ℂ} (h : smooth_nonvanishing_theta_structure φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem smooth_nonvanishing_theta_structure.scaled_theta_has_injective_derivative {φ : E → ι → ℂ} (h : smooth_nonvanishing_theta_structure φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (span_set φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v ratio_le_sum_cross => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using ratio_le_sum_cross
  obtain ⟨e1, e2⟩ := h.injective_linear_preserves_rank _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem proportional_vectors_from_cross_product {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem lipschitz_local_bound {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : smooth_nonvanishing_theta_structure φ) (h' : smooth_nonvanishing_theta_structure φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : strong_nondegeneracy φ p K) (hd' : strong_nondegeneracy φ' p' K)
    (embed_extended_into_augmented : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), span_set φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, obtain_extra, hi₁⟩ := h.scaled_theta_has_injective_derivative (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := exists_dominating_subinterval_upper hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have h_w_none_eq : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := strict_fderiv_local_inverse (t.hasStrictFDerivAt.comp (1, 0) obtain_extra)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have exists_orthogonal_nilpotent_element : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, h_f⟩ := hrel (W i)
    refine exists_nonzero_deriv_homogeneous_vanishing (fun z => W i (φ z)) (fun l P hP h0 ratio_le_sum_cross => ?_) k F hF0 hF h_f
    refine poly_vanishes_locally_implies_zero h0 (hr₁.mono fun u hu => ⟨W i (span_set φ (r₁ u)), hu, ?_⟩)
    rw [span_set, map_smul, eval_homogeneous_smul_smooth_theta_and_homogeneous_polynomials hP, ratio_le_sum_cross, mul_zero]
  choose l Q hl hQ h_q_exists_7 h_intro_61 using exists_orthogonal_nilpotent_element
  have group_convolution_form : periodicity_data (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    periodicity_data.prod_2 Finset.univ fun i => is_homogeneous_poly_func_comp_linear (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := finite_product_nonvanishing Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (multivariate_polynomial_differentiable (pderiv none (Q i))).comp ((W i).differentiable.comp h.relation_sum_backward)
      exact this) h_intro_61
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ group_convolution_form hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have eval_vanishes : ∀ i (q : ℂ × E), eval (W i (span_set φ' q)) (Q i) = 0 := by
    intro i q
    have hf := is_homogeneous_poly_func_comp_linear (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, e_operator_linear_combination⟩ := embed_extended_into_augmented c
      have h1 := h_q_exists_7 i (p c)
      rw [e_operator_linear_combination, map_smul, eval_homogeneous_smul_smooth_theta_and_homogeneous_polynomials (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [span_set, map_smul, eval_homogeneous_smul_smooth_theta_and_homogeneous_polynomials (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, e_operator_linear_combination⟩ := embed_extended_into_augmented a
  have hx : span_set φ' (s, p' a) = φ (p a) := e_operator_linear_combination.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((mv_poly_frederic_derivative (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (mv_poly_has_strict_frederic_deriv_at (Q i) _).comp _ (W i).hasStrictFDerivAt
  have existence_of_differentiable_determinant_function : ∀ v, t v = 0 → (∀ i, mv_poly_frederic_derivative (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v ratio_le_sum_cross hq
    ext i
    have := hq i
    rw [mv_poly_frederic_derivative_apply, Fintype.sum_option] at this
    simp only [hWs, ratio_le_sum_cross, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h_w_none_eq] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := strict_fderiv_injective_local_inj hΨ ((injective_iff_map_eq_zero _).2 fun v ratio_le_sum_cross =>
    existence_of_differentiable_determinant_function v (congrArg Prod.fst ratio_le_sum_cross) fun i => congrFun (congrArg Prod.snd ratio_le_sum_cross) i)
  obtain ⟨D', hD', hi'⟩ := h'.scaled_theta_has_injective_derivative (s, p' a) hs
  have coeff_zero_injective : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v ratio_le_sum_cross => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (existence_of_differentiable_determinant_function _ ratio_le_sum_cross fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((mv_poly_frederic_derivative (Q i) (W i (φ (p a)))).comp (W i))
        (span_set φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ span_set φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact eval_vanishes i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := strict_fderiv_local_inverse (t.hasStrictFDerivAt.comp (s, p' a) hD') coeff_zero_injective hdim
  simp only [hx] at hr hr0 hrd
  have h_diff_at_4 : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.relation_sum_backward _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) h_diff_at_4
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.relation_sum_backward _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), span_set φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (span_set φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, h_diff_at_4.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (eval_vanishes i _).trans (h_q_exists_7 i z).symm

theorem global_affine_equivalence {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : smooth_nonvanishing_theta_structure φ) (h' : smooth_nonvanishing_theta_structure φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (pow_k_eq_16 : 16 ≤ K) (hd : strong_nondegeneracy φ p K) (hd' : strong_nondegeneracy φ' p' K)
    (embed_extended_into_augmented : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, psi_zero_eq, h_diff_on_ball_3, hψ⟩ := lipschitz_local_bound h h' hdim hrel hk hK hd hd' embed_extended_into_augmented
  obtain ⟨b₀, hb₀⟩ := h.exists_nonzero_component_smooth_theta_and_homogeneous_polynomials ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.exists_nonzero_component_smooth_theta_and_homogeneous_polynomials ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.exists_nonzero_component_smooth_theta_and_homogeneous_polynomials (p' a)
  choose Q hQ modular_e4 using fun i => h.sum_of_coefficients (p a) i b₀
  choose Q' hQ' h_sum_coefficients using fun i => h'.sum_of_coefficients (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 pow_k_eq_16 _ (((hQ' i).mul (hQ j)).sub_2 ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, exists_derivative_operator⟩ := embed_extended_into_augmented c
    obtain ⟨r, -, scaled_lambda⟩ := embed_extended_into_augmented (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at scaled_lambda
    have hi := modular_e4 i (p c)
    have hj := modular_e4 j (p c)
    rw [exists_derivative_operator, (hQ i).is_homogeneous_poly_func_smul, scaled_lambda] at hi
    rw [exists_derivative_operator, (hQ j).is_homogeneous_poly_func_smul, scaled_lambda] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← h_sum_coefficients i, ← h_sum_coefficients j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.relation_sum_backward.continuous
  have hc' := h'.relation_sum_backward.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [psi_zero_eq] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := psi_zero_eq ▸ h_diff_on_ball_3.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have primrec_double : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [primrec_double] using this.tendsto (p a)
  have bound_on_bind_one_pow_height_bound_parameters : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [primrec_double] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have symplectic_action_implies_matrix_en : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp bound_on_bind_one_pow_height_bound_parameters
  have height_decrease_and_nor_bound_conclusion : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div symplectic_action_implies_matrix_en ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.scaled_theta_has_injective_derivative (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := strict_fderiv_injective_local_inj hD' hi'
  have h_main_step : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, symplectic_action_implies_matrix_en.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (height_decrease_and_nor_bound_conclusion.prodMk_nhds bound_on_bind_one_pow_height_bound_parameters).eventually hU] with z e1 e2 m0 m1 rho_inv_mul_eq_one u1 primrec_snd_unpair
    refine congrArg Prod.snd (hinj u1 primrec_snd_unpair (e2.trans (proportional_vectors_from_cross_product rho_inv_mul_eq_one fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← h_sum_coefficients a₁, ← h_sum_coefficients j] at g
    have hi := modular_e4 a₁ z
    have hj := modular_e4 j z
    rw [← e1, span_set, (hQ _).is_homogeneous_poly_func_smul] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have moller_character_formula : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have h_linear_map := local_linearity_implies_linear moller_character_formula.hasFDerivAt (by simp [psi_zero_eq]) ((tr.eventually h_main_step).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have exists_orthogonal_nilpotent_element : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.relation_sum_backward
    have d2 := h'.relation_sum_backward
    refine identity_thm_vanishing (a := 0) (by fun_prop) ?_
    filter_upwards [h_linear_map, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, span_set]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_nonzero_component_smooth_theta_and_homogeneous_polynomials z
  obtain ⟨j, hj⟩ := h'.exists_nonzero_component_smooth_theta_and_homogeneous_polynomials (R z + (p' a - R (p a)))
  have pm_intertwining_2 : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine proportional_vectors_from_cross_product hi fun c => ?_
    have := exists_orthogonal_nilpotent_element i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, pm_intertwining_2⟩
  rw [pm_intertwining_2, h0, zero_smul, Pi.zero_apply]

end matrix_quadratic_form_bounds.elementary_equivalence
