import Proofs.fisher_metric_correction
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.derivation_integral_extension
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : sq_matrix N} {y : E n}

theorem hermitian_form_nonzero_on_nonzero {x : E N} (h : x ≠ 0) : inner_product_def x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem hermitian_form_bilinearity (a b : ℂ) (x z : E N) : inner_product_def (a • x) (b • z) = star a * b * inner_product_def x z := by
  rw [inner_product_def, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, inner_product_def]
theorem analytic_bilinear_contdiff (h : ContDiffAt ℝ ∞ p y) (h' : ContDiffAt ℝ ∞ p' y) : ContDiffAt ℝ ∞ (fun z => inner_product_def (p z) (p' z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (p z i) * p' z i) fun i _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 h i)).mul (contDiffAt_pi.1 h' i)
theorem decode_index {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
def hermitian_ratio (g : sq_matrix N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : ℂ := inner_product_def (g *ᵥ p₀ y) (p (φ y)) * (inner_product_def (p₀ y) (p₀ y))⁻¹
def W (g : sq_matrix N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : E n →L[ℝ] ℂ :=
  ∑ j, energy_functional p (φ y) j • (eval_composed_with_w_is_zero j ∘L fderiv ℝ φ y) - ∑ j, energy_functional p₀ y j • eval_composed_with_w_is_zero j + -((hermitian_ratio g p₀ p φ y)⁻¹ • fderiv ℝ (hermitian_ratio g p₀ p φ) y)
theorem nonvanishing_of_condition (h : nondegenerate_analytic_point p y) : p y ≠ 0 := fun o => one_ne_zero (h.2 1 0 (by simp [o])).1
theorem cont_diff_composition (a₀ : nondegenerate_analytic_point p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (hermitian_ratio g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (analytic_bilinear_contdiff (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((analytic_bilinear_contdiff c c).inv (hermitian_form_nonzero_on_nonzero (nonvanishing_of_condition a₀)))
theorem weight_sum_equals_fderiv_ratio (a : AnalyticAt ℂ p y) (v : E n) : ∑ j, energy_functional p y j * v j = inner_product_def (p y) (fderiv ℝ p y v) / inner_product_def (p y) (p y) := by
  have e : fderiv ℝ p y v = ∑ j, v j • primrec_encode_pair_iff p y j := by
    rw [a.differentiableAt.fderiv_restrictScalars ℝ]
    refine (congrArg (fderiv ℂ p y) (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, primrec_encode_pair_iff]
  rw [e, inner_product_def, dotProduct_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl
theorem ratio_le_sum_cross (a : nondegenerate_analytic_point p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, energy_functional p' (τ y) j * fderiv ℝ τ y v j = ∑ j, energy_functional p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((decode_index a').comp y (decode_index t)).unique (((decode_index u).smul (decode_index a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := hermitian_form_nonzero_on_nonzero (nonvanishing_of_condition a)
  have := star_ne_zero.2 s0
  rw [weight_sum_equals_fderiv_ratio a', weight_sum_equals_fderiv_ratio a.1, k, w, show ∀ x b c : E N, inner_product_def x (b + c) = inner_product_def x b + inner_product_def x c from fun _ _ _ => dotProduct_add _ _ _, hermitian_form_bilinearity, hermitian_form_bilinearity, hermitian_form_bilinearity]
  field_simp
theorem w_composition_fderiv (a₀ : nondegenerate_analytic_point p₀ y) (a : nondegenerate_analytic_point p (φ y)) (h_cond_p0_prime : nondegenerate_analytic_point p₀' (τ₀ y)) (a' : AnalyticAt ℂ p' (φ' (τ₀ y))) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ (φ y)) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s (φ y)) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' (τ₀ y))
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 (φ y), s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : hermitian_ratio g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' (τ₀ y) ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  have rel_iff_char_equiv : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * hermitian_ratio g p₀' p' φ' (τ₀ z) = s (φ z) * hermitian_ratio g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [hermitian_ratio, hermitian_ratio, b, c.2, f.2, mulVec_smul, hermitian_form_bilinearity, hermitian_form_bilinearity, mul_inv]
    generalize (inner_product_def (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have nat_index_eq : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((rel_iff_char_equiv d').comp y (decode_index t₀)).unique (((decode_index t).comp y (rel_iff_char_equiv d)).congr_of_eventuallyEq e)) v
  have pair_two_eq_add : s₀ y * fderiv ℝ (hermitian_ratio g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + hermitian_ratio g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (hermitian_ratio g p₀ p φ) y v + hermitian_ratio g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((decode_index u₀).mul ((rel_iff_char_equiv (cont_diff_composition h_cond_p0_prime a' d')).comp y (decode_index t₀))).unique
      ((((decode_index u).comp y (rel_iff_char_equiv d)).mul (rel_iff_char_equiv (cont_diff_composition a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have pair_three_eq_mul := ratio_le_sum_cross a₀ h_cond_p0_prime.1 t₀ u₀ e₀ v
  have pair_four_eq_neg := ratio_le_sum_cross a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have pair_five_eq_inv := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have bounded_isotropic_set_cardinality := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq pair_two_eq_add))
  simp only [W, eval_composed_with_w_is_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [nat_index_eq, w, pair_three_eq_mul, pair_four_eq_neg, bounded_isotropic_set_cardinality, pair_five_eq_inv]
  field_simp
  ring

variable {J M : Type} [TopologicalSpace M] {G : J → hermitian_complex_structure N} {ε : M → sq_matrix N} {c c' : refined_local_solution_data n M} {x : M}
theorem eval_polynomial_at (h : sieve_parameter_conditions G ε c p x) : ∀ᶠ x' in 𝓝 x, sieve_parameter_conditions G ε c p x' :=
  (c.open_source.eventually_mem h.1).and ((c.continuousAt h.1).eventually h.2.eventually_nhds)
theorem subgroup_closure_from_finite_rank [ChartedSpace (E n) M] (h : complex_differentiable_chart c) (h' : complex_differentiable_chart c') (m : x ∈ c.source) (m' : x ∈ c'.source) :
    sqrt_eight_lambda_eta (chartAt (E n) x) c' (chartAt (E n) x x) ∘L sqrt_eight_lambda_eta c (chartAt (E n) x) (c x) = fderiv ℝ (c' ∘ c.symm) (c x) := by
  have o := mem_chart_source (E n) x
  have a := ((h' x x ⟨m', o⟩).2.restrictScalars ℝ).hasFDerivAt
  have e : chartAt (E n) x x = (chartAt (E n) x ∘ c.symm) (c x) := congrArg _ (c.left_inv m).symm
  refine (HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.comp (g := c' ∘ (chartAt (E n) x).symm) (c x) (by rw [← e]; exact a)
    ((h x x ⟨m, o⟩).1.restrictScalars ℝ).hasFDerivAt) ?_).fderiv.symm
  exact ((c.tendsto_symm m).eventually ((chartAt (E n) x).open_source.eventually_mem o)).mono fun z w =>
    congrArg c' ((chartAt (E n) x).left_inv w).symm
end ideal_saturation_main_theorems.spectral_sl2_analytic.derivation_integral_extension

open ideal_saturation_main_theorems.spectral_sl2_analytic.derivation_integral_extension in
theorem ideal_saturation_main_theorems.spectral_sl2_analytic.main_implication_chain_step : ideal_saturation_main_theorems.spectral_sl2_analytic.local_frame_properties → ideal_saturation_main_theorems.spectral_sl2_analytic.chart_transition_homogeneous → ideal_saturation_main_theorems.spectral_sl2_analytic.property_equivalence_existence := by
  intro fl pt n N d J G₀ G Z₀ Z ε₀ ε Φ g i₀ i h
  choose c₀ c p₀ p h₀ h₁ q₀ q r sum_is_type_fn using h
  have eval_mv_poly_map : ∀ {e : refined_local_solution_data n Z₀.M} (e' : refined_local_solution_data n Z.M) {x}, x ∈ e.source → (e' ∘ Φ ∘ e.symm) (e x) = e' (Φ x) := fun {e} e' _ m =>
    congrArg (fun z => e' (Φ z)) (e.left_inv m)
  refine ⟨fun x => W g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ∘L sqrt_eight_lambda_eta (chartAt (E n) x) (c₀ x) (chartAt (E n) x x), fun x =>
    ⟨c₀ x, c x, energy_functional (p₀ x), energy_functional (p x), fun y => -Complex.log (hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y *
      (hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹), h₀ x, h₁ x, (q₀ x).1, (q x).1,
    (Eventually.and (fl n N _ (p₀ x) _ (q₀ x).2.self_of_nhds.1).2.2.1 (i₀.metric _ _ x (h₀ x) (q₀ x))).mono fun y o => by
      rw [o.2]
      exact o.1,
    (Eventually.and (fl n N _ (p x) _ (q x).2.self_of_nhds.1).2.2.1 (i.metric _ _ _ (h₁ x) (q x))).mono fun y o => by
      rw [o.2]
      exact o.1, ?_⟩⟩
  have t := (c₀ x).tendsto_symm (q₀ x).1
  have poly_f : hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ≠ 0 := by
    rw [hermitian_ratio, eval_mv_poly_map _ (q₀ x).1]
    exact mul_ne_zero (r x) (inv_ne_zero (hermitian_form_nonzero_on_nonzero (nonvanishing_of_condition (q₀ x).2.self_of_nhds.1)))
  have cr := (cont_diff_composition (g := g) (p := p x) (q₀ x).2.self_of_nhds.1 (by rw [eval_mv_poly_map _ (q₀ x).1]; exact (q x).2.self_of_nhds.1.1)
    (sum_is_type_fn x).self_of_nhds).continuousAt.mul (continuousAt_const (y := (hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹))
  have m0 : hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) * (hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈
      Complex.slitPlane := by
    rw [mul_inv_cancel₀ poly_f]
    exact Complex.one_mem_slitPlane
  filter_upwards [(c₀ x).eventually_right_inverse' (q₀ x).1, t.eventually (eval_polynomial_at (q₀ x)),
    t.eventually (Φ.continuous.continuousAt.eventually (eval_polynomial_at (q x))), sum_is_type_fn x,
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with y e a b s m
  replace m : hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y * (hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have a1 : nondegenerate_analytic_point (p₀ x) y := (congrArg (nondegenerate_analytic_point (p₀ x)) e).mp a.2.self_of_nhds.1
  have cayley_transform_cayley_transform_exponential := cont_diff_composition (g := g) (p := p x) a1 b.2.self_of_nhds.1.1 s
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp y (cayley_transform_cayley_transform_exponential.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun z => hermitian_ratio g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) z * _) y
    ((cayley_transform_cayley_transform_exponential.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero poly_f)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  obtain ⟨-, t₀, s₀, u₀, e₀⟩ := (pt n N d J _ G₀ ε₀ (c₀ x) (c₀ _) (p₀ x) (p₀ _) _).2 ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 a).1
    ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 (q₀ _)).1
  obtain ⟨-, t₁, s₁, u₁, e₁⟩ := (pt n N d J _ G ε (c x) (c _) (p x) (p _) _).2 ((pt n N d J _ G ε _ (c x) _ (p x) _).1 b).1
    ((pt n N d J _ G ε _ (c x) _ (p x) _).1 (q _)).1
  have k := subgroup_closure_from_finite_rank (h₀ x) (h₀ _) a.1 (q₀ _).1
  have t' := (c₀ x).tendsto_symm a.1
  rw [e] at t₀ u₀ e₀ k t'
  refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg _ k)).trans (w_composition_fderiv (τ₀ := c₀ ((c₀ x).symm y) ∘ (c₀ x).symm)
    (φ := c x ∘ Φ ∘ (c₀ x).symm) a1 b.2.self_of_nhds.1 (q₀ _).2.self_of_nhds.1 ?_ t₀ t₁ u₀ u₁ s (sum_is_type_fn _).self_of_nhds ?_ e₀ e₁ r1)
  · exact (congrArg (AnalyticAt ℂ _) (eval_mv_poly_map _ (q₀ _).1)).mpr (q _).2.self_of_nhds.1.1
  · filter_upwards [t'.eventually (eval_polynomial_at (q₀ _)), t'.eventually (Φ.continuous.continuousAt.eventually (eval_polynomial_at b))] with z v w
    exact (eval_mv_poly_map _ v.1).trans (congrArg (c ((c₀ x).symm y)) ((c x).left_inv w.1).symm)
