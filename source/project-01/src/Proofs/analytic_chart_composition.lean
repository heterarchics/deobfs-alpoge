import Proofs.analytic_trivialization_lift
import Proofs.hermitian_form_analytic_smoothness
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.chart_composition_w_operator_smoothness
open derivation_integral_extension (hermitian_form_nonzero_on_nonzero hermitian_form_bilinearity analytic_bilinear_contdiff decode_index hermitian_ratio W weight_sum_equals_fderiv_ratio)
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : sq_matrix N} {y : E n}

def height_growth_analytic (p : E n → E N) (y : E n) : Prop := AnalyticAt ℂ p y ∧ p y ≠ 0
theorem cont_diff_composition (a₀ : height_growth_analytic p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (hermitian_ratio g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (analytic_bilinear_contdiff (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((analytic_bilinear_contdiff c c).inv (hermitian_form_nonzero_on_nonzero a₀.2))
theorem ratio_le_sum_cross (a : height_growth_analytic p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, energy_functional p' (τ y) j * fderiv ℝ τ y v j = ∑ j, energy_functional p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((decode_index a').comp y (decode_index t)).unique (((decode_index u).smul (decode_index a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := hermitian_form_nonzero_on_nonzero a.2
  have := star_ne_zero.2 s0
  rw [weight_sum_equals_fderiv_ratio a', weight_sum_equals_fderiv_ratio a.1, k, w, show ∀ x b c : E N, inner_product_def x (b + c) = inner_product_def x b + inner_product_def x c from fun _ _ _ => dotProduct_add _ _ _, hermitian_form_bilinearity, hermitian_form_bilinearity, hermitian_form_bilinearity]
  field_simp
theorem w_composition_fderiv {y₁ y₂ y₃ : E n} (b₁ : τ₀ y = y₁) (b₂ : φ y = y₂) (b₃ : φ' y₁ = y₃) (a₀ : height_growth_analytic p₀ y) (a : height_growth_analytic p y₂) (h_cond_p0_prime : height_growth_analytic p₀' y₁)
    (a' : AnalyticAt ℂ p' y₃) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ y₂) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s y₂) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' y₁)
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 y₂, s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : hermitian_ratio g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' y₁ ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  subst b₁ b₂ b₃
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

variable {Z₀ Z : compact_riemannian_manifold_data n} {e₀ : Z₀.M → sq_matrix N} {e : Z.M → sq_matrix N} {Φ : Z₀.M ≃ₜ Z.M} {c₀ d₀ : refined_local_solution_data n Z₀.M} {c d : refined_local_solution_data n Z.M} {x : Z₀.M}
theorem eval_mv_poly_map (m : x ∈ c₀.source) : (c ∘ Φ ∘ c₀.symm) (c₀ x) = c (Φ x) := congrArg (fun z => c (Φ z)) (c₀.left_inv m)
variable (o : base_hypotheses_spectral_sl2_analytic_2) (cl : homogeneous_fiber_properties) (rel_iff_char_equiv : all_charts_admissible Φ) (q₀ : local_analytic_factorization_spectral_sl2_analytic e₀ c₀ p₀ x) (q : local_analytic_factorization_spectral_sl2_analytic e c p (Φ x))
include o rel_iff_char_equiv q₀ q
theorem sum_is_type_fn : ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) (c₀ x) :=
  ((o.D1 n Z₀).2.2.2.1 c₀ (lift_2 Φ c) ((o.D1 n Z₀).1 c₀ q₀.1).1 (((o.poly_q n Z₀ Z Φ).1 rel_iff_char_equiv).2 c ((o.D1 n Z).1 c q.1).1) x
    ⟨q₀.2.1, trivial, q.2.1⟩).1
theorem frobenius_power_apply : ContDiffAt ℝ ∞ (hermitian_ratio g p₀ p (c ∘ Φ ∘ c₀.symm)) (c₀ x) :=
  cont_diff_composition (analytic_trivialization_and_metric.val q₀).1 (by rw [eval_mv_poly_map q₀.2.1]; exact (analytic_trivialization_and_metric.val q).1.1) (sum_is_type_fn o rel_iff_char_equiv q₀ q)
include cl
theorem non_degeneracy_transfer_matrix_transcendence (r : hermitian_ratio g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0) (l₀ : local_analytic_factorization_spectral_sl2_analytic e₀ d₀ p₀' x) (l : local_analytic_factorization_spectral_sl2_analytic e d p' (Φ x)) :
    W g p₀' p' (d ∘ Φ ∘ d₀.symm) (d₀ x) ∘L sqrt_eight_lambda_eta c₀ d₀ (c₀ x) = W g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) := by
  obtain ⟨s₀, u₀, f₀⟩ := analytic_trivialization_and_metric.computable_binary_composition_computable_function_closure_5 o cl q₀ l₀
  obtain ⟨s, u, f⟩ := analytic_trivialization_and_metric.computable_binary_composition_computable_function_closure_5 o cl q l
  refine w_composition_fderiv (τ₀ := d₀ ∘ c₀.symm) (congrArg d₀ (c₀.left_inv q₀.2.1)) (eval_mv_poly_map q₀.2.1) (eval_mv_poly_map l₀.2.1) (analytic_trivialization_and_metric.val q₀).1 (analytic_trivialization_and_metric.val q).1 (analytic_trivialization_and_metric.val l₀).1
    (analytic_trivialization_and_metric.val l).1.1 (analytic_trivialization_and_metric.and_of_pred o q₀.1 l₀.1 q₀.2.1 l₀.2.1) (analytic_trivialization_and_metric.and_of_pred o q.1 l.1 q.2.1 l.2.1) u₀ u (sum_is_type_fn o rel_iff_char_equiv q₀ q) (sum_is_type_fn o rel_iff_char_equiv l₀ l) ?_ f₀ f r
  have t := c₀.tendsto_symm q₀.2.1
  filter_upwards [t.eventually (analytic_trivialization_and_metric.ev l₀), t.eventually (Φ.continuous.continuousAt.eventually (analytic_trivialization_and_metric.ev q))] with z v w
  exact (eval_mv_poly_map v.2.1).trans (congrArg d (c.left_inv w.2.1).symm)
end ideal_saturation_main_theorems.spectral_sl2_analytic.chart_composition_w_operator_smoothness

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open chart_composition_w_operator_smoothness in
open derivation_integral_extension (hermitian_form_nonzero_on_nonzero hermitian_ratio W) in
theorem implication_chain_spectral_sl2_analytic_3 : base_hypotheses_spectral_sl2_analytic_2 → homogeneous_fiber_properties → equivalence_of_sections := by
  intro o cl n N Z₀ Z e₀ e γ₀ γ Φ i₀ i rel_iff_char_equiv h
  choose P₀ Q₀ using fun x => (i₀.1 x).2 _ (Z₀.c_prime_is_valid x) (mem_chart_source _ x)
  choose P Q using fun x => (i.1 (Φ x)).2 _ (Z.c_prime_is_valid (Φ x)) (mem_chart_source _ _)
  refine ⟨fun x => W 1 (P₀ x) (P x) (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x), fun x c₀ c h₀ h₁ m₀ m₁ => ?_⟩
  obtain ⟨p₀, q₀⟩ := (i₀.1 x).2 c₀ h₀ m₀
  obtain ⟨p, q⟩ := (i.1 _).2 c h₁ m₁
  have poly_f : hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0 := by
    rw [hermitian_ratio, eval_mv_poly_map m₀, one_mulVec]
    refine mul_ne_zero ((((cl N Empty Empty.elim _).2.2.2.1 (analytic_trivialization_and_metric.val q₀).1.2).2.2 _ (analytic_trivialization_and_metric.val q).1.2).2.1 ?_) (inv_ne_zero (hermitian_form_nonzero_on_nonzero (analytic_trivialization_and_metric.val q₀).1.2))
    rw [(analytic_trivialization_and_metric.val q₀).2, (analytic_trivialization_and_metric.val q).2]
    exact h x
  generalize hr : hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) = ρ at poly_f
  refine ⟨energy_functional p₀, energy_functional p, fun y => -Complex.log (hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹), (i₀.2 _ _ _ q₀).2, (i.2 _ _ _ q).2,
    (c₀.eventually_nhds _ m₀).2 ?_⟩
  have cr : ContinuousAt (fun z => hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹) x :=
    ((frobenius_power_apply (g := 1) o rel_iff_char_equiv q₀ q).continuousAt.comp (c₀.continuousAt m₀)).mul continuousAt_const
  have m0 : hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) * ρ⁻¹ ∈ Complex.slitPlane := by
    rw [hr, mul_inv_cancel₀ poly_f]
    exact Complex.one_mem_slitPlane
  filter_upwards [analytic_trivialization_and_metric.ev q₀, Φ.continuous.continuousAt.eventually (analytic_trivialization_and_metric.ev q),
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with z a b m
  replace m : hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have cayley_transform_cayley_transform_exponential := frobenius_power_apply (g := 1) o rel_iff_char_equiv a b
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp (c₀ z) (cayley_transform_cayley_transform_exponential.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun y => hermitian_ratio 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹) (c₀ z)
    ((cayley_transform_cayley_transform_exponential.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero poly_f)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  refine Eq.trans ?_ (non_degeneracy_transfer_matrix_transcendence o cl rel_iff_char_equiv a b r1 (Q₀ z) (Q z))
  unfold pullback_linear_form
  rw [inductive_hypothesis.toP_equals_transition_map a.2.1, c₀.left_inv a.2.1]
end ideal_saturation_main_theorems.spectral_sl2_analytic
