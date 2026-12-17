import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace diagonal_scaling_integral

def diagonal_scale_complex {m : ℕ} (d : Fin m → ℝ) (ξ : lifting_data_valuation_ring_axioms m) : lifting_data_valuation_ring_axioms m := fun i => (d i : ℂ) * ξ i

lemma diagonal_scale_inverse_left {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : lifting_data_valuation_ring_axioms m) :
    diagonal_scale_complex d⁻¹ (diagonal_scale_complex d ξ) = ξ := by
  funext i; simp [diagonal_scale_complex, hd i]

lemma diagonal_scale_inverse_right {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : lifting_data_valuation_ring_axioms m) :
    diagonal_scale_complex d (diagonal_scale_complex d⁻¹ ξ) = ξ := by
  funext i; simp [diagonal_scale_complex, hd i]

lemma diagonal_scale_differentiable {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (diagonal_scale_complex d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def diagonal_linear_map {m : ℕ} (d : Fin m → ℝ) : lifting_data_valuation_ring_axioms m →ₗ[ℝ] lifting_data_valuation_ring_axioms m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma diagonal_linear_map_eq_coordwise {m : ℕ} (d : Fin m → ℝ) (ξ : lifting_data_valuation_ring_axioms m) : diagonal_linear_map d ξ = diagonal_scale_complex d ξ := by
  funext i; simp [diagonal_linear_map, diagonal_scale_complex, Complex.real_smul]

def four_times_k {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : lifting_data_valuation_ring_axioms m ≃ₜ lifting_data_valuation_ring_axioms m where
  toFun := diagonal_scale_complex d
  invFun := diagonal_scale_complex d⁻¹
  left_inv := diagonal_scale_inverse_left hd
  right_inv := diagonal_scale_inverse_right hd
  continuous_toFun := (diagonal_scale_differentiable d).continuous
  continuous_invFun := (diagonal_scale_differentiable d⁻¹).continuous

def rescale_domain {X : Type} {m : ℕ} (U : structure_with_polynomial_data X m) (d : Fin m → ℝ) : structure_with_polynomial_data X m :=
  ⟨U.Ω, fun x => diagonal_scale_complex d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def one_then_delta (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma one_then_delta_nonzero {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : one_then_delta n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [one_then_delta, hδ]

lemma eval_aeval_commute_diagonal_scaling_integral {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : lifting_data_valuation_ring_axioms m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma rescaled_discriminant_eval {X : Type} {m : ℕ} (U : structure_with_polynomial_data X m) (d : Fin m → ℝ) (ξ : lifting_data_valuation_ring_axioms m) :
    MvPolynomial.eval ξ (rescale_domain U d).Δ = MvPolynomial.eval (diagonal_scale_complex d⁻¹ ξ) U.Δ := by
  rw [rescale_domain, eval_aeval_commute_diagonal_scaling_integral]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [diagonal_scale_complex]

lemma rescaled_eq {X : Type} {m : ℕ} (U : structure_with_polynomial_data X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : lifting_data_valuation_ring_axioms m) : (rescale_domain U d).fiber_of_p ξ = U.fiber_of_p (diagonal_scale_complex d⁻¹ ξ) := by
  ext x
  simp only [structure_with_polynomial_data.fiber_of_p, rescale_domain, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, diagonal_scale_inverse_left hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, diagonal_scale_inverse_right hd]

lemma rescale_preserves_diagonal_scaling_integral_2 {X : Type} [TopologicalSpace X] {m : ℕ} (U : structure_with_polynomial_data X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.valid_branch_chart) : (rescale_domain U d).valid_branch_chart := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (diagonal_scale_complex d η)) h
    rw [rescaled_discriminant_eval, diagonal_scale_inverse_left hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (diagonal_scale_complex d (U.p x)) (rescale_domain U d).Δ ≠ 0
    rw [rescaled_discriminant_eval, diagonal_scale_inverse_left hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (four_times_k d hd)
    have hs : {ξ | MvPolynomial.eval ξ (rescale_domain U d).Δ ≠ 0} =
        (four_times_k d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, rescaled_discriminant_eval]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [rescaled_eq U hd]
    exact h3 _

lemma rescaled_slice_omega_eq {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [structure_with_polynomial_data.slice, rescale_domain, diagonal_scale_complex, one_then_delta, Fin.succ_ne_zero]

lemma rescaled_slice_projection {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).p x =
      diagonal_scale_complex (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [structure_with_polynomial_data.slice, rescale_domain, diagonal_scale_complex, one_then_delta, Fin.tail]

lemma slice_discriminant_eval_diagonal_scaling_integral {X : Type} {n : ℕ} (V : structure_with_polynomial_data X (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1)) (η : lifting_data_valuation_ring_axioms n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [structure_with_polynomial_data.slice]
  rw [eval_aeval_commute_diagonal_scaling_integral]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma rescaled_slice_discriminant_nonzero {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (diagonal_scale_complex (fun _ => δ) η)) h0
  rw [slice_discriminant_eval_diagonal_scaling_integral, rescaled_discriminant_eval] at this
  rw [slice_discriminant_eval_diagonal_scaling_integral]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [diagonal_scale_complex, one_then_delta, Fin.succ_ne_zero]
  · simp [diagonal_scale_complex, one_then_delta, hδ]

lemma diagonal_linear_map_det {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (diagonal_linear_map d) = ∏ i, d i ^ 2 := by
  unfold diagonal_linear_map
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma rescale_preserves_diagonal_scaling_integral_3 {X : Type} [TopologicalSpace X] {m : ℕ} (V W : structure_with_polynomial_data X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (sym_implies : W.Ω = V.Ω) (hp : ∀ x, W.p x = diagonal_scale_complex d (V.p x)) {f : X → ℂ}
    (hf : V.monodromy_around_circle f) : W.monodromy_around_circle f := by
  intro O σ ⟨hO, h_derivation_in, hσ⟩
  have hS : V.local_section (diagonal_scale_complex d ⁻¹' O) (σ ∘ diagonal_scale_complex d) := by
    refine ⟨hO.preimage (diagonal_scale_differentiable d).continuous,
      h_derivation_in.comp (diagonal_scale_differentiable d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨sym_implies ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (diagonal_scale_complex d⁻¹) h2
    simpa [Function.comp, diagonal_scale_inverse_left hd] using h3
  have h := (hf _ _ hS).comp (diagonal_scale_differentiable d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, diagonal_scale_inverse_right hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, diagonal_scale_inverse_right hd]

lemma integral_change_of_variables_diagonal_scaling_integral {X : Type} {m : ℕ} (V W : structure_with_polynomial_data X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (sym_implies : W.Ω = V.Ω) (hp : ∀ x, W.p x = diagonal_scale_complex d (V.p x)) (g : X → ℝ≥0∞) :
    W.top_val g = ENNReal.ofReal |(LinearMap.det (diagonal_linear_map d⁻¹))⁻¹| * V.top_val g := by
  have last_component_3 : ∀ ξ, W.fiber_of_p ξ = V.fiber_of_p (diagonal_scale_complex d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [structure_with_polynomial_data.fiber_of_p, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, sym_implies, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, diagonal_scale_inverse_left hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, diagonal_scale_inverse_right hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have det_bound_divisibility : LinearMap.det (diagonal_linear_map d⁻¹) ≠ 0 := by
    rw [diagonal_linear_map_det]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : lifting_data_valuation_ring_axioms m → ℝ≥0∞ := fun η => ∑' x : V.fiber_of_p η, g x with hΦ
  have h1 : W.top_val g = ∫⁻ ξ, Φ (diagonal_scale_complex d⁻¹ ξ) := by
    unfold structure_with_polynomial_data.top_val; congr 1; funext ξ; rw [last_component_3 ξ]
  have h2 : ∫⁻ ξ, Φ (diagonal_scale_complex d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (four_times_k d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (four_times_k d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (four_times_k d⁻¹ hd').toMeasurableEquiv (volume : Measure (lifting_data_valuation_ring_axioms m)) =
      Measure.map (diagonal_linear_map d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ det_bound_divisibility, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma det_diag_scaling_const (n : ℕ) (δ : ℝ) :
    LinearMap.det (diagonal_linear_map (one_then_delta n δ)⁻¹) = LinearMap.det (diagonal_linear_map (fun _ : Fin n => δ)⁻¹) := by
  rw [diagonal_linear_map_det, diagonal_linear_map_det, Fin.prod_univ_succ]
  simp [one_then_delta]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma integral_fatou_lemma (l : entropy_admissibility) {U : structure_with_polynomial_data X m} (hU : U.valid_branch_chart) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.top_val H ≤ liminf (fun j => U.top_val (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, top_val_eq⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have kernel_ball_eq : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have h_log_height_bound_9 : Measurable (U.Ω.domRestrict H) := by
    rw [kernel_ball_eq]; exact Measurable.liminf hmeas
  rw [(top_val_eq H h_log_height_bound_9).2]
  have hj : ∀ j, U.top_val (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (top_val_eq _ (hmeas j)).2
  simp_rw [hj]
  have h_sum_elim_eq_2 : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := kernel_ball_eq
  rw [h_sum_elim_eq_2]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma integral_vanishes_implies_zero (l : entropy_admissibility) {U : structure_with_polynomial_data X m} (hU : U.valid_branch_chart) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.top_val (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, top_val_eq⟩ := hμ
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := alg_elem_in_bot_over_alg_closed.domRestrict
  rw [(top_val_eq _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma integral_monotone_in_g {Y : Type} {k : ℕ} (V : structure_with_polynomial_data Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.top_val g ≤ V.top_val g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma integral_smul_left {Y : Type} {k : ℕ} (V : structure_with_polynomial_data Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.top_val (fun x => a * g x) = a * V.top_val g := by
  unfold structure_with_polynomial_data.top_val
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end diagonal_scaling_integral

namespace diagonal_scaling_integral

variable {X : Type} [TopologicalSpace X]

lemma det_ne_zero_2 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (diagonal_linear_map d) ≠ 0 := by
  have h : diagonal_linear_map d ∘ₗ diagonal_linear_map d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [diagonal_linear_map_eq_coordwise, diagonal_scale_inverse_right hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma cone_squared_norm_nonnegativity {k : ℕ} (v : lifting_data_valuation_ring_axioms k) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun _ _ => by positivity

lemma chart_integrable_on_domain (l : entropy_admissibility) {k : ℕ} {U : structure_with_polynomial_data X k} (hU : U.valid_branch_chart) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.weakly_differentiable_of_norm_bounded k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.weakly_differentiable_of_norm_bounded k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : bounded_height_framework.height_bound_conjectures_2.max_abs_value (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
      simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [cone_squared_norm_nonnegativity (U.p x)], by rw [h]; rfl⟩

def kernel_weight {n : ℕ} (δ : ℝ) (ξ : lifting_data_valuation_ring_axioms (n + 1)) : ℝ := ((1 + squared_norm_sum_main_multivariable_approximation (diagonal_scale_complex (one_then_delta n δ) ξ)) ^ 2)⁻¹

lemma continuous_in_delta (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => one_then_delta n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [one_then_delta] using continuous_const
  · simpa [one_then_delta] using continuous_id'

lemma kernel_weight_continuous (n : ℕ) : Continuous fun q : ℝ × lifting_data_valuation_ring_axioms (n + 1) => kernel_weight q.1 q.2 := by
  unfold kernel_weight squared_norm_sum_main_multivariable_approximation diagonal_scale_complex
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((continuous_in_delta n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma kernel_weight_at_zero {n : ℕ} (ξ : lifting_data_valuation_ring_axioms (n + 1)) : kernel_weight 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold kernel_weight squared_norm_sum_main_multivariable_approximation diagonal_scale_complex
  simp [Fin.sum_univ_succ, one_then_delta]

lemma kernel_weight_at_one {n : ℕ} (ξ : lifting_data_valuation_ring_axioms (n + 1)) : kernel_weight 1 ξ = ((1 + squared_norm_sum_main_multivariable_approximation ξ) ^ 2)⁻¹ := by
  have : diagonal_scale_complex (one_then_delta n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [diagonal_scale_complex, one_then_delta]
  rw [kernel_weight, this]

lemma kernel_weight_monotone_delta {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : lifting_data_valuation_ring_axioms (n + 1)) : kernel_weight 1 ξ ≤ kernel_weight δ ξ := by
  rw [kernel_weight_at_one]; unfold kernel_weight
  have hle : squared_norm_sum_main_multivariable_approximation (diagonal_scale_complex (one_then_delta n δ) ξ) ≤ squared_norm_sum_main_multivariable_approximation ξ := by
    unfold squared_norm_sum_main_multivariable_approximation diagonal_scale_complex
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |one_then_delta n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [one_then_delta]
      · simp [one_then_delta, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |one_then_delta n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (one_then_delta n δ i)]
    nlinarith
  have := cone_squared_norm_nonnegativity (diagonal_scale_complex (one_then_delta n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma positivity_entropy_determinant_bounds {n : ℕ} (δ : ℝ) (ξ : lifting_data_valuation_ring_axioms (n + 1)) : 0 < kernel_weight δ ξ := by
  unfold kernel_weight; have := cone_squared_norm_nonnegativity (diagonal_scale_complex (one_then_delta n δ) ξ)
  positivity

lemma integral_weight_exp_formula {Y : Type} {k : ℕ} (V : structure_with_polynomial_data Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.integrand g 0 m x = ENNReal.ofReal (((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ m)⁻¹) := by
  unfold structure_with_polynomial_data.integrand
  have := cone_squared_norm_nonnegativity (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma weight_zero_m_bounded_by_one {Y : Type} {k : ℕ} (V : structure_with_polynomial_data Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.integrand g 0 m x ≤ 1 := by
  rw [integral_weight_exp_formula]
  have := cone_squared_norm_nonnegativity (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma norm_sq_mul_exp_ofReal (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma exp_neg_two_log_eq_inv_sq {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma borel_step (x : structure_embedding) {n : ℕ} {U : structure_with_polynomial_data X (n + 1)} (t : ℂ) (hU : U.valid_branch_chart)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).submatrix_adjugate_row 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.monodromy_around_circle F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.top_val (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * kernel_weight δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, hfm⟩ := hf
  have h_linear_bound_2 : (U.slice (Pi.single 0 t)).top_val (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation (Pi.single 0 t : lifting_data_valuation_ring_axioms (n + 1))) *
    (U.slice (Pi.single 0 t)).top_val (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h_linear_bound_2.ne
  intro δ hδ hδ1
  have hd : ∀ i, one_then_delta n δ i ≠ 0 := one_then_delta_nonzero hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (rescale_domain U (one_then_delta n δ)).valid_branch_chart := rescale_preserves_diagonal_scaling_integral_2 U hd hU
  have h_prime_ideal_spec : ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := rescaled_slice_discriminant_nonzero U t hδ.ne' hΔ
  have hmem : f ∈ ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).degree_submodule
      (((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).integrand (fun i : Empty => i.elim) 0 1) := by
    refine ⟨rescale_preserves_diagonal_scaling_integral_3 _ _ hd' (rescaled_slice_omega_eq U t δ) (rescaled_slice_projection U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact rational_in_zmultiples_implies_zero x (by rwa [rescaled_slice_omega_eq] at hx)
    · rw [integral_change_of_variables_diagonal_scaling_integral (U.slice (Pi.single 0 t)) _ hd' (rescaled_slice_omega_eq U t δ) (rescaled_slice_projection U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (integral_monotone_in_g _ fun x _ => ?_) h_linear_bound_2)
      calc ‖f x‖ₑ ^ 2 *
            ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).integrand (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact weight_zero_m_bounded_by_one _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, h_f_eq_enreal, h_norm_bound_3⟩ := hC X (rescale_domain U (one_then_delta n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs h_prime_ideal_spec (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact rescale_preserves_diagonal_scaling_integral_3 (rescale_domain U (one_then_delta n δ)) U (d := (one_then_delta n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (diagonal_scale_inverse_left hd _).symm) hF.1
  · intro x hx; exact h_f_eq_enreal (by rwa [rescaled_slice_omega_eq])
  · rw [integral_change_of_variables_diagonal_scaling_integral U (rescale_domain U (one_then_delta n δ)) hd rfl (fun x => rfl),
      integral_change_of_variables_diagonal_scaling_integral (U.slice (Pi.single 0 t)) _ hd' (rescaled_slice_omega_eq U t δ) (rescaled_slice_projection U t δ), det_diag_scaling_const] at h_norm_bound_3
    have h_nonneg_expression : ENNReal.ofReal |(LinearMap.det (diagonal_linear_map (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (det_ne_zero_2 fun i => inv_ne_zero (hd' i)))
    have hint : U.top_val (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * kernel_weight δ (U.p x))) =
        U.top_val (fun x => ‖F x‖ₑ ^ 2 *
          (rescale_domain U (one_then_delta n δ)).integrand (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [integral_weight_exp_formula, norm_sq_mul_exp_ofReal]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right h_nonneg_expression ENNReal.ofReal_ne_top).1 (h_norm_bound_3.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine integral_monotone_in_g _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((rescale_domain U (one_then_delta n δ)).slice (Pi.single 0 t)).integrand (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact weight_zero_m_bounded_by_one _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma h_vanishes_on_U : box_twist_len_to_slice_extension_implication := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, reduce_polynomial_identity_to_S⟩ := borel_step x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose char_zero_reduction_valuation h_f_prop hF0 h_f_eq_enreal h_measurable_2 using fun k : ℕ => reduce_polynomial_identity_to_S _ (hδ k).1 (hδ k).2
  have h_continuous_on_7 : ContinuousOn U.p U.Ω := (l.lintegral_tsum_ite_eq_change_of_vars _ X U hU).1
  have eval_continuous_on : ∀ δ, ContinuousOn (fun x => kernel_weight δ (U.p x)) U.Ω := fun δ =>
    ((kernel_weight_continuous n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn h_continuous_on_7
  let φ : X → ℝ := (2 : ℝ) • U.α
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := Submodule.smul_mem _ _ (Submodule.subset_span (chart_integrable_on_domain l hU))
  obtain ⟨hfin, -⟩ := (l.chart_growth_finiteness _ X U hU).2 φ h_cong_lift
  have exp_nilpotent_intertiner : ∀ x, Real.exp (-φ x) = kernel_weight 1 (U.p x) := fun x => by
    have := cone_squared_norm_nonnegativity (U.p x)
    rw [kernel_weight_at_one]
    exact exp_neg_two_log_eq_inv_sq (by positivity)
  have h_continuous_on_5 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [exp_nilpotent_intertiner]; exact ENNReal.continuous_ofReal.comp_continuousOn (eval_continuous_on 1)
  have span_adjoin_subset : ∀ v ∈ Submodule.span ℂ (U.submatrix_adjugate_row φ), v ∈ U.submatrix_adjugate_row φ := by
    intro v frame_derivative_formula
    have h1 := (l.mass _ X U hU).2.1 _ h_continuous_on_5
    have h2 : v ∈ (Submodule.span ℂ (U.degree_submodule fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := frame_derivative_formula
    rw [h1] at h2; exact h2
  have top_val_exp_bound : ∀ F : X → ℂ, U.top_val (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.top_val (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * kernel_weight 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [exp_nilpotent_intertiner, norm_sq_mul_exp_ofReal]
  have padic_val_bound : ∀ (k : ℕ) (F : X → ℂ), U.top_val (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * kernel_weight 1 (U.p x))) ≤
      U.top_val (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * kernel_weight (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    integral_monotone_in_g _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (kernel_weight_monotone_delta (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have h_remaining_4 : ∀ k, char_zero_reduction_valuation k ∈ Submodule.span ℂ (U.submatrix_adjugate_row φ) := fun k =>
    Submodule.subset_span ⟨h_f_prop k, hF0 k, by
      rw [top_val_exp_bound]; exact lt_of_le_of_lt ((padic_val_bound k _).trans (h_measurable_2 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.submatrix_adjugate_row φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.submatrix_adjugate_row φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have h_extra_22 : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.submatrix_adjugate_row φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have h_g_in_adjoin : ∀ c, G c ∈ U.submatrix_adjugate_row φ := fun c => h_extra_22 c ▸ span_adjoin_subset _ (B.equivFun.symm c).2
  have h_continuous_on_9 : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.lintegral_tsum_ite_eq_change_of_vars _ X U hU).2.2.2.2.2.1 _ (h_g_in_adjoin c).1
  have scaled_denominator_result : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have continuous_on_option : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * kernel_weight δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((h_continuous_on_9 c).norm.pow 2).mul (eval_continuous_on δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.submatrix_adjugate_row φ))) → ℂ :=
    fun k => B.equivFun ⟨char_zero_reduction_valuation k, h_remaining_4 k⟩
  have h_option_equiv_eq : ∀ k, G (cF k) = char_zero_reduction_valuation k := by intro k; rw [h_extra_22]; simp [cF]
  let threshold_max_approximation_framework : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.submatrix_adjugate_row φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.top_val fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * kernel_weight 1 (U.p x))
  have h_approx_bound_10 : ∀ k, threshold_max_approximation_framework (cF k) ≤ K := fun k => by
    simp only [threshold_max_approximation_framework]; rw [h_option_equiv_eq]; exact (padic_val_bound k _).trans (h_measurable_2 k)
  have h_scaling : ∀ (r : ℝ) c, threshold_max_approximation_framework ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * threshold_max_approximation_framework c := by
    intro r c
    simp only [threshold_max_approximation_framework]
    rw [← integral_smul_left _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have g_injective_2 : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (h_g_in_adjoin c).2.1 x hx
    rw [h_extra_22] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have ideal_restriction_norm_bound : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.submatrix_adjugate_row φ))) → ℂ) 1, ENNReal.ofReal lam ≤ threshold_max_approximation_framework u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have h_liminf_bound := integral_fatou_lemma l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * kernel_weight 1 (U.p x)))
      (fun j => continuous_on_option _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * kernel_weight 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((scaled_denominator_result x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : threshold_max_approximation_framework u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine h_liminf_bound.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := g_injective_2 u0 (integral_vanishes_implies_zero l hU (G u0) (fun x => kernel_weight 1 (U.p x)) (h_continuous_on_9 u0) (eval_continuous_on 1)
      (fun x _ => positivity_entropy_determinant_bounds _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, is_homogeneous_2, h_norm_bound_23⟩ := ideal_restriction_norm_bound
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.submatrix_adjugate_row φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.submatrix_adjugate_row φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (h_norm_bound_23 _ hu).trans_eq (h_scaling _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact h_approx_bound_10 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ is_homogeneous_2]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine ⟨G c0, ⟨(h_g_in_adjoin c0).1, (h_g_in_adjoin c0).2.1, ?_⟩, ?_⟩
  · have tendsto_eval : ∀ ξ : lifting_data_valuation_ring_axioms (n + 1), Tendsto (fun j => kernel_weight (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (kernel_weight 0 ξ)) := fun ξ =>
      (((kernel_weight_continuous n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have h_liminf_bound := integral_fatou_lemma l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * kernel_weight (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => continuous_on_option _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * kernel_weight 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((scaled_denominator_result x).tendsto c0).comp hlim).norm.pow 2).mul (tendsto_eval (U.p x))))
    have hle : U.top_val (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * kernel_weight 0 (U.p x))) ≤ K :=
      h_liminf_bound.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [h_option_equiv_eq]; exact h_measurable_2 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [kernel_weight_at_zero, ← norm_sq_mul_exp_ofReal, exp_neg_two_log_eq_inv_sq (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((scaled_denominator_result x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [h_option_equiv_eq]; exact h_f_eq_enreal _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end diagonal_scaling_integral

theorem diagonal_scaling_integral : box_twist_len_to_slice_extension_implication := by
  open diagonal_scaling_integral in exact h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
