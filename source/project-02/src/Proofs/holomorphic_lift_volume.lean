import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace holomorphic_lift_volume

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
theorem integral_monotone_in_g (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.top_val g ≤ U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

omit [TopologicalSpace X] in
theorem fiber_integral_congr (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.top_val g = U.top_val g' :=
  le_antisymm (integral_monotone_in_g U fun x hx => (h x hx).le) (integral_monotone_in_g U fun x hx => (h x hx).ge)

theorem analytic_on_mul (U : structure_with_polynomial_data X n) {f g : X → ℂ} (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) : U.monodromy_around_circle (f * g) :=
  fun O σ hσ => by
    show DifferentiableOn ℂ (fun y => f (σ y) * g (σ y)) O
    exact (hf O σ hσ).mul (hg O σ hσ)

def H (U : structure_with_polynomial_data X n) : Submodule ℂ (X → ℂ) where
  carrier := {g | U.monodromy_around_circle g ∧ ∀ x ∉ U.Ω, g x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => f (σ y) + g (σ y)) O
      exact (hf.1 O σ hσ).add (hg.1 O σ hσ),
    fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun O σ _ => by
      show DifferentiableOn ℂ (fun _ => (0 : ℂ)) O
      exact differentiableOn_const 0,
    fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => c • f (σ y)) O
      exact (hf.1 O σ hσ).const_smul c,
    fun x hx => by simp [hf.2 x hx]⟩

theorem H_mem_iff {U : structure_with_polynomial_data X n} {g : X → ℂ} : g ∈ H U ↔ U.monodromy_around_circle g ∧ ∀ x ∉ U.Ω, g x = 0 := Iff.rfl

theorem norm_sq_mul_exp_ofReal (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end holomorphic_lift_volume


theorem holomorphic_lift_volume : cond_implication_a_prop := by
  classical
  have integral_monotone_in_g := @bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.integral_monotone_in_g
  have fiber_integral_congr := @bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.fiber_integral_congr
  have analytic_on_mul := @bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.analytic_on_mul
  have H_mem_iff := @bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.H_mem_iff
  have norm_sq_mul_exp_ofReal := bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.norm_sq_mul_exp_ofReal
  unfold cond_implication_a_prop dimension_inequality_property
  intro l sat n X _ U φ B hV hφ hB
  obtain ⟨hs, hconn⟩ := hV
  have hBt : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation B := Submodule.subset_span hB
  obtain ⟨r, W, poly_growth_holo, hW⟩ := hB
  have SL := l.lintegral_tsum_ite_eq_change_of_vars n X U hs
  have diophantine_approximation_property_matrix_quadratic_form_bounds := l.mass n X U hs
  have solution_constraints := l.chart_growth_finiteness n X U hs
  have h_weakly_diff := l.weakly_differentiable_of_norm_bounded n X U hs
  have hcont : ∀ f, U.monodromy_around_circle f → ContinuousOn f U.Ω := SL.2.2.2.2.2.1
  have htc : ∀ ψ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → ContinuousOn ψ U.Ω := fun ψ h => (h_weakly_diff.2.2.2.2.2.2.2.2 ψ h).1
  have h_cong_lift : ∀ c : ℝ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + c • B) := fun c =>
    Submodule.add_mem _ hφ (Submodule.smul_mem _ c hBt)
  have h_deformation : ∀ ψ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → (Submodule.span ℂ (U.submatrix_adjugate_row ψ) : Set (X → ℂ)) = U.submatrix_adjugate_row ψ := by
    intro ψ hψ
    exact diophantine_approximation_property_matrix_quadratic_form_bounds.2.1 (fun x => ENNReal.ofReal (Real.exp (-ψ x)))
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (htc ψ hψ).neg))
  have h_prod_bound_3 : ∀ x i, ‖W i x‖ ^ 2 ≤ max_abs_value W x := by
    intro x i
    simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
    exact Finset.single_le_sum (f := fun j => ‖W j x‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have term_agszgt : ∀ x ∈ U.Ω, ∃ i, W i x ≠ 0 := by
    intro x hx
    by_contra hc
    push Not at hc
    have := (hW x hx).1
    simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation, hc] at this
  have exp_nilpotent_intertiner : ∀ ψ ψ' : X → ℝ, (∀ x ∈ U.Ω, ψ' x = ψ x + B x) → ∀ x ∈ U.Ω,
      Real.exp (-ψ' x) = Real.exp (-ψ x) / max_abs_value W x := by
    intro ψ ψ' hψ x hx
    rw [← Real.exp_log (hW x hx).1, ← (hW x hx).2, ← Real.exp_sub, hψ x hx]
    congr 1
    ring
  have h_perturbation_bound : ∀ (ψ ψ' : X → ℝ) (i : Fin r) (f : X → ℂ), (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      f ∈ U.submatrix_adjugate_row ψ → W i * f ∈ U.submatrix_adjugate_row ψ' := by
    intro ψ ψ' i f hψ hf
    refine ⟨analytic_on_mul U (poly_growth_holo i).1 hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (integral_monotone_in_g U fun x hx => ?_) hf.2.2
    show ‖(W i * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) ≤
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
    rw [norm_sq_mul_exp_ofReal, norm_sq_mul_exp_ofReal]
    apply ENNReal.ofReal_le_ofReal
    have hs := (hW x hx).1
    rw [exp_nilpotent_intertiner ψ ψ' hψ x hx, Pi.mul_apply, norm_mul, mul_pow]
    have h1 := h_prod_bound_3 x i
    have h2 : 0 ≤ ‖f x‖ ^ 2 * Real.exp (-ψ x) := by positivity
    calc ‖W i x‖ ^ 2 * ‖f x‖ ^ 2 * (Real.exp (-ψ x) / max_abs_value W x)
        = ‖W i x‖ ^ 2 / max_abs_value W x * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by ring
      _ ≤ 1 * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by
          gcongr
          rw [div_le_one hs]
          exact h1
      _ = ‖f x‖ ^ 2 * Real.exp (-ψ x) := one_mul _
  have hsum : ∀ (f : Fin r → X → ℂ) (ψ : X → ℝ), (∀ i, ContinuousOn (f i) U.Ω) →
      ContinuousOn ψ U.Ω →
      U.top_val (fun x => ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) =
        ∑ i, U.top_val (fun x => ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
    intro f ψ hf hψ
    let _ : MeasurableSpace U.Ω := borel U.Ω
    have _ : BorelSpace U.Ω := ⟨rfl⟩
    obtain ⟨μ, -, -, hμ⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.1.2.2.2
    have hm : ∀ i, Measurable (U.Ω.domRestrict fun x =>
        ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
      intro i
      have h1 : Measurable (U.Ω.domRestrict (f i)) := (hf i).domRestrict.measurable
      have h2 : Measurable (U.Ω.domRestrict ψ) := hψ.domRestrict.measurable
      exact (h1.enorm.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.neg))
    have hms : Measurable (U.Ω.domRestrict fun x =>
        ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) :=
      Finset.measurable_sum _ fun i _ => hm i
    rw [(hμ _ hms).2]
    simp_rw [fun i => (hμ _ (hm i)).2]
    exact lintegral_finsetSum _ fun i _ => hm i
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  obtain ⟨j, hj⟩ := term_agszgt x0 hx0
  have fiber_product_construction : ∀ f : X → ℂ, ContinuousOn f U.Ω → (∀ x ∈ U.Ω, W j x * f x = 0) →
      ∀ x ∈ U.Ω, f x = 0 := by
    intro f hf h0 x hx
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (SL.2.2.2.2.2.2.1 hconn.isPreconnected (W j) (poly_growth_holo j).1 ⟨x0, hx0, hj⟩).1
    exact Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℂ)) (s := {x ∈ U.Ω | W j x ≠ 0})
      (fun y hy => (mul_eq_zero.1 (h0 y hy.1)).resolve_left hy.2) hf continuousOn_const
      (fun y hy => hy.1) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hx
  have hinj : ∀ ψ (y : X → ℂ), y ∈ U.submatrix_adjugate_row ψ → W j * y = 0 → y = 0 := by
    intro ψ y hy h0
    funext x
    by_cases hx : x ∈ U.Ω
    · exact fiber_product_construction y (hcont y hy.1) (fun z _ => congrFun h0 z) x hx
    · exact hy.2.1 x hx
  have h_t_mem_invariant : ∀ ψ ψ' : X → ℝ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ' → (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      ∀ g ∈ bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.H U,
      (∀ i, ∃ h ∈ U.submatrix_adjugate_row ψ', W j * h = W i * g) → ∃ u ∈ U.submatrix_adjugate_row ψ, W j * u = g := by
    intro ψ ψ' hψ' hψ g hg hex
    choose h hh b_is_homogeneous using hex
    have s_comp_c_eq : ∀ i, ContinuousOn (W i) U.Ω := fun i => hcont _ (poly_growth_holo i).1
    have hch : ∀ i, ContinuousOn (h i) U.Ω := fun i => hcont _ (hh i).1
    have hcomm : ∀ i k, ∀ x ∈ U.Ω, W k x * h i x = W i x * h k x := by
      intro i k
      have := fiber_product_construction (fun x => W k x * h i x - W i x * h k x)
        (((s_comp_c_eq k).mul (hch i)).sub ((s_comp_c_eq i).mul (hch k))) (fun x hx => by
          have e1 := congrFun (b_is_homogeneous i) x
          have e2 := congrFun (b_is_homogeneous k) x
          simp only [Pi.mul_apply] at e1 e2
          linear_combination (W k x) * e1 - (W i x) * e2)
      intro x hx
      exact sub_eq_zero.1 (this x hx)
    let u : X → ℂ := fun x =>
      if x ∈ U.Ω then (∑ i, (starRingEnd ℂ) (W i x) * h i x) / ((max_abs_value W x : ℝ) : ℂ) else 0
    have hiff_2 : ∀ i, ∀ x ∈ U.Ω, u x * W i x = h i x := by
      intro i x hx
      have hs : ((max_abs_value W x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hW x hx).1.ne'
      have hsq : ((max_abs_value W x : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (W k x) * W k x := by
        simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation, Complex.conj_mul']
        push_cast
        rfl
      simp only [u, hx, ite_true]
      rw [div_mul_eq_mul_div, div_eq_iff hs, Finset.sum_mul, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(starRingEnd ℂ) (W k x)) * hcomm i k x hx
    have hbu : W j * u = g := by
      funext x
      by_cases hx : x ∈ U.Ω
      · obtain ⟨i, hi⟩ := term_agszgt x hx
        have e := congrFun (b_is_homogeneous i) x
        simp only [Pi.mul_apply] at e ⊢
        apply mul_left_cancel₀ hi
        rw [← e, ← hiff_2 i x hx]
        ring
      · simp [u, hx, (H_mem_iff.1 hg).2 x hx]
    have non_splitting_chain : U.monodromy_around_circle u := by
      intro O σ hσ ξ hξ
      have hO := hσ.1.mem_nhds hξ
      obtain ⟨i, hi⟩ := term_agszgt (σ ξ) (hσ.2.2 ξ hξ).1
      have zero_le_w_mul_d := ((poly_growth_holo i).1 O σ hσ).differentiableAt hO
      have h_div_case := ((hh i).1 O σ hσ).differentiableAt hO
      have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ ζ in 𝓝 ξ, (u ∘ σ) ζ = h i (σ ζ) * (W i (σ ζ))⁻¹ := by
        filter_upwards [hO, zero_le_w_mul_d.continuousAt.eventually_ne hi] with ζ hζ kernel_nonzero
        have hne' : W i (σ ζ) ≠ 0 := kernel_nonzero
        show u (σ ζ) = h i (σ ζ) * (W i (σ ζ))⁻¹
        rw [← div_eq_mul_inv, eq_div_iff hne', hiff_2 i _ (hσ.2.2 ζ hζ).1]
      exact ((h_div_case.mul (zero_le_w_mul_d.inv hi)).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2).differentiableWithinAt
    have existence_special_eigenvector : ∀ x ∈ U.Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) =
        ∑ i, ‖h i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) := by
      intro x hx
      simp only [norm_sq_mul_exp_ofReal]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [exp_nilpotent_intertiner ψ ψ' hψ x hx]
      have hs := (hW x hx).1
      have e : ∑ i, ‖h i x‖ ^ 2 = ‖u x‖ ^ 2 * max_abs_value W x := by
        simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hiff_2 i x hx, norm_mul, mul_pow]
      rw [← Finset.sum_mul, e]
      field_simp
    refine ⟨u, ⟨non_splitting_chain, fun x hx => by simp [u, hx], ?_⟩, hbu⟩
    exact ((fiber_integral_congr U existence_special_eigenvector).trans (hsum h ψ' hch (htc ψ' hψ'))).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hh i).2.2)
  obtain ⟨E, h_e_def_2⟩ : ∃ E : ℕ → Submodule ℂ (X → ℂ), ∀ m, E m = LinearMap.range
      (LinearMap.mulLeft ℂ (W j) ∘ₗ (Submodule.span ℂ (U.submatrix_adjugate_row (φ + ((m : ℝ) - 1) • B))).subtype) :=
    ⟨_, fun _ => rfl⟩
  have h_eval_in_a_2 : ∀ m x, x ∈ E m ↔ ∃ y ∈ U.submatrix_adjugate_row (φ + ((m : ℝ) - 1) • B), W j * y = x := by
    intro m x
    rw [h_e_def_2, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.1, ?_, rfl⟩
      have := y.2
      rwa [← SetLike.mem_coe, h_deformation _ (h_cong_lift _)] at this
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩
  obtain ⟨P, e, hP, -, sup_tangent_det_pos⟩ := sat (X → ℂ) (Fin r) W (bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition.holomorphic_lift_volume.H U)
    (Submodule.span ℂ (U.submatrix_adjugate_row φ)) E
    (fun i g hg => H_mem_iff.2 ⟨analytic_on_mul U (poly_growth_holo i).1 (H_mem_iff.1 hg).1,
      fun x hx => by simp [(H_mem_iff.1 hg).2 x hx]⟩)
    (by
      intro m i g hg
      rw [h_eval_in_a_2] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨W i * y, h_perturbation_bound _ _ i y (fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) hy, by ring⟩)
    (by
      intro m g hg h_first_5
      rw [h_eval_in_a_2]
      exact h_t_mem_invariant _ (φ + (((m + 1 : ℕ) : ℝ) - 1) • B) (h_cong_lift _)
        (fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) g hg
        (fun i => (h_eval_in_a_2 _ _).1 (h_first_5 i)))
    (Submodule.span_le.2 fun f hf => H_mem_iff.2 ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (solution_constraints.2 φ hφ).1)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, MvPolynomial.eval w P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by simp [hc x])
  have existence_of_differentiable_determinant_function := sup_tangent_det_pos w hw
  have hw1 : φ + (((1 : ℕ) : ℝ) - 1) • B = φ := by simp
  have hw0 : φ + (((0 : ℕ) : ℝ) - 1) • B = φ - B := by
    rw [Nat.cast_zero, zero_sub, neg_one_smul, ← sub_eq_add_neg]
  have trans_basis_struct : FiniteDimensional ℂ (Submodule.span ℂ (U.submatrix_adjugate_row φ)) := (solution_constraints.2 φ hφ).1
  have finite_set_x : FiniteDimensional ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (φ + B))) :=
    (solution_constraints.2 _ (Submodule.add_mem _ hφ hBt)).1
  have finite_dimensional : FiniteDimensional ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (φ + (((0 : ℕ) : ℝ) - 1) • B))) :=
    (solution_constraints.2 _ (h_cong_lift _)).1
  have h_finite_dim_3 : FiniteDimensional ℂ (E 0) := by
    rw [h_e_def_2 0]; infer_instance
  let b' : X → ℂ := ∑ i, w i • W i
  have h_b_mul_v_in_span : ∀ v ∈ Submodule.span ℂ (U.submatrix_adjugate_row φ), b' * v ∈ Submodule.span ℂ (U.submatrix_adjugate_row (φ + B)) := by
    intro v frame_derivative_formula
    rw [← SetLike.mem_coe, h_deformation _ hφ] at frame_derivative_formula
    simp only [b', Finset.sum_mul, smul_mul_assoc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h_perturbation_bound φ (φ + B) i v (fun x _ => rfl) frame_derivative_formula))
  let V := Submodule.span ℂ (U.submatrix_adjugate_row φ)
  let Y := Submodule.span ℂ (U.submatrix_adjugate_row (φ + B))
  let T : V →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ LinearMap.mulLeft ℂ b' ∘ₗ V.subtype
  let existence_uniqueness_of_solutions : Y →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ Y.subtype
  have ceiling_quotient_formula := LinearMap.finrank_range_add_finrank_ker T
  have degree_formula_local_embedding_approximation := LinearMap.finrank_range_add_finrank_ker existence_uniqueness_of_solutions
  have hTY : LinearMap.range T ≤ LinearMap.range existence_uniqueness_of_solutions := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    exact LinearMap.mem_range.2 ⟨⟨b' * v, h_b_mul_v_in_span v.1 v.2⟩, rfl⟩
  have unit_shift_lemma : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range existence_uniqueness_of_solutions) :=
    LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hTY)
      (Submodule.inclusion_injective hTY)
  have ker_elem_in_ball : ∀ v : LinearMap.ker T, ((v : V) : X → ℂ) ∈ E 0 := by
    intro v
    have frame_derivative_formula : (Submodule.Quotient.mk (b' * ((v : V) : X → ℂ)) : (X → ℂ) ⧸ E 1) = 0 :=
      LinearMap.mem_ker.1 v.2
    exact existence_of_differentiable_determinant_function _ (v : V).2 ((Submodule.Quotient.mk_eq_zero _).1 frame_derivative_formula)
  let ring_int_embedding : LinearMap.ker T →ₗ[ℂ] E 0 :=
    LinearMap.codRestrict (E 0) (V.subtype ∘ₗ (LinearMap.ker T).subtype) ker_elem_in_ball
  have pair_four_eq_neg_2 : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (E 0) :=
    LinearMap.finrank_le_finrank_of_injective (f := ring_int_embedding) (by
      intro a a' h
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))
  have pair_five_eq_inv : Module.finrank ℂ (E 0) ≤ Module.finrank ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (φ - B))) := by
    rw [h_e_def_2 0]
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [hw0]
  have h_edge_in_y : ∀ e ∈ E 1, e ∈ Y := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (h_eval_in_a_2 1 e).1 he
    rw [hw1] at hy
    exact Submodule.subset_span (h_perturbation_bound φ (φ + B) j y (fun x _ => rfl) hy)
  let aeval_ring_hom_transcendence_composite_result : E 1 →ₗ[ℂ] LinearMap.ker existence_uniqueness_of_solutions :=
    LinearMap.codRestrict (LinearMap.ker existence_uniqueness_of_solutions)
      (LinearMap.codRestrict Y (E 1).subtype (fun e => h_edge_in_y e.1 e.2))
      (fun e => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 e.2)
  have bounded_isotropic_set_cardinality : Module.finrank ℂ (E 1) ≤ Module.finrank ℂ (LinearMap.ker existence_uniqueness_of_solutions) :=
    LinearMap.finrank_le_finrank_of_injective (f := aeval_ring_hom_transcendence_composite_result) (by
      intro a a' h
      apply Subtype.ext
      have := congrArg (fun z : LinearMap.ker existence_uniqueness_of_solutions => ((z : Y) : X → ℂ)) h
      exact this)
  have ackermann_7_realization : Module.finrank ℂ (E 1) = Module.finrank ℂ V := by
    rw [h_e_def_2 1, LinearMap.finrank_range_of_inj]
    · rw [hw1]
    · intro a a' h
      have hm : ((a - a' : _) : X → ℂ) ∈ U.submatrix_adjugate_row (φ + (((1 : ℕ) : ℝ) - 1) • B) := by
        have := (a - a').2
        rwa [← SetLike.mem_coe, h_deformation _ (h_cong_lift _)] at this
      have h' : W j * ((a - a' : _) : X → ℂ) = 0 := by
        rw [Submodule.coe_sub, mul_sub]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (Subtype.ext (hinj _ _ hm h'))
  show 2 * Module.finrank ℂ V ≤
    Module.finrank ℂ Y + Module.finrank ℂ (Submodule.span ℂ (U.submatrix_adjugate_row (φ - B)))
  omega

end bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition
