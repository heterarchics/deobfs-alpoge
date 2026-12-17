import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace main_result_85

open MeasureTheory
open scoped ComplexConjugate

theorem norm_sq_eq_components {Y : Type} [MeasurableSpace Y] {μ : Measure Y} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ : ℝ) : ℂ) ^ 2 = inner ℂ f f := (inner_self_eq_norm_sq_to_K f).symm
  rw [MeasureTheory.L2.inner_def] at h1
  simp_rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x => ‖f x‖ ^ 2)
  push_cast at h2
  rw [h2] at h1
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h1)

theorem rank_bound_induction : bounded_linear_functional_representation := by
  intro Y V _ _ _ μ D Λ M hM hD bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence hb
  let T : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun a => (hD a).toLp (D a)
      map_add' := fun a a' => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]; exact bound_add_diophantine_approximation_bounds_7 a a'
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact aeval_scaling_homogeneous_norm_and_integral_dependence c a }
  have hT : ∀ a, (T a : Y → ℂ) =ᵐ[μ] D a := fun a => (hD a).coeFn_toLp
  have hnorm : ∀ a, ‖T a‖ ^ 2 = ∫ x, ‖D a x‖ ^ 2 ∂μ := by
    intro a
    rw [main_result_85.norm_sq_eq_components]
    exact integral_congr_ae ((hT a).mono fun x hx => by simp only [hx])
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a, ‖Λ a‖ ≤ Real.sqrt M * ‖T a‖ := by
    intro a
    rw [← Real.sqrt_sq (norm_nonneg (Λ a)), ← Real.sqrt_sq (norm_nonneg (T a)),
      ← Real.sqrt_mul hM]
    exact Real.sqrt_le_sqrt (by rw [hnorm]; exact hb a)
  have existence_of_differentiable_determinant_function : LinearMap.ker T ≤ LinearMap.ker Λ := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have h := homogeneous_poly_eval_bound_galois_valuation_analytic_structure a
    rw [ha, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  let φ₀ : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ Λ existence_of_differentiable_determinant_function).comp T.quotKerEquivRange.symm.toLinearMap
  have hφ₀ : ∀ a, φ₀ ⟨T a, LinearMap.mem_range_self T a⟩ = Λ a := by
    intro a
    simp [φ₀]
  have h_orthogonality : ∀ y, ‖φ₀ y‖ ≤ Real.sqrt M * ‖y‖ := by
    rintro ⟨y, a, rfl⟩
    rw [hφ₀]
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure a
  let φ : StrongDual ℂ (LinearMap.range T) := φ₀.mkContinuous (Real.sqrt M) h_orthogonality
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range T) φ
  let u : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm g
  have hu : ‖u‖ ≤ Real.sqrt M := by
    simp only [u, LinearIsometryEquiv.norm_map, hgn]
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hmem : MemLp (fun x => conj (u x)) 2 μ :=
    (Lp.memLp u).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Filter.Eventually.of_forall fun x => by simp)
  refine ⟨fun x => conj (u x), hmem, ?_, ?_⟩
  · have h1 : ∫ x, ‖conj (u x)‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
      rw [main_result_85.norm_sq_eq_components]
      simp
    rw [h1, ← Real.sq_sqrt hM]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  · intro a
    have h1 : g (T a) = Λ a := by
      have h2 := hg ⟨T a, LinearMap.mem_range_self T a⟩
      simp only at h2
      rw [h2, ← hφ₀ a]
      rfl
    have h3 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := T a) (y := g)
    rw [← h1, ← h3, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ((hT a).mono fun x hx => ?_)
    simp only [u] at hx ⊢
    rw [← hx]
    simp [mul_comm]

end main_result_85

theorem main_result_85 : bounded_linear_functional_representation :=
  main_result_85.rank_bound_induction

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
