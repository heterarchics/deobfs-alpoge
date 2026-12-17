import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace triple_implication_prop_holds

open MeasureTheory Set
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

def height_bounded_by (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.valid_branch_chart → (∀ i, U.holomorphic_on_chart (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < le_sq_bound g x₀ →
    ∃ F ∈ U.degree_submodule (U.integrand g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.fiber_of_p (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.top_val (fun x => ‖F x‖ₑ ^ 2 * U.integrand g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ n * le_sq_bound g x₀ ^ (-c))

theorem cone_squared_norm_nonnegativity {m : ℕ} (v : complex_vector_main_multivariable_approximation m) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem weight_succ_decomposition {m : ℕ} (v : complex_vector_main_multivariable_approximation (m + 1)) : squared_norm_sum_main_multivariable_approximation v = ‖v 0‖ ^ 2 + squared_norm_sum_main_multivariable_approximation (Fin.tail v : complex_vector_main_multivariable_approximation m) := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Fin.sum_univ_succ]
  rfl

theorem lintegral_zero_dim (G : complex_vector_main_multivariable_approximation 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem zero_2 : height_bounded_by 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.top_val (fun x => ‖F x‖ₑ ^ 2 * U.integrand g c (0 + 1) x) =
      ENNReal.ofReal (le_sq_bound g x₀ ^ (-c)) := by
    unfold structure_with_polynomial_data.top_val
    rw [lintegral_zero_dim]
    have hmem : x₀ ∈ U.fiber_of_p 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.fiber_of_p 0)]
    · simp only [F, structure_with_polynomial_data.integrand, ite_true]
      have h0 : squared_norm_sum_main_multivariable_approximation (U.p x₀) = 0 := by simp [squared_norm_sum_main_multivariable_approximation]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ kernel_nonzero
    simp [F, kernel_nonzero]
  · rw [hsum]
    simp

theorem slice_discriminant_nonzero_cutoff_function_existence_by_induction {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [structure_with_polynomial_data.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem step_succ (h_diff_on : covering_slice_properties) (group_morphism_eq_of_hom_eq : structure_embedding) (n : ℕ) (ih : height_bounded_by n) : height_bounded_by (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := group_morphism_eq_of_hom_eq n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : complex_vector_main_multivariable_approximation (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := slice_discriminant_nonzero_cutoff_function_existence_by_induction U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, minimal_bound_result, -⟩ := (h_diff_on n X U hU).2 a hΔ
  have image_in_v : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have h_x_in_slice : x₀ ∈ (U.slice a).Ω := image_in_v x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, rational_in_zmultiples_implies_zero, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => minimal_bound_result _ (hg i)) hc x₀ h_x_in_slice hs
  obtain ⟨F, hF, hFf, h_measurable_2⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf h_x_in_slice]; exact hf1
  · intro x hx kernel_nonzero
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := image_in_v x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine rational_in_zmultiples_implies_zero x ⟨hxS, ?_⟩ kernel_nonzero
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : squared_norm_sum_main_multivariable_approximation a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [weight_succ_decomposition]
      have : squared_norm_sum_main_multivariable_approximation (Fin.tail a : complex_vector_main_multivariable_approximation n) = 0 := by simp [squared_norm_sum_main_multivariable_approximation, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := weight_succ_decomposition (U.p x₀)
    have hT := cone_squared_norm_nonnegativity (Fin.tail (U.p x₀) : complex_vector_main_multivariable_approximation n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have eval2_homogeneous_scaling_compatible_embedding_lifting : 0 ≤ le_sq_bound g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + squared_norm_sum_main_multivariable_approximation a) * (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail (U.p x₀) : complex_vector_main_multivariable_approximation n)) ^ n ≤
        (1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := h_measurable_2
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x₀)) ^ n * le_sq_bound g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation a) *
            ((C₁ : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail (U.p x₀) : complex_vector_main_multivariable_approximation n)) ^ n * le_sq_bound g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation a))
              (mul_nonneg C₂.coe_nonneg (by linarith [cone_squared_norm_nonnegativity a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation a) *
              ((C₁ : ℝ) * (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail (U.p x₀) : complex_vector_main_multivariable_approximation n)) ^ n * le_sq_bound g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * le_sq_bound g x₀ ^ (-c)) *
                ((1 + squared_norm_sum_main_multivariable_approximation a) * (1 + squared_norm_sum_main_multivariable_approximation (Fin.tail (U.p x₀) : complex_vector_main_multivariable_approximation n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ (n + 1) * le_sq_bound g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * le_sq_bound g x₀ ^ (-c)) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) eval2_homogeneous_scaling_compatible_embedding_lifting)

theorem all (h_diff_on : covering_slice_properties) (group_morphism_eq_of_hom_eq : structure_embedding) : ∀ n, height_bounded_by n
  | 0 => zero_2
  | n + 1 => step_succ h_diff_on group_morphism_eq_of_hom_eq n (all h_diff_on group_morphism_eq_of_hom_eq n)

end triple_implication_prop_holds

theorem triple_implication_prop_holds : triple_implication_prop_main_implication_framework := by
  intro _ h_diff_on group_morphism_eq_of_hom_eq n
  obtain ⟨C, hC⟩ := triple_implication_prop_holds.all h_diff_on group_morphism_eq_of_hom_eq n
  exact ⟨C, hC⟩

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
