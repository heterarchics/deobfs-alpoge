import Proofs.multiplicity_chart_invariance

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {n : ℕ}

private lemma one_le_one_plus_norm_bound (v : complex_vector_main_multivariable_approximation n) : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma component_norm_le_bound (v : complex_vector_main_multivariable_approximation n) (i : Fin n) : ‖v i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation v := by
  have h : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma mv_poly_eval_growth_bound_discriminant_height_main (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : complex_vector_main_multivariable_approximation n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (component_norm_le_bound ξ i) _
    _ = (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (one_le_one_plus_norm_bound ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def has_polynomial_growth_bound (W : structure_with_polynomial_data X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (W.p x)) ^ b

private lemma has_polynomial_growth_bound.mono {W : structure_with_polynomial_data X n} {φ ψ : X → ℝ} (hφ : has_polynomial_growth_bound W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : has_polynomial_growth_bound W ψ := by
  obtain ⟨a, b, C, valuation_compat_4, hC⟩ := hφ
  exact ⟨a, b, C, valuation_compat_4, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma has_polynomial_growth_bound.const (W : structure_with_polynomial_data X n) {c : ℝ} (hc : 0 ≤ c) :
    has_polynomial_growth_bound W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma has_polynomial_growth_bound.mul {W : structure_with_polynomial_data X n} {φ ψ : X → ℝ} (hφ : has_polynomial_growth_bound W φ)
    (hψ : has_polynomial_growth_bound W ψ) (psi_zero_eq : ∀ x ∈ W.Ω, 0 ≤ ψ x) : has_polynomial_growth_bound W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, valuation_compat_4, hC⟩ := hφ
  obtain ⟨a', b', C', map_alg_ne_zero, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg valuation_compat_4 map_alg_ne_zero, fun x hx => ?_⟩
  have hs := zero_le_one.trans (one_le_one_plus_norm_bound (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + squared_norm_sum_main_multivariable_approximation (W.p x)) ^ b) * (C' * (1 + squared_norm_sum_main_multivariable_approximation (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (psi_zero_eq x hx))
          (mul_nonneg valuation_compat_4 (pow_nonneg hs _))
    _ = C * C' * (1 + squared_norm_sum_main_multivariable_approximation (W.p x)) ^ (b + b') := by ring

private lemma has_polynomial_growth_bound.pow {W : structure_with_polynomial_data X n} {φ : X → ℝ} (hφ : has_polynomial_growth_bound W φ)
    (phi_bound : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : has_polynomial_growth_bound W fun x => φ x ^ k := by
  induction k with
  | zero => exact has_polynomial_growth_bound.mono (has_polynomial_growth_bound.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact has_polynomial_growth_bound.mono (has_polynomial_growth_bound.mul ih hφ phi_bound) fun x _ => le_of_eq (pow_succ _ _)

private lemma has_polynomial_growth_bound.add {W : structure_with_polynomial_data X n} {φ ψ : X → ℝ} (hφ : has_polynomial_growth_bound W φ)
    (hψ : has_polynomial_growth_bound W ψ) : has_polynomial_growth_bound W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := mv_poly_eval_growth_bound_discriminant_height_main W.Δ
  obtain ⟨a, b, C, valuation_compat_4, hC⟩ := hφ
  obtain ⟨a', b', C', map_alg_ne_zero, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := one_le_one_plus_norm_bound (W.p x)
  have hs0 : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + squared_norm_sum_main_multivariable_approximation (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg valuation_compat_4 (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) valuation_compat_4)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg map_alg_ne_zero (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) map_alg_ne_zero)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma has_polynomial_growth_bound.growth_bound_finset_sum {W : structure_with_polynomial_data X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, has_polynomial_growth_bound W (φ i)) : has_polynomial_growth_bound W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact has_polynomial_growth_bound.mono (has_polynomial_growth_bound.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine has_polynomial_growth_bound.mono (has_polynomial_growth_bound.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma has_polynomial_growth_bound.growth_bound_norm_of_function {W : structure_with_polynomial_data X n} {g : X → ℂ} (hg : W.polynomial_growth_holomorphic g) :
    has_polynomial_growth_bound W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _)

private lemma has_polynomial_growth_bound.weakly_differentiable_of_norm_bounded {W : structure_with_polynomial_data X n} {f : X → ℂ} (hf : W.holomorphic_on_chart f)
    (hb : has_polynomial_growth_bound W fun x => ‖f x‖) : W.polynomial_growth_holomorphic f := by
  obtain ⟨K, hK0, hK⟩ := mv_poly_eval_growth_bound_discriminant_height_main W.Δ
  obtain ⟨a, b, C, valuation_compat_4, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := one_le_one_plus_norm_bound (W.p x)
  have hs0 : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + squared_norm_sum_main_multivariable_approximation (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg valuation_compat_4 (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) valuation_compat_4)

private lemma mvpoly_eval_preserves_differentiability (f_is_additive : entropy_admissibility) {W : structure_with_polynomial_data X n} (hW : W.valid_branch_chart) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.polynomial_growth_holomorphic (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.polynomial_growth_holomorphic fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := f_is_additive.weakly_differentiable_of_norm_bounded n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

private lemma inverse_differentiable_on_subset (f_is_additive : entropy_admissibility) {U V T : structure_with_polynomial_data X n} {J : X → ℂ}
    (hU : U.valid_branch_chart) (hV : U.graded_automorphism V J) (hT : U.graded_automorphism T 1) (h_cd_positive : T.p = U.p)
    (h_quad_relation : T.Ω ⊆ V.Ω) : V.graded_automorphism T fun x => (J x)⁻¹ := by
  have hVs : V.valid_branch_chart := hV.1
  have hTs : T.valid_branch_chart := hT.1
  obtain ⟨h, hh, h_extra_bound_6, hypothesis_name⟩ := hV.2.2.1
  have hUV : ∀ f, U.polynomial_growth_holomorphic f → V.polynomial_growth_holomorphic f := hV.2.2.2.1
  have j_squared_eq_neg_one : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have h_extra_52 := hV.2.2.2.2.2.2
  obtain ⟨g, hg, h_is_open_biunion, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.polynomial_growth_holomorphic f → T.polynomial_growth_holomorphic f := hT.2.2.2.1
  have poly_exists : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [h_extra_bound_6] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (poly_exists x (h_quad_relation hx)).1
  have LU := f_is_additive.weakly_differentiable_of_norm_bounded n X U hU
  have LT := f_is_additive.weakly_differentiable_of_norm_bounded n X T hTs
  have extension_with_nonvanishing := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU
  have multilinear_form_from_zmod_data := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X V hVs
  have hpU : ∀ i, U.polynomial_growth_holomorphic fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have h_pullback_eq : ∀ (O : Set (complex_vector_main_multivariable_approximation n)) (ρ : complex_vector_main_multivariable_approximation n → X), U.local_section O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη rho_eta_identity
    have o_in_nhds : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have h_div_case : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt o_in_nhds
    have kernel_nonzero : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [o_in_nhds, h_div_case.continuousAt.eventually_ne (poly_exists _ rho_eta_identity).2] with ζ hζ hζ'
      rw [h_extra_bound_6]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨pull_preserves_finite_type, hfi, h_subgroup⟩ := hypothesis_name i
    have h_intro_19 : DifferentiableAt ℂ (pull_preserves_finite_type ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt o_in_nhds
    refine (h_intro_19.mul (h_div_case.inv (poly_exists _ rho_eta_identity).2)).congr_of_eventuallyEq ?_
    filter_upwards [kernel_nonzero] with ζ hζ
    show _ = pull_preserves_finite_type (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (poly_exists _ hζ).2 (h_subgroup _ hζ)
  have hpT : ∀ i, T.polynomial_growth_holomorphic fun x => V.p x i := by
    intro i
    obtain ⟨pull_preserves_finite_type, hfi, h_subgroup⟩ := hypothesis_name i
    have hinv : T.polynomial_growth_holomorphic h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (poly_exists x (h_quad_relation hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT pull_preserves_finite_type hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← h_subgroup x (h_quad_relation hx), mul_inv_cancel_right₀ (poly_exists x (h_quad_relation hx)).2]
  have mem_v : ∀ f, V.polynomial_growth_holomorphic f → T.polynomial_growth_holomorphic f := by
    intro f hf
    have non_splitting_chain : T.holomorphic_on_chart f := by
      intro O σ hσ ξ hξ
      have phi_u : U.local_section O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← h_cd_positive]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := h_quad_relation (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, h_obtain_result_2, h_sum_elim, hfτ⟩ := (multilinear_form_from_zmod_data.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have sigma_tendsto : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => h_quad_relation (hσ.2.2 ζ hζ).1⟩
      have aeval_height_bound_height_valuation_bounds : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := multilinear_form_from_zmod_data.2.2.2.1 O' τ hτ (V.p (σ ξ)) h_obtain_result_2
        rw [h_sum_elim] at hl
        exact sigma_tendsto.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds h_obtain_result_2)).comp ξ (h_pullback_eq O σ phi_u ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [aeval_height_bound_height_valuation_bounds] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine has_polynomial_growth_bound.weakly_differentiable_of_norm_bounded non_splitting_chain ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have h_ne_zero_right : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (h_quad_relation hx)
    have hΔ : T.polynomial_growth_holomorphic (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (mvpoly_eval_preserves_differentiability f_is_additive hTs (fun i x => V.p x i) hpT V.Δ) h_ne_zero_right
    have hs : has_polynomial_growth_bound T fun x => 1 + squared_norm_sum_main_multivariable_approximation (V.p x) :=
      has_polynomial_growth_bound.add (has_polynomial_growth_bound.const T zero_le_one)
        (has_polynomial_growth_bound.growth_bound_finset_sum Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          has_polynomial_growth_bound.pow (has_polynomial_growth_bound.growth_bound_norm_of_function (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := has_polynomial_growth_bound.mul
      (has_polynomial_growth_bound.pow (has_polynomial_growth_bound.growth_bound_norm_of_function hΔ) (fun _ _ => norm_nonneg _) a)
      (has_polynomial_growth_bound.mul (has_polynomial_growth_bound.const T (abs_nonneg C))
        (has_polynomial_growth_bound.pow hs (fun x _ => zero_le_one.trans (one_le_one_plus_norm_bound _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _)
    refine has_polynomial_growth_bound.mono hb fun x hx => ?_
    have hD := h_ne_zero_right x hx
    have hx' := hC x (h_quad_relation hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [h_cd_positive]⟩⟩, mem_v,
    LT.2.2.2.2.1 J (mem_v J hV.2.2.2.2.1) (fun x hx => j_squared_eq_neg_one x (h_quad_relation hx)),
    fun x hx => inv_ne_zero (j_squared_eq_neg_one x (h_quad_relation hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨h_quad_relation hx, ?_⟩, fun hx => ?_⟩
    · rw [h_is_open_biunion] at hx
      exact hx.2
    · rw [h_is_open_biunion]
      exact ⟨(poly_exists x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ threshold_3
    have hxV : σ ξ ∈ V.Ω := h_quad_relation threshold_3
    obtain ⟨O', ρ, hρ, h_obtain_result_2, h_aeval_zero_12, -⟩ :=
      (extension_with_nonvanishing.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (poly_exists _ hxV).1
    have h_rho_in_omega : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [h_aeval_zero_12]; exact hxV
    have h_exists_f : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := h_pullback_eq O' ρ hρ _ h_obtain_result_2 h_rho_in_omega
    have det_bound_divisibility : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := h_extra_52 O' ρ hρ _ h_obtain_result_2 h_rho_in_omega
      rwa [h_aeval_zero_12] at hj
    have h_log_height_bound_10 : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have sigma_tendsto : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (poly_exists _ (hσ.2.2 ζ hζ).1).1⟩
    have aeval_height_bound_height_valuation_bounds : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := extension_with_nonvanishing.2.2.2.1 O' ρ hρ (U.p (σ ξ)) h_obtain_result_2
      rw [h_aeval_zero_12] at hl
      filter_upwards [sigma_tendsto.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ h_nhds
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ h_nhds).2
    have fiber_product_construction := ((h_exists_f.hasFDerivAt.comp ξ h_log_height_bound_10.hasFDerivAt).congr_of_eventuallyEq aeval_height_bound_height_valuation_bounds.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, fiber_product_construction, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [h_cd_positive]
    show _ = (J (σ ξ))⁻¹
    rw [← det_bound_divisibility]
    exact eq_inv_of_mul_eq_one_right h1

theorem reduced_basis_triple_implication : box_twist_len_implies_extended_basis_chain := by
  intro f_is_additive n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, h_extra_bound_6, -⟩ := hV.2.2.1
  obtain ⟨h', hh', h_witness_64, -⟩ := hV'.2.2.1
  have LU := f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1
  have extension_with_nonvanishing := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  have kernel_nonzero : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [h_extra_bound_6] at hx₀
    rw [h_witness_64] at hx'
    have h_second_component_14 := (extension_with_nonvanishing.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (h_second_component_14 hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (extension_with_nonvanishing.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, h_cd_positive, h_threshold_le_t⟩, -⟩ := f_is_additive.local_chart_refinement_2 n X U (h * h') hU (LU.2.1 h h' hh hh').2 kernel_nonzero
  obtain ⟨g, -, h_is_open_biunion, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [h_is_open_biunion] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, h_cd_positive,
    inverse_differentiable_on_subset f_is_additive hU.1 hV hT h_cd_positive fun x hx => ?_,
    inverse_differentiable_on_subset f_is_additive hU.1 hV' hT h_cd_positive fun x hx => ?_⟩
  · rw [h_extra_bound_6]; exact ⟨hTU x hx, left_ne_zero_of_mul (h_threshold_le_t x hx)⟩
  · rw [h_witness_64]; exact ⟨hTU x hx, right_ne_zero_of_mul (h_threshold_le_t x hx)⟩

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
