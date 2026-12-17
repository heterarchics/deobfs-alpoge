import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition.polynomial_growth_bounds_2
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

theorem holomorphic_composition_continuous (f_is_additive : entropy_admissibility) {Y : Type} [TopologicalSpace Y] {k : ℕ} {U : structure_with_polynomial_data X n}
    {V : structure_with_polynomial_data Y k} {ι : Y → X} (hU : U.valid_branch_chart) (hV : V.valid_branch_chart) (hι : ContinuousOn ι V.Ω)
    (hmaps : MapsTo ι V.Ω U.Ω) (hypothesis_name : ∀ i, V.polynomial_growth_holomorphic fun y => U.p (ι y) i) {f : X → ℂ}
    (hf : U.polynomial_growth_holomorphic f) : V.polynomial_growth_holomorphic (f ∘ ι) := by
  have extension_with_nonvanishing := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU
  have theta_abelian_variety_heights := f_is_additive.weakly_differentiable_of_norm_bounded k Y V hV
  have non_splitting_chain : V.holomorphic_on_chart (f ∘ ι) := by
    intro O τ hτ ξ hξ
    have o_in_nhds_2 : O ∈ 𝓝 ξ := hτ.1.mem_nhds hξ
    have hx : ι (τ ξ) ∈ U.Ω := hmaps (hτ.2.2 ξ hξ).1
    obtain ⟨O', ρ, hρ, h_not_in_o, h_aeval_zero_12, h_third_component_6⟩ := (extension_with_nonvanishing.2.2.2.2.1 f).1 hf.1 _ hx
    have hloc := extension_with_nonvanishing.2.2.2.1 O' ρ hρ _ h_not_in_o
    rw [h_aeval_zero_12] at hloc
    have hcont : ContinuousAt (ι ∘ τ) ξ :=
      (hι.comp hτ.2.1 fun η hη => (hτ.2.2 η hη).1).continuousAt o_in_nhds_2
    have htend : Tendsto (ι ∘ τ) (𝓝 ξ) (𝓝[U.Ω] (ι (τ ξ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [o_in_nhds_2] with η hη using hmaps (hτ.2.2 η hη).1
    have heq : ∀ᶠ η in 𝓝 ξ, ρ (U.p (ι (τ η))) = ι (τ η) := htend.eventually hloc
    have hpd : DifferentiableAt ℂ (fun η => U.p (ι (τ η))) ξ :=
      differentiableAt_pi.2 fun i => ((hypothesis_name i).1 O τ hτ).differentiableAt o_in_nhds_2
    have hfd : DifferentiableAt ℂ (f ∘ ρ) (U.p (ι (τ ξ))) := h_third_component_6.differentiableAt (hρ.1.mem_nhds h_not_in_o)
    refine ((hfd.comp ξ hpd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [heq] with η hη
    simp only [Function.comp_apply, hη]
  have hD : V.polynomial_growth_holomorphic fun y => MvPolynomial.eval (U.p (ι y)) U.Δ :=
    mvpoly_eval_preserves_differentiability f_is_additive hV (fun i y => U.p (ι y) i) hypothesis_name U.Δ
  have witt_vector_unit_2 : V.polynomial_growth_holomorphic (fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ :=
    theta_abelian_variety_heights.2.2.2.2.1 _ hD fun y hy => hU.2.1 _ (hmaps hy)
  obtain ⟨b, C, hC⟩ := hf.2
  have analytic_at_squared_norm : has_polynomial_growth_bound V fun y => 1 + squared_norm_sum_main_multivariable_approximation (U.p (ι y)) :=
    (has_polynomial_growth_bound.const V zero_le_one).add (has_polynomial_growth_bound.growth_bound_finset_sum Finset.univ _ fun i _ =>
      (has_polynomial_growth_bound.growth_bound_norm_of_function (hypothesis_name i)).pow (fun _ _ => norm_nonneg _) 2)
  have hB : has_polynomial_growth_bound V fun y => ‖(fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ y‖ ^ b *
      (max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1))) :=
    ((has_polynomial_growth_bound.growth_bound_norm_of_function witt_vector_unit_2).pow (fun _ _ => norm_nonneg _) b).mul
      ((has_polynomial_growth_bound.const V (le_max_right C 0)).mul
        (analytic_at_squared_norm.pow (fun y _ => zero_le_one.trans (one_le_one_plus_norm_bound _)) _)
        fun y _ => pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _)
      fun y _ => mul_nonneg (le_max_right C 0) (pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _)
  refine has_polynomial_growth_bound.weakly_differentiable_of_norm_bounded non_splitting_chain (hB.mono fun y hy => ?_)
  have hΔ : MvPolynomial.eval (U.p (ι y)) U.Δ ≠ 0 := hU.2.1 _ (hmaps hy)
  have h := hC (ι y) (hmaps hy)
  have hs0 : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1)) :=
    pow_nonneg (zero_le_one.trans (one_le_one_plus_norm_bound _)) _
  have hD0 : 0 < ‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ := norm_pos_iff.2 hΔ
  simp only [Pi.inv_apply, norm_inv, Function.comp_apply]
  calc ‖f (ι y)‖ = (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖⁻¹) ^ b *
        (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ ^ b * ‖f (ι y)‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
          (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition.polynomial_growth_bounds_2
