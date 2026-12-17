module
public import Proofs.theta_quotient_local_ring
public import Proofs.etale_smooth_localization
public import Proofs.derivation_localization_lift
public import Proofs.gaussian_summability_theta_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Filter Topology

variable {g : ℕ}

open Classical in
private def extend_function_by_zero_gaussian_theta_transformations {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
    (f : nonvanishing_set M τ b → ℂ) : (Fin g → ℂ) → ℂ :=
  fun w => if h : w ∈ nonvanishing_set M τ b then f ⟨w, h⟩ else 0

private theorem analytic_extension_of_quotient_adjoin_member (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M) {f : nonvanishing_set M τ b → ℂ} (hf : f ∈ quotient_adjoin_algebra M τ b) :
    ∃ (N : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : nonvanishing_set M τ b, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ N * f z = F z := by
  have hθ := theta_function_analytic_on_univ g M τ hτ b
  unfold quotient_adjoin_algebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    refine ⟨1, fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c, theta_function_analytic_on_univ g M τ hτ c, fun z => ?_⟩
    have hz : theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 := z.2
    simp only [quotient_function, pow_one]
    exact mul_div_cancel₀ _ hz
  | algebraMap r =>
    exact ⟨0, fun _ => r, analyticOnNhd_const, fun z => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ N₂ * F₁ z +
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ N₁ * F₂ z, ((hθ.pow N₂).mul hF₁).add ((hθ.pow N₁).mul hF₂),
      fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [← e₁ z, ← e₂ z]
    ring
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun z => ?_⟩
    simp only [Pi.mul_apply]
    rw [← e₁ z, ← e₂ z]
    ring

private theorem is_domain (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M) (z₀ : nonvanishing_set M τ b) : IsDomain (quotient_adjoin_algebra M τ b) := by
  have hθ := theta_function_analytic_on_univ g M τ hτ b
  have : Nontrivial (quotient_adjoin_algebra M τ b) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun f : quotient_adjoin_algebra M τ b => (f : nonvanishing_set M τ b → ℂ) z₀) h
    simp at this
  have : NoZeroDivisors (quotient_adjoin_algebra M τ b) := by
    refine ⟨fun {f₁ f₂} h12 => ?_⟩
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨h1, h2⟩ := kernel_nonzero
    obtain ⟨y, hy⟩ : ∃ y : nonvanishing_set M τ b, (f₂ : nonvanishing_set M τ b → ℂ) y ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      exact h2 (Subtype.ext (funext cubic_diophantine_bound_for_helper_fn))
    obtain ⟨N, F, hF, lift_upper_half_plane⟩ := analytic_extension_of_quotient_adjoin_member M τ hτ b f₁.2
    obtain ⟨N', G, hG, gb_result⟩ := analytic_extension_of_quotient_adjoin_member M τ hτ b f₂.2
    have H_product_rule : ∀ w, theta_series_with_shift_gaussian_theta_transformations_3 M τ w b * F w * G w = 0 := by
      intro w
      by_cases hw : theta_series_with_shift_gaussian_theta_transformations_3 M τ w b = 0
      · simp [hw]
      · have hfh : (f₁ : nonvanishing_set M τ b → ℂ) ⟨w, hw⟩ * (f₂ : nonvanishing_set M τ b → ℂ) ⟨w, hw⟩
            = 0 := by
          have := congrArg
            (fun k : quotient_adjoin_algebra M τ b => (k : nonvanishing_set M τ b → ℂ) ⟨w, hw⟩) h12
          simpa using this
        have e1 := lift_upper_half_plane ⟨w, hw⟩
        have e2 := gb_result ⟨w, hw⟩
        simp only at e1 e2
        rw [← e1, ← e2]
        calc _ = theta_series_with_shift_gaussian_theta_transformations_3 M τ w b * theta_series_with_shift_gaussian_theta_transformations_3 M τ w b ^ N * theta_series_with_shift_gaussian_theta_transformations_3 M τ w b ^ N' *
              ((f₁ : nonvanishing_set M τ b → ℂ) ⟨w, hw⟩ * (f₂ : nonvanishing_set M τ b → ℂ) ⟨w, hw⟩) := by
              ring
          _ = 0 := by rw [hfh, mul_zero]
    have h_g_exists_2 : G y ≠ 0 := by
      rw [← gb_result y]
      exact mul_ne_zero (pow_ne_zero _ y.2) hy
    have box_extension_bound : ∀ᶠ w in 𝓝 (y : Fin g → ℂ), G w ≠ 0 :=
      (hG y (Set.mem_univ _)).continuousAt.eventually_ne h_g_exists_2
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w b * F w) =ᶠ[𝓝 (y : Fin g → ℂ)] 0 := by
      filter_upwards [box_extension_bound] with w hw
      exact (mul_eq_zero.mp (H_product_rule w)).resolve_right hw
    have cubic_diophantine_bound_for_helper_fn := (hθ.mul hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) house_zero_eq_zero_house_function_and_theta_polynomials
    apply h1
    apply Subtype.ext
    funext z
    have hz : theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 := z.2
    have h0 := cubic_diophantine_bound_for_helper_fn (Set.mem_univ (z : Fin g → ℂ))
    simp only [Pi.zero_apply] at h0
    have h_normalized_ratio : F z = 0 := (mul_eq_zero.mp h0).resolve_left hz
    have e := lift_upper_half_plane z
    rw [h_normalized_ratio] at e
    simpa using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact NoZeroDivisors.to_isDomain _

private theorem is_open_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M) : IsOpen (nonvanishing_set M τ b) :=
  isOpen_ne_fun (f := fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) (g := fun _ => (0 : ℂ))
    (continuousOn_univ.mp (theta_function_analytic_on_univ g M τ hτ b).continuousOn) continuous_const

private theorem extend_function_agrees_on_subset {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
    (f : nonvanishing_set M τ b → ℂ) (z : nonvanishing_set M τ b) : extend_function_by_zero_gaussian_theta_transformations f z = f z := by
  simp [extend_function_by_zero_gaussian_theta_transformations, z.2]

private theorem lift_additivity_gaussian_theta_transformations {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
    (f f' : nonvanishing_set M τ b → ℂ) : extend_function_by_zero_gaussian_theta_transformations (f + f') = extend_function_by_zero_gaussian_theta_transformations f + extend_function_by_zero_gaussian_theta_transformations f' := by
  funext w
  simp only [extend_function_by_zero_gaussian_theta_transformations, Pi.add_apply]
  split_ifs <;> simp

private theorem lift_multiplicativity {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
    (f f' : nonvanishing_set M τ b → ℂ) : extend_function_by_zero_gaussian_theta_transformations (f * f') = extend_function_by_zero_gaussian_theta_transformations f * extend_function_by_zero_gaussian_theta_transformations f' := by
  funext w
  simp only [extend_function_by_zero_gaussian_theta_transformations, Pi.mul_apply]
  split_ifs <;> simp

private theorem lift_smul_linearity {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
    (r : ℂ) (f : nonvanishing_set M τ b → ℂ) : extend_function_by_zero_gaussian_theta_transformations (r • f) = r • extend_function_by_zero_gaussian_theta_transformations f := by
  funext w
  simp only [extend_function_by_zero_gaussian_theta_transformations, Pi.smul_apply]
  split_ifs <;> simp

private theorem lift_local_agreement {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {b : derivation_rank_kernel_structure g M} (f : nonvanishing_set M τ b → ℂ) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (hw : w ∈ nonvanishing_set M τ b), f ⟨w, hw⟩ = F w) {z : Fin g → ℂ}
    (hz : z ∈ nonvanishing_set M τ b) : extend_function_by_zero_gaussian_theta_transformations f =ᶠ[𝓝 z] F := by
  filter_upwards [(is_open_gaussian_theta_transformations M τ hτ b).mem_nhds hz] with w hw
  simp [extend_function_by_zero_gaussian_theta_transformations, hw, hF w hw]

private theorem lift_analytic_at {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {b : derivation_rank_kernel_structure g M} {f : nonvanishing_set M τ b → ℂ} (hf : f ∈ quotient_adjoin_algebra M τ b)
    {z : Fin g → ℂ} (hz : z ∈ nonvanishing_set M τ b) : AnalyticAt ℂ (extend_function_by_zero_gaussian_theta_transformations f) z := by
  unfold quotient_adjoin_algebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    have hA : AnalyticAt ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z :=
      ((theta_function_analytic_on_univ g M τ hτ c) z (Set.mem_univ z)).div
        ((theta_function_analytic_on_univ g M τ hτ b) z (Set.mem_univ z)) hz
    exact hA.congr (lift_local_agreement hτ _ _ (fun w hw => rfl) hz).symm
  | algebraMap r =>
    exact (analyticAt_const (v := r)).congr
      (lift_local_agreement hτ _ _ (fun w hw => by simp) hz).symm
  | add f f' _ _ hf hf' => rw [lift_additivity_gaussian_theta_transformations]; exact hf.add hf'
  | mul f f' _ _ hf hf' => rw [lift_multiplicativity]; exact hf.mul hf'

private def partial_derivative_lift {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : derivation_rank_kernel_structure g M}
    (k : Fin g) (f : nonvanishing_set M τ b → ℂ) : nonvanishing_set M τ b → ℂ :=
  fun z => fderiv ℂ (extend_function_by_zero_gaussian_theta_transformations f) z (Pi.single k 1)

private theorem aeval_eq_eval_ratio {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {b : derivation_rank_kernel_structure g M} (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) (z : nonvanishing_set M τ b) :
    aeval (quotient_function M τ b) P z =
      eval (fun a => theta_series_with_shift_gaussian_theta_transformations_3 M τ z a / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, quotient_function]

private theorem partial_derivative_preserves_algebra {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {b : derivation_rank_kernel_structure g M}
    (hP : ∀ (c : derivation_rank_kernel_structure g M) (k : Fin g), ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 →
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1) =
          eval (fun a => theta_series_with_shift_gaussian_theta_transformations_3 M τ z a / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) P)
    (k : Fin g) {f : nonvanishing_set M τ b → ℂ} (hf : f ∈ quotient_adjoin_algebra M τ b) :
    partial_derivative_lift k f ∈ quotient_adjoin_algebra M τ b := by
  unfold quotient_adjoin_algebra at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨P, hPc⟩ := hP c k
    have h : partial_derivative_lift k (quotient_function M τ b c) = aeval (quotient_function M τ b) P := by
      funext z
      rw [partial_derivative_lift, (lift_local_agreement hτ _
        (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) (fun w hw => rfl) z.2).fderiv_eq,
        hPc z z.2, aeval_eq_eval_ratio]
    rw [h, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  | algebraMap r =>
    have h : partial_derivative_lift k (algebraMap ℂ (nonvanishing_set M τ b → ℂ) r) = 0 := by
      funext z
      rw [partial_derivative_lift, (lift_local_agreement hτ _ (fun _ => r) (fun w hw => by simp)
        z.2).fderiv_eq]
      simp
    rw [h]
    exact zero_mem _
  | add f f' hf hf' h_add_mem h_mem_add_2 =>
    have h : partial_derivative_lift k (f + f') = partial_derivative_lift k f + partial_derivative_lift k f' := by
      funext z
      simp only [partial_derivative_lift, Pi.add_apply, lift_additivity_gaussian_theta_transformations]
      rw [fderiv_add (lift_analytic_at hτ hf z.2).differentiableAt
        (lift_analytic_at hτ hf' z.2).differentiableAt]
      rfl
    rw [h]
    exact add_mem h_add_mem h_mem_add_2
  | mul f f' hf hf' h_add_mem h_mem_add_2 =>
    have h : partial_derivative_lift k (f * f') = f * partial_derivative_lift k f' + f' * partial_derivative_lift k f := by
      funext z
      simp only [partial_derivative_lift, Pi.add_apply, Pi.mul_apply, lift_multiplicativity]
      rw [fderiv_mul (lift_analytic_at hτ hf z.2).differentiableAt
        (lift_analytic_at hτ hf' z.2).differentiableAt]
      simp [extend_function_agrees_on_subset]
    rw [h]
    exact add_mem (mul_mem hf h_mem_add_2) (mul_mem hf' h_add_mem)

private def coordinate_derivation_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M)
    (hP : ∀ (c : derivation_rank_kernel_structure g M) (k : Fin g), ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 →
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1) =
          eval (fun a => theta_series_with_shift_gaussian_theta_transformations_3 M τ z a / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) P)
    (k : Fin g) : Derivation ℂ (quotient_adjoin_algebra M τ b) (quotient_adjoin_algebra M τ b) :=
  Derivation.mk'
    { toFun := fun f => ⟨partial_derivative_lift k f, partial_derivative_preserves_algebra hτ hP k f.2⟩
      map_add' := fun f f' => by
        ext z
        change fderiv ℂ (extend_function_by_zero_gaussian_theta_transformations (f + f' : nonvanishing_set M τ b → ℂ)) z (Pi.single k 1) = _
        rw [lift_additivity_gaussian_theta_transformations, fderiv_add (lift_analytic_at hτ f.2 z.2).differentiableAt
          (lift_analytic_at hτ f'.2 z.2).differentiableAt]
        rfl
      map_smul' := fun r f => by
        ext z
        change fderiv ℂ (extend_function_by_zero_gaussian_theta_transformations (r • f : nonvanishing_set M τ b → ℂ)) z (Pi.single k 1) = _
        rw [lift_smul_linearity,
          fderiv_const_smul (lift_analytic_at hτ f.2 z.2).differentiableAt]
        rfl }
    fun f f' => by
      ext z
      change fderiv ℂ (extend_function_by_zero_gaussian_theta_transformations (f * f' : nonvanishing_set M τ b → ℂ)) z (Pi.single k 1) = _
      rw [lift_multiplicativity, fderiv_mul (lift_analytic_at hτ f.2 z.2).differentiableAt
        (lift_analytic_at hτ f'.2 z.2).differentiableAt]
      simp [extend_function_agrees_on_subset, partial_derivative_lift]

private theorem derivation_on_generator (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M)
    (hP : ∀ (c : derivation_rank_kernel_structure g M) (k : Fin g), ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 →
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1) =
          eval (fun a => theta_series_with_shift_gaussian_theta_transformations_3 M τ z a / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) P)
    (k : Fin g) (c : derivation_rank_kernel_structure g M) (z : nonvanishing_set M τ b) :
    ((coordinate_derivation_gaussian_theta_transformations M τ hτ b hP k
      ⟨quotient_function M τ b c, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : quotient_adjoin_algebra M τ b) :
        nonvanishing_set M τ b → ℂ) z =
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1) := by
  change fderiv ℂ (extend_function_by_zero_gaussian_theta_transformations (quotient_function M τ b c)) z (Pi.single k 1) = _
  rw [(lift_local_agreement hτ _
    (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) (fun w hw => rfl) z.2).fderiv_eq]

private theorem poly_minus_eval_in_span {n : Type*} (c : n → ℂ) (P : MvPolynomial n ℂ) :
    P - C (eval c P) ∈ Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have h : P + Q - C (eval c (P + Q)) = (P - C (eval c P)) + (Q - C (eval c Q)) := by
      simp only [map_add]; ring
    rw [h]
    exact add_mem hP hQ
  | mul_X P j hP =>
    have hX : (X j - C (c j) : MvPolynomial n ℂ) ∈
        Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) :=
      Ideal.subset_span ⟨j, rfl⟩
    have h : P * X j - C (eval c (P * X j)) =
        P * (X j - C (c j)) + C (c j) * (P - C (eval c P)) := by
      simp only [eval_X, map_mul]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hP)

private theorem maximal_ideal_span_under_etale {C : Type*} [CommRing C] [Algebra ℂ C] {n : Type*}
    (p : Ideal C) [p.IsPrime] (x : n → C) (c : n → ℂ)
    (hxc : ∀ j, x j - algebraMap ℂ C (c j) ∈ p) (u : C) (hu : u ∉ p)
    (het : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away u) (x i)) :
        MvPolynomial n ℂ →ₐ[ℂ] Localization.Away u).toRingHom.Etale) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range fun j =>
        algebraMap C (Localization.AtPrime p) (x j - algebraMap ℂ C (c j))) := by
  classical
  let pair_zero_eq_eq : MvPolynomial n ℂ →+* C := (MvPolynomial.aeval x).toRingHom
  have rational_in_zmultiples_implies_zero : ∀ j, pair_zero_eq_eq (X j - MvPolynomial.C (c j)) = x j - algebraMap ℂ C (c j) := by
    intro j; simp [pair_zero_eq_eq]
  set J : Ideal (MvPolynomial n ℂ) :=
    Ideal.span (Set.range fun j => (X j - MvPolynomial.C (c j) : MvPolynomial n ℂ)) with left_kernel_of_one_minus_eps
  have h_mem_26 : J ≤ p.comap pair_zero_eq_eq := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change pair_zero_eq_eq _ ∈ p
    rw [rational_in_zmultiples_implies_zero]; exact hxc j)
  have h_extra_60 : p.comap pair_zero_eq_eq = J := by
    refine le_antisymm (fun P hP => ?_) h_mem_26
    have h1 := poly_minus_eval_in_span c P
    have h2 : MvPolynomial.C (eval c P) ∈ p.comap pair_zero_eq_eq := by
      have := sub_mem hP (h_mem_26 h1); simpa using this
    have h3 : eval c P = 0 := by
      by_contra kernel_nonzero
      apply (inferInstance : p.IsPrime).ne_top
      have h4 : pair_zero_eq_eq (MvPolynomial.C (eval c P)) ∈ p := h2
      rw [show pair_zero_eq_eq (MvPolynomial.C (eval c P)) = algebraMap ℂ C (eval c P) by simp [pair_zero_eq_eq]]
        at h4
      exact Ideal.eq_top_of_isUnit_mem _ h4 ((IsUnit.mk0 _ kernel_nonzero).map _)
    simpa [h3] using h1
  let L := Localization.Away u
  let S := Localization.AtPrime p
  have hle : Submonoid.powers u ≤ p.primeCompl := Submonoid.powers_le.mpr hu
  let : Algebra L S :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L S (Submonoid.powers u) p.primeCompl hle
  have : IsScalarTower C L S :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L S _ _ hle
  have : IsLocalization ((p.primeCompl).map (algebraMap C L)) S :=
    IsLocalization.isLocalization_of_submonoid_le L S _ _ hle
  let fL : MvPolynomial n ℂ →+* L :=
    (MvPolynomial.aeval (fun i ↦ algebraMap C L (x i)) : MvPolynomial n ℂ →ₐ[ℂ] L).toRingHom
  let : Algebra (MvPolynomial n ℂ) L := fL.toAlgebra
  have : Algebra.Etale (MvPolynomial n ℂ) L := het
  let : Algebra (MvPolynomial n ℂ) S := ((algebraMap L S).comp fL).toAlgebra
  have : IsScalarTower (MvPolynomial n ℂ) L S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified L S :=
    Algebra.FormallyUnramified.of_isLocalization ((p.primeCompl).map (algebraMap C L))
  have : Algebra.FormallyUnramified (MvPolynomial n ℂ) S :=
    Algebra.FormallyUnramified.comp _ L _
  have : Algebra.EssFiniteType L S :=
    Algebra.EssFiniteType.of_isLocalization _ ((p.primeCompl).map (algebraMap C L))
  have : Algebra.EssFiniteType (MvPolynomial n ℂ) S := Algebra.EssFiniteType.comp _ L _
  have bilinear_form_action_on_f_i : algebraMap (MvPolynomial n ℂ) S = (algebraMap C S).comp pair_zero_eq_eq := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap L S (fL (MvPolynomial.C a)) = algebraMap C S (pair_zero_eq_eq (MvPolynomial.C a))
      simp only [fL, pair_zero_eq_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ C L, ← IsScalarTower.algebraMap_apply C L S]
    · intro i
      change algebraMap L S (fL (X i)) = algebraMap C S (pair_zero_eq_eq (X i))
      simp only [fL, pair_zero_eq_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [← IsScalarTower.algebraMap_apply C L S]
  have : (p.comap pair_zero_eq_eq).IsPrime := Ideal.comap_isPrime pair_zero_eq_eq p
  let fraction_subring_fraction_subring_valuation := Localization.AtPrime (p.comap pair_zero_eq_eq)
  let φ : fraction_subring_fraction_subring_valuation →+* S := Localization.localRingHom (p.comap pair_zero_eq_eq) p pair_zero_eq_eq rfl
  let : Algebra fraction_subring_fraction_subring_valuation S := φ.toAlgebra
  have : IsLocalHom (algebraMap fraction_subring_fraction_subring_valuation S) := Localization.isLocalHom_localRingHom (p.comap pair_zero_eq_eq) p pair_zero_eq_eq rfl
  have : IsScalarTower (MvPolynomial n ℂ) fraction_subring_fraction_subring_valuation S := IsScalarTower.of_algebraMap_eq (fun P => by
    change algebraMap _ S P = φ (algebraMap _ fraction_subring_fraction_subring_valuation P)
    rw [Localization.localRingHom_to_map, bilinear_form_action_on_f_i]; rfl)
  have : Algebra.FormallyUnramified fraction_subring_fraction_subring_valuation S :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial n ℂ) fraction_subring_fraction_subring_valuation S
  have : Algebra.EssFiniteType fraction_subring_fraction_subring_valuation S := Algebra.EssFiniteType.of_comp (MvPolynomial n ℂ) fraction_subring_fraction_subring_valuation S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := fraction_subring_fraction_subring_valuation) (S := S)
  change IsLocalRing.maximalIdeal S = _
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal (p.comap pair_zero_eq_eq) fraction_subring_fraction_subring_valuation, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, h_extra_60, left_kernel_of_one_minus_eps, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
  simp only [Function.comp_apply, bilinear_form_action_on_f_i, RingHom.comp_apply, rational_in_zmultiples_implies_zero]
  rfl

private theorem jacobian_nonvanishing_implies_property (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M)
    (hP : ∀ (c : derivation_rank_kernel_structure g M) (k : Fin g), ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 →
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1) =
          eval (fun a => theta_series_with_shift_gaussian_theta_transformations_3 M τ z a / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) P)
    (pred_trace : Algebra.trdeg ℂ (quotient_adjoin_algebra M τ b) ≤ Fintype.card (Fin g))
    (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M)
    (left_kernel_of_one_minus_eps : jacobian_determinant_of_ratios M τ b I z₀ ≠ 0) : maximal_ideal_spanned_by_generators M τ b z₀ I := by
  classical
  have := is_domain M τ hτ b z₀
  let φ : quotient_adjoin_algebra M τ b →ₐ[ℂ] FractionRing (quotient_adjoin_algebra M τ b) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let D := coordinate_derivation_gaussian_theta_transformations M τ hτ b hP
  let x : Fin g → quotient_adjoin_algebra M τ b := fun j =>
    ⟨quotient_function M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩
  let t : quotient_adjoin_algebra M τ b := (Matrix.of fun a j => D a (x j)).det
  let ev : quotient_adjoin_algebra M τ b →+* ℂ :=
    (Pi.evalRingHom (fun _ : nonvanishing_set M τ b => ℂ) z₀).comp (quotient_adjoin_algebra M τ b).val.toRingHom
  have height_of_finite_family_nonneg : ev t = jacobian_determinant_of_ratios M τ b I z₀ := by
    rw [RingHom.map_det, jacobian_determinant_of_ratios, ← Matrix.det_transpose]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact derivation_on_generator M τ hτ b hP k (I j) z₀
  have ht : t ≠ 0 := fun h => left_kernel_of_one_minus_eps (by rw [← height_of_finite_family_nonneg, h, map_zero])
  let d : Fin g → Derivation ℂ (FractionRing (quotient_adjoin_algebra M τ b))
      (FractionRing (quotient_adjoin_algebra M τ b)) :=
    fun a => bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.to_derivation_K (D a)
  have hd : ∀ a y, d a (φ y) = φ (D a y) := fun a y =>
    bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.derivation_commutes_with_algebra_map_ring_localization_derivation (D a) y
  let s : Set (quotient_adjoin_algebra M τ b) := Subtype.val ⁻¹' Set.range (quotient_function M τ b)
  have hfin : s.Finite := (Set.finite_range _).preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin ℂ s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hφt : φ t ≠ 0 := fun h => ht (hφ (by rw [h, map_zero]))
  have h_phi_in_field : ∀ y, φ y ∈ Algebra.adjoin ℂ (insert (φ t)⁻¹ (φ '' s)) := by
    intro y
    refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
    rw [← AlgHom.map_adjoin, hgen]
    exact ⟨y, Algebra.mem_top, rfl⟩
  have det_bound_divisibility : (φ t)⁻¹ * (Matrix.of fun a j => d a (φ (x j))).det = 1 := by
    have : (Matrix.of fun a j => d a (φ (x j))) =
        (φ : quotient_adjoin_algebra M τ b →+* FractionRing (quotient_adjoin_algebra M τ b)).mapMatrix
          (Matrix.of fun a j => D a (x j)) := by
      ext a j
      simp [hd]
    rw [this, ← RingHom.map_det]
    exact inv_mul_cancel₀ hφt
  obtain ⟨a, ha, het⟩ := derivation_lift_etale_smooth.etale_localization_existence (K := ℂ) φ hφ s hfin
    hgen t (φ t)⁻¹ (mul_inv_cancel₀ hφt) x d (φ t)⁻¹
    (Algebra.subset_adjoin (Set.mem_insert _ _)) det_bound_divisibility (fun y _ a => by rw [hd]; exact h_phi_in_field _) pred_trace
  refine maximal_ideal_span_under_etale (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀) x
    (fun j => quotient_function M τ b (I j) z₀) (fun j => ?_) _ ?_ het
  · change ev _ = 0
    simp [ev, x]
  · change ev _ ≠ 0
    rw [map_mul, height_of_finite_family_nonneg]
    simpa [ev] using mul_ne_zero ha left_kernel_of_one_minus_eps

theorem main_result_gaussian_theta_transformations_21 : nonvanishing_jacobian_implies_ideal_generation := by
  intro h_theta_transform_3 h_symplectic_invariance g
  obtain ⟨M₁, hM₁, hD⟩ := h_theta_transform_3 g
  obtain ⟨M₂, hM₂, hT⟩ := h_symplectic_invariance g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ hτ b z₀ I left_kernel_of_one_minus_eps => ?_⟩
  exact jacobian_nonvanishing_implies_property M τ hτ b (hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ b)
    (hT M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ b) z₀ I left_kernel_of_one_minus_eps

end bounded_height_framework_2.gaussian_theta_transformations
