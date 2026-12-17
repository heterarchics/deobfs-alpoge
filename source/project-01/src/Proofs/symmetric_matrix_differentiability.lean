module
public import Proofs.jacobian_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def weighted_matrix_entry_gaussian_theta_transformations (Δ : Matrix (Fin g) (Fin g) ℂ) : upper_triangle_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then Δ p.1.1 p.1.1 / 2 else Δ p.1.1 p.1.2

private theorem symmetric_pair_indicator (p : upper_triangle_indices g) (i j : Fin g) :
    symmetric_single_entry_matrix p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [symmetric_single_entry_matrix, Matrix.single_apply]

private theorem sum_symm_basis_decomposition {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, weighted_matrix_entry_gaussian_theta_transformations Δ p • symmetric_single_entry_matrix p = Δ := by
  ext i j
  rw [Matrix.sum_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [weighted_matrix_entry_gaussian_theta_transformations, symmetric_pair_indicator, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ _ kernel_nonzero
      simp only [Matrix.smul_apply, symmetric_pair_indicator, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
      · rintro ⟨rfl, rfl⟩
        exact kernel_nonzero rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [weighted_matrix_entry_gaussian_theta_transformations, symmetric_pair_indicator]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ _ kernel_nonzero
      simp only [Matrix.smul_apply, symmetric_pair_indicator, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact kernel_nonzero rfl
      · rintro ⟨rfl, rfl⟩
        exact kernel_nonzero rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [weighted_matrix_entry_gaussian_theta_transformations, symmetric_pair_indicator, h.ne, h.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ kernel_nonzero
      simp only [Matrix.smul_apply, symmetric_pair_indicator, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact kernel_nonzero rfl
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
    · simp

private theorem period_map_differentiable_nearby (hs : local_smoothness_prop) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (z₀ w : Fin g → ℂ) {μ₀ : ℂ}
    (h₀ : symmetric_positive_definite_complex_matrix (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, symmetric_positive_definite_complex_matrix (τ₀ + μ • Δ) ∧ ∀ c : derivation_rank_kernel_structure g M,
      DifferentiableAt ℂ (fun ν => theta_series_with_shift_gaussian_theta_transformations_3 M (τ₀ + ν • Δ) (z₀ + ν • w) c) μ := by
  obtain ⟨ε, hε0, hε, hθ⟩ := hs g M _ h₀
  let T : ℂ → (upper_triangle_indices g → ℂ) × (Fin g → ℂ) := fun ν => ((ν - μ₀) • weighted_matrix_entry_gaussian_theta_transformations Δ, z₀ + ν • w)
  have eventually_near_zero : ∀ ν, tau_deformation_by_basis (τ₀ + μ₀ • Δ) (T ν).1 = τ₀ + ν • Δ := by
    intro ν
    have e : ∑ p, ((ν - μ₀) • weighted_matrix_entry_gaussian_theta_transformations Δ) p • symmetric_single_entry_matrix p = (ν - μ₀) • Δ := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, sum_symm_basis_decomposition hΔ]
    change τ₀ + μ₀ • Δ + ∑ p, ((ν - μ₀) • weighted_matrix_entry_gaussian_theta_transformations Δ) p • symmetric_single_entry_matrix p = _
    rw [e, sub_smul]
    abel
  have hT : Differentiable ℂ T := by
    intro ν
    exact (((differentiableAt_id).sub_const μ₀).smul_const _).prodMk
      ((differentiableAt_const _).add ((differentiableAt_id).smul_const _))
  have hO : IsOpen (Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have valuation_subring_integral : T μ₀ ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    simp [T, hε0]
  filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds valuation_subring_integral)] with ν hν
  refine ⟨?_, fun c => ?_⟩
  · rw [← eventually_near_zero]
    exact hε _ (by simpa using (Set.mem_prod.1 hν).1)
  · have hd := ((hθ c).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hν)
    refine (hd.comp ν (hT ν)).congr_of_eventuallyEq (Eventually.of_forall fun ν' => ?_)
    change _ = theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis (τ₀ + μ₀ • Δ) (T ν').1) (T ν').2 c
    rw [eventually_near_zero]

private theorem aeval_differentiable {σ : Type} {x : ℂ → σ → ℂ} {μ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun ν => x ν i) μ) (P : MvPolynomial σ ℂ) :
    DifferentiableAt ℂ (fun ν => aeval (x ν) P) μ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx i)

private def evaluation_map_gaussian_theta_transformations_2 (M : ℕ) (s r : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (s • eval_tau_at_c M τ) (r • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)

private theorem perturbation_preserves_property_and_differentiability (hs : local_smoothness_prop) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (s₀ s₁ r₀ r₁ : ℂ) (z₀ w : Fin g → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) {μ₀ : ℂ}
    (h₀ : symmetric_positive_definite_complex_matrix (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, symmetric_positive_definite_complex_matrix (τ₀ + μ • Δ) ∧ DifferentiableAt ℂ (fun ν => aeval
      (evaluation_map_gaussian_theta_transformations_2 M (s₀ + ν * s₁) (r₀ + ν * r₁) (τ₀ + ν • Δ) (z₀ + ν • w)) P) μ := by
  filter_upwards [period_map_differentiable_nearby hs M hΔ z₀ w h₀,
    period_map_differentiable_nearby hs M hΔ 0 0 h₀] with μ hμ hμ'
  refine ⟨hμ.1, aeval_differentiable (fun i => ?_) P⟩
  rcases i with c | c
  · have := ((differentiableAt_const s₀).add ((differentiableAt_id).mul_const s₁)).mul (hμ'.2 c)
    simp only [smul_zero, add_zero] at this
    exact this
  · have := ((differentiableAt_const r₀).add ((differentiableAt_id).mul_const r₁)).mul (hμ.2 c)
    exact this

private theorem positive_definite_set_convex {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : τ₀.IsSymm)
    (hΔ : Δ.IsSymm) : Convex ℝ {μ : ℂ | symmetric_positive_definite_complex_matrix (τ₀ + μ • Δ)} := by
  intro a ha b hb u v hu ratio_le_sum_cross huv
  refine ⟨h_tau0_nonneg.add (hΔ.smul _), ?_⟩
  have e : (τ₀ + (u • a + v • b) • Δ).map Complex.im =
      u • (τ₀ + a • Δ).map Complex.im + v • (τ₀ + b • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re]
    linear_combination (-(τ₀ i j).im) * huv
  rw [e]
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv
    subst huv
    simpa using hb.2
  · exact (ha.2.smul hu').add_posSemidef (hb.2.posSemidef.smul ratio_le_sum_cross)

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 : symmetric_positive_definite_complex_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem smoothness_implies_primality_instance : smoothness_implies_primality := by
  intro hs g M
  have hmem : ∀ {s r : ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}, symmetric_positive_definite_complex_matrix τ →
      evaluation_map_gaussian_theta_transformations_2 M s r τ z ∈ parametric_solution_set g M := fun {s r τ z} hτ => ⟨τ, hτ, z, s, r, rfl⟩
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) ∈
        vanishing_ideal_gaussian_theta_transformations_2 g M := htop ▸ Submodule.mem_top
    simp only [vanishing_ideal_gaussian_theta_transformations_2, mem_vanishingIdeal_iff] at h1
    simpa using h1 _ (hmem (s := 0) (r := 0) (z := 0) imaginary_unit_matrix_property_gaussian_theta_transformations_2)
  · rw [or_iff_not_imp_left]
    intro hP
    simp only [vanishing_ideal_gaussian_theta_transformations_2, mem_vanishingIdeal_iff, not_forall] at hP hPQ ⊢
    obtain ⟨x₁, ⟨τ₁, hτ₁, z₁, s₁, r₁, rfl⟩, hx₁⟩ := hP
    rintro x ⟨τ, hτ, z, s, r, rfl⟩
    have hΔ : (τ - τ₁).IsSymm := hτ.1.sub hτ₁.1
    let L : ℂ → derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ := fun ν =>
      evaluation_map_gaussian_theta_transformations_2 M (s₁ + ν * (s - s₁)) (r₁ + ν * (r - r₁)) (τ₁ + ν • (τ - τ₁))
        (z₁ + ν • (z - z₁))
    let D : Set ℂ := {μ | symmetric_positive_definite_complex_matrix (τ₁ + μ • (τ - τ₁))}
    have hL : ∀ (R : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) μ, μ ∈ D →
        ∀ᶠ ν in 𝓝 μ, ν ∈ D ∧ DifferentiableAt ℂ (fun ν => aeval (L ν) R) ν :=
      fun R μ h => perturbation_preserves_property_and_differentiability hs M hΔ s₁ (s - s₁) r₁ (r - r₁) z₁ (z - z₁) R h
    have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun μ h => (hL Q μ h).mono fun _ h => h.1
    have h_diff_on_aeval : DifferentiableOn ℂ (fun ν => aeval (L ν) Q) D :=
      fun μ h => (hL Q μ h).self_of_nhds.2.differentiableWithinAt
    have h0 : (0 : ℂ) ∈ D := by simpa [D] using hτ₁
    have h1 : (1 : ℂ) ∈ D := by simpa [D] using hτ
    have aeval_homogeneous_scaling_independence_valuation : (fun ν => aeval (L ν) Q) =ᶠ[𝓝 0] 0 := by
      have kernel_nonzero : ∀ᶠ ν in 𝓝 (0 : ℂ), aeval (L ν) P ≠ 0 :=
        (hL P 0 h0).self_of_nhds.2.continuousAt.eventually_ne (by simpa [L, evaluation_map_gaussian_theta_transformations_2] using hx₁)
      filter_upwards [kernel_nonzero, hD.mem_nhds h0] with ν hν membership_proof
      have h := hPQ (L ν) (hmem membership_proof)
      rw [map_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hν
    have h := (h_diff_on_aeval.analyticOnNhd hD).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (positive_definite_set_convex hτ₁.1 hΔ).isPreconnected h0 aeval_homogeneous_scaling_independence_valuation h1
    simpa [L, evaluation_map_gaussian_theta_transformations_2] using h

end bounded_height_framework_2.gaussian_theta_transformations
