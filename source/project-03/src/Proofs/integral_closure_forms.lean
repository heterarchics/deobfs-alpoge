module
public import Proofs.smooth_adelic_approximation
public import Proofs.number_field_compositability
public import Proofs.abs_norm_valuation_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

open NumberField IsDedekindDomain Module Height

namespace integrality_norm_valuation_bounds

section subalgebra_extension_existence

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem zero_form_is_integral (O : Set K) : differential_form_generated_by L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem integral_form_add {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : differential_form_generated_by L O ω₁)
    (h₂ : differential_form_generated_by L O ω₂) : differential_form_generated_by L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem integral_form_smul {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : differential_form_generated_by L O ω) : differential_form_generated_by L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem integral_iff_valuation_condition_integrality_norm_valuation_bounds {R : Type} [CommRing R] [Algebra R L] {ω : ⋀[K]^g Ω[K⁄L]} {c : L} :
    c ∈ integral_form_conductor_set L R ω ↔ ∀ O, is_adic_ring_condition L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      differential_form_generated_by L O (algebraMap L K c • ω) :=
  Iff.rfl

end subalgebra_extension_existence

variable (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}

def integral_submodule_integrality_norm_valuation_bounds (ω : ⋀[K']^g Ω[K'⁄L']) : Submodule (𝓞 L') L' where
  carrier := integral_form_conductor_set L' (𝓞 L') ω
  zero_mem' := integral_iff_valuation_condition_integrality_norm_valuation_bounds.mpr fun O _ _ => by
    rw [map_zero, zero_smul]
    exact zero_form_is_integral _
  add_mem' := fun {c₁ c₂} h₁ h₂ => integral_iff_valuation_condition_integrality_norm_valuation_bounds.mpr fun O hO hR => by
    rw [map_add, add_smul]
    exact integral_form_add (integral_iff_valuation_condition_integrality_norm_valuation_bounds.mp h₁ O hO hR) (integral_iff_valuation_condition_integrality_norm_valuation_bounds.mp h₂ O hO hR)
  smul_mem' := fun r {c} h => integral_iff_valuation_condition_integrality_norm_valuation_bounds.mpr fun O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact integral_form_smul (fun x hx y hy => O.mul_mem hx hy) (hR r) (integral_iff_valuation_condition_integrality_norm_valuation_bounds.mp h O hO hR)

end integrality_norm_valuation_bounds

open integrality_norm_valuation_bounds in
public theorem integral_closure_namespace : integrality_norm_valuation_bounds := by
  intro g L K ι _ _ _ _ _ m y a N b hy ha hN hb _ h_nonzero_conductor h_main_estimate gauss_theta_result
  classical
  obtain ⟨n, hn, y', hy'⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ y' : ι → 𝓞 L, ∀ i, (y' i : L) = n * y i := by
    have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (y i))
    have hint : ∀ i, IsIntegral ℤ ((∏ j, Algebra.natDenominator (y j)) • y i) := fun i =>
      Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨_, Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero,
      fun i => ⟨_, hint i⟩, fun i => nsmul_eq_mul _ _⟩
  have scaled_bound_lower : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_intro_19 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_y_ne_zero_2 : y' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : (n : L) * y i = 0 := by
      rw [← hy' i, h]
      simp
    exact (mul_eq_zero.mp h').resolve_left scaled_bound_lower
  have hx0 : a * n ^ 2 * N ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ scaled_bound_lower)) h_intro_19
  set D : ℕ := finrank ℚ L with hD
  have discriminant_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ∀ t : ℝ, ∑ _s : L →+* ℂ, t = D * t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have hH : logHeight (fun i => (y' i : L)) = logHeight y := by
    rw [show (fun i => (y' i : L)) = (n : L) • y from funext fun i => by simp [hy' i],
      logHeight_smul_eq_logHeight y scaled_bound_lower]
  have hnorm : ∀ (s : L →+* ℂ) (z : L), ‖s (n * z)‖ = n * ‖s z‖ := fun s z => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have hA : ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y' i : L)‖) =
      D * Real.log n + ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) := by
    rw [← hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hy', hnorm]
    rw [← Real.mul_iSup_of_nonneg (Nat.cast_nonneg n), Real.log_mul (Nat.cast_ne_zero.mpr hn)
      (sup_norm_positive hy s).ne']
  have h_pair_2 : Real.log |((Algebra.norm ℚ (a * n ^ 2 * N) : ℚ) : ℝ)| =
      ∑ s : L →+* ℂ, Real.log ‖s a‖ + 2 * D * Real.log n + D * Real.log N := by
    rw [log_norm_sum_formula_integrality_norm_valuation_bounds hx0]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have e : ∀ s : L →+* ℂ, Real.log ‖s (a * n ^ 2 * N)‖ = Real.log ‖s a‖ + 2 * Real.log n + Real.log N := fun s => by
      have hsa : ‖s a‖ ≠ 0 := (norm_pos_iff.mpr ((map_ne_zero s).mpr ha)).ne'
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, Real.log_mul (mul_ne_zero hsa (pow_ne_zero _ hn'.ne')) hN'.ne',
        Real.log_mul hsa (pow_ne_zero _ hn'.ne'), Real.log_pow]
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, hcard]
    ring
  have h_deformation := log_absNorm_span_formula h_y_ne_zero_2
  have h_sum_le_sum : ∑ s : L →+* ℂ, Real.log ‖s a‖ - 2 * ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) + D * Real.log b ≤
      ∑ s : L →+* ℂ, Real.log (m.embedding_weight_integral s).toReal / 2 := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => gauss_theta_result s
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard] at this
    exact this
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := base_change_transfer.ramsey_and h_nonzero_conductor h_main_estimate
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, c_nonneg_x⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have hj : algebraMap L L' = b₀.comp a₀ := rfl
  have h_step : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  have omega1_relation : integral_submodule_integrality_norm_valuation_bounds L' K' (m.canonical_kahler_generator L' K') ≠ ⊥ := fun h =>
    c_nonneg_x ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  have hM : ∀ c ∈ integral_submodule_integrality_norm_valuation_bounds L' K' (m.canonical_kahler_generator L' K'), ∀ w : HeightOneSpectrum (𝓞 L'), ∃ i,
      w.valuation L' (c * algebraMap L L' (a * n ^ 2 * N)) ≤ w.valuation L' (algebraMap L L' (y' i)) ^ 2 := by
    intro c hc w
    obtain ⟨i, hi⟩ := hS c hc (b₀.comp a₀) h_step w
    refine ⟨i, ?_⟩
    have e₁ : c * algebraMap L L' (a * n ^ 2 * N) = c * (b₀.comp a₀) (a * N) * algebraMap L L' n ^ 2 := by
      rw [hj]
      simp only [map_mul, map_pow]
      ring
    have e₂ : algebraMap L L' (y' i) = (b₀.comp a₀) (y i) * algebraMap L L' n := by
      rw [hy' i, map_mul, mul_comm, hj]
    rw [e₁, e₂, map_mul (w.valuation L') (c * _), map_mul (w.valuation L') ((b₀.comp a₀) (y i)), mul_pow,
      map_pow]
    gcongr
  obtain ⟨I, hI0, hIM, h_choose_witness_3⟩ := fractional_ideal_abs_norm_lower_bound h_y_ne_zero_2 hx0 _ omega1_relation hM
  refine ⟨I, hI0, congrArg (fun S : Submodule (𝓞 L') L' => (S : Set L')) hIM, ?_⟩
  have hfin : (finrank ℚ L' : ℝ) = D * finrank L L' := by
    rw [hD, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have h_cast_ne_zero : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  set A := ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖)
  set spectral_height_and_semilinear_maps := ∑ s : L →+* ℂ, Real.log ‖s a‖
  have hX : (2 * A - 2 * logHeight y - spectral_height_and_semilinear_maps - D * Real.log N) / D ≤
      Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' := by
    rw [hfin, div_le_div_iff₀ discriminant_pos (mul_pos discriminant_pos h_cast_ne_zero)]
    rw [h_deformation, hA, hH, h_pair_2] at h_choose_witness_3
    nlinarith
  have hY : (spectral_height_and_semilinear_maps - 2 * A + D * Real.log b) / D ≤ (∑ s : L →+* ℂ, Real.log (m.embedding_weight_integral s).toReal / 2) / D :=
    div_le_div_of_nonneg_right h_sum_le_sum discriminant_pos.le
  have key : (2 * A - 2 * logHeight y - spectral_height_and_semilinear_maps - D * Real.log N) / D + (spectral_height_and_semilinear_maps - 2 * A + D * Real.log b) / D =
      -(2 * logHeight y / D + Real.log N - Real.log b) := by
    field_simp
    ring
  linarith

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
