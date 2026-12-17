import Proofs.galois_prime_count_linnik
import Proofs.zeta_frobenius_hypotheses

set_option autoImplicit false
noncomputable section
namespace prime_ideal_norm_bounds
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma abs_norm_span_principal (R : ℕ) : Ideal.absNorm (Ideal.span {(R : 𝓞 K)}) = R ^ Module.finrank ℚ K := by
  have h : (R : 𝓞 K) = algebraMap ℤ (𝓞 K) (R : ℤ) := by simp
  rw [Ideal.absNorm_span_singleton, h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

lemma prime_at_least_two (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

lemma few_optimal_unfold (R : ℕ) (hR : R ≠ 0) (B : Finset (HeightOneSpectrum (𝓞 K))) (hB : ∀ v ∈ B, (R : 𝓞 K) ∈ v.asIdeal) :
    2 ^ B.card ≤ R ^ Module.finrank ℚ K := by
  have hd : ∏ v ∈ B, v.asIdeal ∣ Ideal.span {(R : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ (fun v boolean_component_weight => Ideal.dvd_span_singleton.mpr (hB v boolean_component_weight))
    intro v _ w _ hvw
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)))
  have h2 := map_dvd (Ideal.absNorm (S := 𝓞 K)) hd
  rw [map_prod, abs_norm_span_principal] at h2
  refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hR)) h2)
  exact Finset.pow_card_le_prod B _ 2 (fun v _ => prime_at_least_two v)

lemma exists_equiv_height_one_spectrum (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    m ≠ 0 → (m : 𝓞 K) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  refine induction_on_primes (motive := fun m : ℕ => m ≠ 0 → (m : 𝓞 K) ∈ v.asIdeal →
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal) ?_ ?_ ?_ m
  · intro h; exact absurd rfl h
  · intro _ h
    exact absurd ((Ideal.eq_top_iff_one _).mpr (by simpa using h)) v.isPrime.ne_top
  · intro p a hp ih h0 h
    rw [Nat.cast_mul] at h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact ⟨p, hp, h⟩
    · exact ih (fun ha => h0 (by rw [ha, mul_zero])) h

lemma sq_le_pow_three (v : HeightOneSpectrum (𝓞 K)) (h : ¬ (Ideal.absNorm v.asIdeal).Prime) :
    ∃ p : ℕ, 0 < p ∧ p ^ 2 ≤ Ideal.absNorm v.asIdeal ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have h2 := prime_at_least_two v
  obtain ⟨p, hp, boolean_component_weight⟩ := exists_equiv_height_one_spectrum v _ (by omega) (Ideal.absNorm_mem v.asIdeal)
  have hd := map_dvd (Ideal.absNorm (S := 𝓞 K)) (Ideal.dvd_span_singleton.mpr boolean_component_weight)
  rw [abs_norm_span_principal] at hd
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨p, hp.pos, ?_, boolean_component_weight⟩
  rw [hf] at h h2 ⊢
  refine Nat.pow_le_pow_right hp.pos ?_
  rcases f with _ | _ | f
  · simp at h2
  · exact absurd (by simpa using hp) h
  · omega

lemma x_minus_two_over_log_x_upper_bound {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ invariant_function_structure.alternating_bilinear_trace_nondegenerate x := by
  have hc : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro t ht
      have := ht.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ : ℝ => 1 / Real.log x)
    (g := fun t : ℝ => 1 / Real.log t) hx intervalIntegrable_const hc.intervalIntegrable (fun t ht =>
      one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at h
  exact h

lemma gaussian_lower_bound {G : Type} [Group G] [Finite G] (σ : G) : 1 ≤ invariant_function_structure.conjugacy_class_density σ * Nat.card G := by
  have h0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  unfold invariant_function_structure.conjugacy_class_density
  rw [div_mul_cancel₀ _ h0.ne']
  have : 0 < {τ | IsConj σ τ}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ, IsConj.refl σ⟩
  exact_mod_cast this

lemma B_bound (S : Set (HeightOneSpectrum (𝓞 K))) (r : ℕ) (hr : 0 < r) (z : ℝ) (hz : 1 ≤ z)
    (h : ∀ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ≤ z ^ 2 → (Ideal.absNorm v.asIdeal).Prime → Ideal.absNorm v.asIdeal ∣ r) :
    (invariant_function_structure.height_one_spectrum_counting S (z ^ 2) : ℝ) ≤ 2 * (Module.finrank ℚ K * (Real.log r + z * Real.log z)) := by
  have hlr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_l_zero : 0 ≤ Real.log z := Real.log_nonneg hz
  have norm_nonneg_z : 0 ≤ z := by linarith
  unfold invariant_function_structure.height_one_spectrum_counting
  by_cases hf : {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ z ^ 2}.Finite
  swap
  · rw [Set.Infinite.ncard hf]
    push_cast
    positivity
  rw [Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ⌊z⌋₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by rw [hy]; exact Nat.le_floor (by simpa using hz)
  have hyz : (y : ℝ) ≤ z := by rw [hy]; exact Nat.floor_le norm_nonneg_z
  have hF := few_optimal_unfold (K := K) (r * y.factorial) (mul_ne_zero hr.ne' y.factorial_ne_zero) hf.toFinset (by
    intro v boolean_component_weight
    obtain ⟨hS, hN⟩ := hf.mem_toFinset.mp boolean_component_weight
    rw [Nat.cast_mul]
    by_cases hp : (Ideal.absNorm v.asIdeal).Prime
    · obtain ⟨t, ht⟩ := h v hS hN hp
      refine Ideal.mul_mem_right _ _ ?_
      rw [ht, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    · obtain ⟨p, hp0, hp2, h_selector_def⟩ := sq_le_pow_three v hp
      have h1 : (p : ℝ) ^ 2 ≤ z ^ 2 := le_trans (by exact_mod_cast hp2) hN
      have h2 : (p : ℝ) ≤ z := (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) norm_nonneg_z two_ne_zero).mp h1
      have h3 : p ≤ y := by rw [hy]; exact Nat.le_floor h2
      obtain ⟨t, ht⟩ := Nat.dvd_factorial hp0 h3
      refine Ideal.mul_mem_left _ _ ?_
      rw [ht, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ h_selector_def)
  have hG : 2 ^ hf.toFinset.card ≤ (r * y ^ y) ^ Module.finrank ℚ K :=
    hF.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r (Nat.factorial_le_pow y)) _)
  have hR : (2 : ℝ) ^ hf.toFinset.card ≤ ((r : ℝ) * (y : ℝ) ^ y) ^ Module.finrank ℚ K := by exact_mod_cast hG
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy1
  have hL := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow, Real.log_mul hr'.ne' (by positivity), Real.log_pow] at hL
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : (y : ℝ) * Real.log y ≤ z * Real.log z :=
    mul_le_mul hyz (Real.log_le_log hy' hyz) (Real.log_natCast_nonneg y) norm_nonneg_z
  have h4 : (Module.finrank ℚ K : ℝ) * (Real.log r + y * Real.log y) ≤ Module.finrank ℚ K * (Real.log r + z * Real.log z) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h5 : (hf.toFinset.card : ℝ) * (1 / 2) ≤ hf.toFinset.card * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

lemma rational_num_bound {T n d a l : ℝ} (hT : 3 ≤ T) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ T) (hd : d ≤ T) (ha0 : 0 ≤ a) (ha : a ≤ T) (h_last_bound_4 : 0 < l)
    (hl : l ≤ T) : 2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l)) < ((T ^ 12) ^ 2 - 2) / (24 * l) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  rw [lt_div_iff₀ (by positivity)]
  have h1 : 2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l)) ≤
      2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T)) := by gcongr
  have h2 : (2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l))) * (24 * l) ≤
      (2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T))) * (24 * T) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  refine h2.trans_lt ?_
  have g_inverse_lipschitz : T ^ 3 ≤ T ^ 15 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have monomial_le_g : T ^ 14 ≤ T ^ 15 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have e0 : 1 ≤ T ^ 15 := one_le_pow₀ analytic_approx_3
  have bilinear_vanishing_main_implication : (3 : ℝ) ^ 9 ≤ T ^ 9 := pow_le_pow_left₀ (by norm_num) hT 9
  have h_pow_le_11 : (3 : ℝ) ^ 9 * T ^ 15 ≤ T ^ 9 * T ^ 15 := mul_le_mul_of_nonneg_right bilinear_vanishing_main_implication (by positivity)
  have idempotent_commutes_with_a : (2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T))) * (24 * T) =
      48 * T ^ 3 + 48 * T ^ 14 + 1728 * T ^ 15 := by ring
  have prime_bound : (T ^ 12) ^ 2 = T ^ 9 * T ^ 15 := by ring
  rw [idempotent_commutes_with_a, prime_bound]
  norm_num at h_pow_le_11
  linarith

theorem good_index_implies_submatrix_isomorphism (H : invariant_function_structure.galois_prime_count_error_bound 2) : zeta_frobenius_hypotheses.arc_relation_property := by
  intro K L _ _ _ _ _ _ σ r hr
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2 := ⟨_, rfl⟩
  rw [← hT]
  have hn : (1 : ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have ha : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have implies_chain_step : 3 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have hz : T ≤ T ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : (2 : ℝ) ≤ (T ^ 12) ^ 2 := by nlinarith
  have h_last_bound_4 : 0 < Real.log T := Real.log_pos (by linarith)
  have hl : Real.log T ≤ T := by have := Real.log_le_sub_one_of_pos valuation_subring_integral; linarith
  by_contra hno
  have hc := B_bound (invariant_function_structure.arith_frob_set σ) r hr (T ^ 12) (by linarith) (by
    rintro v ⟨Q, hQ, hu, -, hF⟩ hN hp
    by_contra hpr
    refine hno ⟨_, Q, hp, hpr, hQ, by rw [hu], hF, ?_⟩
    rw [← pow_mul] at hN
    exact hN)
  have hC := (abs_le.mp (H K L σ _ hx)).1
  have h_one_le_pow_10 := x_minus_two_over_log_x_upper_bound hx
  have nonvanishing_log_representation : Real.log ((T ^ 12) ^ 2) = 24 * Real.log T := by
    rw [← pow_mul, Real.log_pow]; norm_num
  have imaginary_part_lower : Real.log (T ^ 12) = 12 * Real.log T := by
    rw [Real.log_pow]; norm_num
  rw [Real.sqrt_sq (by positivity), nonvanishing_log_representation] at hC
  rw [nonvanishing_log_representation] at h_one_le_pow_10
  rw [imaginary_part_lower] at hc
  unfold invariant_function_structure.log_discriminant_langlands_hecke_rh at hC
  have hN := rational_num_bound (n := Module.finrank ℚ L) (d := Real.log |(discr L : ℝ)|) (a := Real.log r) implies_chain_step (by linarith) (by linarith)
    (by linarith) ha (by linarith) h_last_bound_4 hl
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hδ := gaussian_lower_bound σ
  rw [IsGalois.card_aut_eq_finrank] at hδ
  have hmul : (Module.finrank ℚ K : ℝ) * Module.finrank K L = Module.finrank ℚ L := by
    exact_mod_cast Module.finrank_mul_finrank ℚ K L
  have hg : (0 : ℝ) ≤ Module.finrank K L := Nat.cast_nonneg _
  generalize invariant_function_structure.conjugacy_class_density σ = δ at hC hδ
  generalize (invariant_function_structure.height_one_spectrum_counting (invariant_function_structure.arith_frob_set σ) ((T ^ 12) ^ 2) : ℝ) = c at hC hc
  generalize invariant_function_structure.alternating_bilinear_trace_nondegenerate ((T ^ 12) ^ 2) = I at hC h_one_le_pow_10
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * T ^ 12 * (Real.log |(discr L : ℝ)| + Module.finrank ℚ L * (24 * Real.log T)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.log r + T ^ 12 * (12 * Real.log T) := ⟨_, rfl⟩
  have h_w_nonneg : 0 ≤ W := by rw [hW]; positivity
  rw [← hE, ← hW] at hN
  rw [← hW] at hc
  have h1 : δ * (I - E) ≤ c := by rw [hE]; linarith
  have h2 : 2 * (Module.finrank ℚ L * W) < I - E := by linarith
  have h3 : 0 ≤ I - E := le_trans (by positivity) h2.le
  have h4 : 1 * (I - E) ≤ δ * Module.finrank K L * (I - E) := mul_le_mul_of_nonneg_right hδ h3
  have h5 : δ * (I - E) * Module.finrank K L ≤ 2 * (Module.finrank ℚ K * W) * Module.finrank K L :=
    mul_le_mul_of_nonneg_right (h1.trans hc) hg
  rw [← hmul] at h2
  nlinarith

end prime_ideal_norm_bounds
