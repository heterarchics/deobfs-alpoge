import Proofs.integral_trace_approximation

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.integral_divisor_ideal_approximation
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

def integral_divisor_ideal (x : F) : Ideal (𝓞 F) where
  carrier := {s | integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s : F) * x)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro i
    obtain ⟨m, hm⟩ := ha i
    obtain ⟨n, hn⟩ := hb i
    refine ⟨m + n, ?_⟩
    simp only [id] at hm hn ⊢
    push_cast
    rw [add_mul, add_mul, map_add, hm, hn]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro i
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    intro i
    obtain ⟨m, hm⟩ := hs (c * i)
    refine ⟨m, ?_⟩
    simp only [id, smul_eq_mul] at hm ⊢
    push_cast at hm ⊢
    rw [← hm]
    congr 1
    ring

lemma mem_integral_divisor_ideal_iff {x : F} {s : 𝓞 F} :
    s ∈ integral_divisor_ideal x ↔ integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s : F) * x) := Iff.rfl

lemma integrality_sub {x y : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) x)
    (hy : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) y) : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

lemma integral_divisor_ideal_mul_add_le (x y : F) : integral_divisor_ideal x * integral_divisor_ideal (x + y) ≤ integral_divisor_ideal y := by
  rw [Ideal.mul_le]
  intro r hr s hs
  have h1 : r * s ∈ integral_divisor_ideal x := Ideal.mul_mem_right s _ hr
  have h2 : r * s ∈ integral_divisor_ideal (x + y) := Ideal.mul_mem_left _ r hs
  rw [mem_integral_divisor_ideal_iff] at h1 h2 ⊢
  have h3 := integrality_sub h2 h1
  rwa [show ((r * s : 𝓞 F) : F) * (x + y) - ((r * s : 𝓞 F) : F) * x =
    ((r * s : 𝓞 F) : F) * y by ring] at h3

lemma padic_norm_lower_bound_padic_norm_bounds_and_embeddings {z : F} (hz : z ≠ 0) {J : Ideal (𝓞 F)} (left_kernel_of_one_minus_eps : J ≠ ⊥)
    (hle : J ≤ integral_divisor_ideal z) :
    1 ≤ |(Algebra.norm ℚ z : ℝ)| * (Ideal.absNorm J : ℝ) * |(discr F : ℝ)| := by
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with eq_i_def
  have hI : I ≠ 0 := by
    rw [eq_i_def, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact left_kernel_of_one_minus_eps
  have ht : ∀ a ∈ I, Algebra.trace ℚ F (z * a) ∈ (algebraMap ℤ ℚ).range := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
    obtain ⟨m, hm⟩ := (hle hs) 1
    refine ⟨m, ?_⟩
    rw [eq_intCast, ← hm]
    change Algebra.trace ℚ F ((s : F) * z * ((1 : 𝓞 F) : F)) = Algebra.trace ℚ F (z * (s : F))
    congr 1
    rw [show ((1 : 𝓞 F) : F) = 1 from rfl, mul_one, mul_comm]
  have hmem : z ∈ FractionalIdeal.dual ℤ ℚ I :=
    (FractionalIdeal.mem_dual hI).2 (by simpa [Algebra.traceForm_apply] using ht)
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I ≤
      FractionalIdeal.dual ℤ ℚ 1 :=
    (FractionalIdeal.le_dual_iff ℤ ℚ hI).1 (FractionalIdeal.spanSingleton_le_iff_mem.2 hmem)
  have hd := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have kernel_nonzero : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hX : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≤ 1 := by
    calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * ↑(differentIdeal ℤ (𝓞 F)) := by gcongr
      _ = 1 := by rw [hd, mul_inv_cancel₀ kernel_nonzero]
  obtain ⟨P, hP⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hX
  have h_log_height_nonneg_4 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hI) ?_
    · rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    · rw [hd]
      exact inv_ne_zero kernel_nonzero
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact h_log_height_nonneg_4 (by rw [← hP]; simp)
  have h4 : (1 : ℚ) ≤ Ideal.absNorm P :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP0)
  rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hP, map_mul, map_mul,
    FractionalIdeal.absNorm_span_singleton, eq_i_def, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)] at h4
  have h5 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ z| * (Ideal.absNorm J : ℚ) *
      ((discr F).natAbs : ℚ) : ℚ) : ℝ) := by exact_mod_cast h4
  simpa [Nat.cast_natAbs] using h5

def counting_estimate_sieve (R ε D : ℝ) (g y : F) : Prop := integral_divisor_ideal y ≠ ⊥ ∧
  Real.log (Ideal.absNorm (integral_divisor_ideal y)) +
    ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D

lemma approximation_existence_integral_divisor_ideal_approximation {g : F} {R ε D : ℝ} (h : ideal_log_sum_bound g R ε D) :
    ∃ y, counting_estimate_sieve R ε D g y := by
  obtain ⟨y, I, hI, hmem, hle⟩ := h
  have h_eq_integral_divisor : I = integral_divisor_ideal y := Ideal.ext fun s => (hmem s).trans mem_integral_divisor_ideal_iff.symm
  subst h_eq_integral_divisor
  exact ⟨y, hI, hle⟩

lemma le_exp_pos_log (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := by
        rw [Real.exp_le_exp, Real.posLog_def]
        exact le_max_right _ _

lemma scaled_le_exp_pos_log {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    t ≤ ε / R * Real.exp (Real.posLog (R * t / ε)) := by
  have h := le_exp_pos_log (R * t / ε)
  calc t = ε / R * (R * t / ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma closed_under_subtraction_integral_divisor_ideal_approximation {x y : F} (hx : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) x)
    (hy : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) y) : integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

lemma quantity_identities {D : ℝ} (hD : 2 * log_three_times_bound_plus_house F + 5 ≤ D) :
    0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧ 0 ≤ Real.log (3 * approximation_constant F) ∧ 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F + 5 ≤ D ∧
      2 * Real.log (3 * approximation_constant F) + 5 ≤ D := by
  have h1 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have h2 : 0 ≤ Real.log (3 * approximation_constant F) := by
    apply Real.log_nonneg
    unfold approximation_constant
    have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
    have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp h1
    have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith [mul_le_mul modular_difference_expression_derivative he zero_le_one (by positivity)]
  have hds : log_three_times_bound_plus_house F = Real.log (3 * approximation_constant F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := rfl
  exact ⟨h1, h2, by linarith, by linarith⟩

lemma approximation_additive_integral_divisor_ideal_approximation {D ε : ℝ} (hD : 2 * log_three_times_bound_plus_house F + 5 ≤ D) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    {g₁ g₂ y₁ y₂ y₃ : F} (h₁ : counting_estimate_sieve (Real.exp (7 * D)) ε D g₁ y₁)
    (h₂ : counting_estimate_sieve (Real.exp (7 * D)) ε D g₂ y₂) (h₃ : counting_estimate_sieve (Real.exp (7 * D)) ε D (g₁ + g₂) y₃) :
    y₃ = y₁ + y₂ := by
  obtain ⟨hf₁, hf₂, obtain_extra, d_bound⟩ := quantity_identities hD
  obtain ⟨hI₁, hb₁⟩ := h₁
  obtain ⟨hI₂, hb₂⟩ := h₂
  obtain ⟨hI₃, hd3⟩ := h₃
  set R := Real.exp (7 * D) with r_def
  have hR : 0 < R := Real.exp_pos _
  by_contra kernel_nonzero
  set z := y₃ - y₁ - y₂ with hz
  have norm_nonneg_z : z ≠ 0 := fun h => kernel_nonzero (by rw [hz] at h; linear_combination h)
  have j_squared_eq_neg_one : integral_divisor_ideal y₁ * integral_divisor_ideal y₂ * integral_divisor_ideal y₃ ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, Ideal.mul_eq_bot]
    tauto
  have hle : integral_divisor_ideal y₁ * integral_divisor_ideal y₂ * integral_divisor_ideal y₃ ≤ integral_divisor_ideal z := by
    intro s hs
    have h_mem_divisor_ideal_prod : s ∈ integral_divisor_ideal y₁ * integral_divisor_ideal y₂ :=
      Ideal.mul_le_left (I := integral_divisor_ideal y₁ * integral_divisor_ideal y₂) (J := integral_divisor_ideal y₃) hs
    have e1 : s ∈ integral_divisor_ideal y₁ := Ideal.mul_le_left (I := integral_divisor_ideal y₁) (J := integral_divisor_ideal y₂) h_mem_divisor_ideal_prod
    have e2 : s ∈ integral_divisor_ideal y₂ := Ideal.mul_le_right (I := integral_divisor_ideal y₁) (J := integral_divisor_ideal y₂) h_mem_divisor_ideal_prod
    have phi_preserves_sum_condition : s ∈ integral_divisor_ideal y₃ :=
      Ideal.mul_le_right (I := integral_divisor_ideal y₁ * integral_divisor_ideal y₂) (J := integral_divisor_ideal y₃) hs
    rw [mem_integral_divisor_ideal_iff] at e1 e2 phi_preserves_sum_condition ⊢
    rw [hz, mul_sub, mul_sub]
    exact closed_under_subtraction_integral_divisor_ideal_approximation (closed_under_subtraction_integral_divisor_ideal_approximation phi_preserves_sum_condition e1) e2
  have ideal_restriction_norm_bound := padic_norm_lower_bound_padic_norm_bounds_and_embeddings norm_nonneg_z j_squared_eq_neg_one hle
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hw : ∀ w : InfinitePlace F, Real.log (w z) ≤ Real.log 3 + Real.log ε - 7 * D +
      (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
        Real.posLog (R * w (g₁ + g₂ - y₃) / ε)) := by
    intro w
    have hwz : 0 < w z := InfinitePlace.pos_iff.mpr norm_nonneg_z
    have e : z = (g₁ - y₁) + (g₂ - y₂) - (g₁ + g₂ - y₃) := by rw [hz]; ring
    have distance_triangle_ineq : w z ≤ w (g₁ - y₁) + w (g₂ - y₂) + w (g₁ + g₂ - y₃) := by
      rw [← InfinitePlace.norm_embedding_eq w z, ← InfinitePlace.norm_embedding_eq w (g₁ - y₁),
        ← InfinitePlace.norm_embedding_eq w (g₂ - y₂),
        ← InfinitePlace.norm_embedding_eq w (g₁ + g₂ - y₃), e,
        map_sub w.embedding ((g₁ - y₁) + (g₂ - y₂)), map_add]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    set p₁ := Real.posLog (R * w (g₁ - y₁) / ε)
    set p₂ := Real.posLog (R * w (g₂ - y₂) / ε)
    set p₃ := Real.posLog (R * w (g₁ + g₂ - y₃) / ε)
    have q₁ : 0 ≤ p₁ := Real.posLog_nonneg
    have q₂ : 0 ≤ p₂ := Real.posLog_nonneg
    have q₃ : 0 ≤ p₃ := Real.posLog_nonneg
    have k₁ : Real.exp p₁ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₂ : Real.exp p₂ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₃ : Real.exp p₃ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have h_nonneg_ratio_2 : 0 ≤ ε / R := by positivity
    have homogeneous_poly_norm_bound_variety_ideal_tools : w z ≤ 3 * (ε / R) * Real.exp (p₁ + p₂ + p₃) := by
      have a₁ := scaled_le_exp_pos_log (t := w (g₁ - y₁)) hR hε
      have a₂ := scaled_le_exp_pos_log (t := w (g₂ - y₂)) hR hε
      have a₃ := scaled_le_exp_pos_log (t := w (g₁ + g₂ - y₃)) hR hε
      have b₁ := mul_le_mul_of_nonneg_left k₁ h_nonneg_ratio_2
      have b₂ := mul_le_mul_of_nonneg_left k₂ h_nonneg_ratio_2
      have b₃ := mul_le_mul_of_nonneg_left k₃ h_nonneg_ratio_2
      linarith
    calc Real.log (w z) ≤ Real.log (3 * (ε / R) * Real.exp (p₁ + p₂ + p₃)) :=
          Real.log_le_log hwz homogeneous_poly_norm_bound_variety_ideal_tools
      _ = Real.log 3 + Real.log ε - 7 * D + (p₁ + p₂ + p₃) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_mul (by norm_num) (by positivity), Real.log_div hε.ne' hR.ne', r_def,
            Real.log_exp]
          ring
  have hnorm : Real.log |(Algebra.norm ℚ z : ℝ)| =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) := by
    have hp : ∏ w : InfinitePlace F, w z ^ w.mult = |(Algebra.norm ℚ z : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm]
      push_cast
      rfl
    rw [← hp, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr norm_nonneg_z).ne')]
    simp only [Real.log_pow]
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) +
        ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ - y₁) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₂ - y₂) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log 3 + Real.log ε - 7 * D +
          (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
            Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_nonzero_conductor]
  have valuation_bound_submodule : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (0 : ℝ) < Ideal.absNorm I := fun I hI =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
  have h_log_norm_eq_2 : Real.log (Ideal.absNorm (integral_divisor_ideal y₁ * integral_divisor_ideal y₂ * integral_divisor_ideal y₃)) =
      Real.log (Ideal.absNorm (integral_divisor_ideal y₁)) +
      Real.log (Ideal.absNorm (integral_divisor_ideal y₂)) + Real.log (Ideal.absNorm (integral_divisor_ideal y₃)) := by
    rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (valuation_bound_submodule _ hI₁) (valuation_bound_submodule _ hI₂)).ne' (valuation_bound_submodule _ hI₃).ne',
      Real.log_mul (valuation_bound_submodule _ hI₁).ne' (valuation_bound_submodule _ hI₂).ne']
  have discr_nonzero : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have h_log_nonneg_15 : Real.log |(discr F : ℝ)| = (finrank ℚ F : ℝ) * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    field_simp
  have hz' : (0 : ℝ) < |(Algebra.norm ℚ z : ℝ)| := by
    apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr norm_nonneg_z)
  have h_log_nonneg_19 : 0 ≤ Real.log |(Algebra.norm ℚ z : ℝ)| +
      Real.log (Ideal.absNorm (integral_divisor_ideal y₁ * integral_divisor_ideal y₂ * integral_divisor_ideal y₃)) +
      Real.log |(discr F : ℝ)| := by
    rw [← Real.log_mul hz'.ne' (valuation_bound_submodule _ j_squared_eq_neg_one).ne',
      ← Real.log_mul (mul_pos hz' (valuation_bound_submodule _ j_squared_eq_neg_one)).ne' discr_nonzero.ne']
    exact Real.log_nonneg ideal_restriction_norm_bound
  have h_witness_61 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_log_nonpos : Real.log ε ≤ 0 := Real.log_nonpos hε.le epsilon_minus_one_mem
  have hK : Real.log 3 + Real.log ε - 7 * D + 3 * D + normalized_log_discriminant_algebraic_number_theory_minkowski F < 0 := by linarith
  have h_log_le_linear := mul_neg_of_pos_of_neg hd hK
  have exp_nilpotent_intertiner : (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D + 3 * D + normalized_log_discriminant_algebraic_number_theory_minkowski F) =
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) + 3 * ((finrank ℚ F : ℝ) * D) +
        (finrank ℚ F : ℝ) * normalized_log_discriminant_algebraic_number_theory_minkowski F := by ring
  linarith

lemma ideal_pow_inf_le_pow_inf (P Q : Ideal (𝓞 F)) (n : ℕ) : P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hG : P ⊔ Q = ⊥
  · have hP : P = ⊥ := le_bot_iff.mp (hG ▸ le_sup_left)
    exact (inf_le_left.trans ((Ideal.pow_le_self hn.ne').trans (le_of_eq hP))).trans bot_le
  have h_min_spec : P ⊔ Q ≠ 0 := by rwa [Ideal.zero_eq_bot]
  obtain ⟨P', hP'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : P ≤ P ⊔ Q)
  obtain ⟨Q', hQ'⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Q ≤ P ⊔ Q)
  have hcop : P' ⊔ Q' = ⊤ := by
    have h1 : (P ⊔ Q) * (P' ⊔ Q') = (P ⊔ Q) * ⊤ := by
      rw [Ideal.mul_sup, ← hP', ← hQ', Ideal.mul_top]
    exact mul_left_cancel₀ h_min_spec h1
  have hX : P ^ n ⊓ Q ^ n ≤ (P ⊔ Q) ^ n := inf_le_left.trans (Ideal.pow_right_mono le_sup_left n)
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hX
  have h_gap_strict : (P ⊔ Q) ^ n ≠ 0 := pow_ne_zero _ h_min_spec
  have h_intro_15 : C ≤ P' ^ n := by
    have h2 : (P ⊔ Q) ^ n * P' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hP']
      exact Ideal.dvd_iff_le.mpr inf_le_left
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left h_gap_strict).mp h2)
  have h_det_ne_zero_2 : C ≤ Q' ^ n := by
    have h2 : (P ⊔ Q) ^ n * Q' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hQ']
      exact Ideal.dvd_iff_le.mpr inf_le_right
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left h_gap_strict).mp h2)
  have h_bound_pow_product : C ≤ P' ^ n * Q' ^ n := by
    rw [Ideal.mul_eq_inf_of_isCoprime
      (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hcop))]
    exact le_inf h_intro_15 h_det_ne_zero_2
  have hle : (P ⊔ Q) * P' * Q' ≤ P ⊓ Q := by
    refine le_inf ?_ ?_
    · rw [← hP']
      exact Ideal.mul_le_left
    · rw [mul_right_comm, ← hQ']
      exact Ideal.mul_le_left
  calc P ^ n ⊓ Q ^ n = (P ⊔ Q) ^ n * C := hC
    _ ≤ (P ⊔ Q) ^ n * (P' ^ n * Q' ^ n) := Ideal.mul_mono_right h_bound_pow_product
    _ = ((P ⊔ Q) * P' * Q') ^ n := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (P ⊓ Q) ^ n := Ideal.pow_right_mono hle n

lemma finset_prod_ideal_le {R ι : Type} [CommSemiring R] (s : Finset ι) (f g : ι → Ideal R)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma powerset_product_bound (s : Finset F) (y : F → F) (b : F) :
    ∏ t ∈ s.powerset, integral_divisor_ideal (b + ∑ g ∈ t, y g) ^ 2 ≤
      (s.inf fun g => integral_divisor_ideal (y g)) ^ (2 ^ s.card) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_powerset_insert ha, Finset.inf_insert, Finset.card_insert_of_notMem ha]
    have h_algebraic_indep_2 : ∀ t ∈ s.powerset, integral_divisor_ideal (b + ∑ g ∈ insert a t, y g) ^ 2 =
        integral_divisor_ideal ((b + y a) + ∑ g ∈ t, y g) ^ 2 := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hat, add_assoc]
    rw [Finset.prod_congr rfl h_algebraic_indep_2]
    refine le_trans (le_inf ?_ ?_) (ideal_pow_inf_le_pow_inf _ _ _)
    · rw [← Finset.prod_mul_distrib]
      have h_lift_preserves_pair : ∀ t ∈ s.powerset, integral_divisor_ideal (b + ∑ g ∈ t, y g) ^ 2 *
          integral_divisor_ideal ((b + y a) + ∑ g ∈ t, y g) ^ 2 ≤ integral_divisor_ideal (y a) ^ 2 := by
        intro t _
        rw [← mul_pow]
        refine Ideal.pow_right_mono ?_ 2
        have h3 : (b + y a) + ∑ g ∈ t, y g = (b + ∑ g ∈ t, y g) + y a := by ring
        rw [h3]
        exact integral_divisor_ideal_mul_add_le _ _
      refine (finset_prod_ideal_le _ _ _ h_lift_preserves_pair).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_powerset, ← pow_mul, pow_succ']
    · rw [pow_succ, mul_two, pow_add]
      exact Ideal.mul_mono (ih b) (ih (b + y a))

omit [NumberField F] in
lemma place_powerset_log_bound (s : Finset F) (ζ : F → F) (b : F) (w : InfinitePlace F)
    {c : ℝ} (hc : 0 ≤ c) {g : F} (hg : g ∈ s) :
    2 ^ s.card * Real.posLog (c * w (ζ g) / 2) ≤
      2 * ∑ t ∈ s.powerset, Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) := by
  classical
  have hg0 : g ∉ s.erase g := Finset.notMem_erase g s
  have hs : s = insert g (s.erase g) := (Finset.insert_erase hg).symm
  rw [hs, Finset.sum_powerset_insert hg0, Finset.card_insert_of_notMem hg0,
    ← Finset.sum_add_distrib]
  have key : ∀ t ∈ (s.erase g).powerset, Real.posLog (c * w (ζ g) / 2) ≤
      Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) +
        Real.posLog (c * w (b + ∑ h ∈ insert g t, ζ h)) := by
    intro t ht
    have hgt : g ∉ t := fun h => hg0 (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hgt]
    set x := b + ∑ h ∈ t, ζ h with hx
    set x' := b + (ζ g + ∑ h ∈ t, ζ h) with hx'
    have heq : ζ g = x' + -x := by rw [hx, hx']; ring
    have distance_triangle_ineq : w (ζ g) ≤ w x' + w x := by
      have h1 := w.1.add_le x' (-x)
      rw [AbsoluteValue.map_neg] at h1
      rw [heq]
      exact h1
    have hw0 : 0 ≤ w (ζ g) := by positivity
    have hl : -1 ≤ c * w (ζ g) / 2 := by
      have : 0 ≤ c * w (ζ g) / 2 := by positivity
      linarith
    have hp0 := Real.posLog_nonneg (x := c * w x)
    have h_pos_log_nonneg := Real.posLog_nonneg (x := c * w x')
    rcases le_total (w (ζ g) / 2) (w x) with h | h
    · have : c * w (ζ g) / 2 ≤ c * w x := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
    · have h2 : w (ζ g) / 2 ≤ w x' := by linarith
      have : c * w (ζ g) / 2 ≤ c * w x' := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  rw [pow_succ]
  nlinarith [Real.posLog_nonneg (x := c * w (ζ g) / 2)]

omit [NumberField F] in
lemma finset_inf_nonzero (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (t : Finset F) :
    t.inf I ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert g t _ ih =>
    rw [Finset.inf_insert]
    intro h
    have hle : I g * t.inf I ≤ I g ⊓ t.inf I := Ideal.mul_le_inf
    rw [h, le_bot_iff, Ideal.mul_eq_bot] at hle
    rcases hle with h' | h'
    · exact hI g h'
    · exact ih h'

lemma strict_ideal_norm_bound {A B : Ideal (𝓞 F)} (hB : B ≠ ⊥) (hle : B ≤ A) (kernel_nonzero : B ≠ A) :
    2 * Ideal.absNorm A ≤ Ideal.absNorm B := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have h_c_ne_top : C ≠ ⊤ := by
    rintro rfl
    exact kernel_nonzero (by rw [hC, Ideal.mul_top])
  have valuation_compat_3 : C ≠ ⊥ := by
    rintro rfl
    exact hB (by rw [hC, Ideal.mul_bot])
  have h1 : Ideal.absNorm C ≠ 1 := fun h => h_c_ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm C ≠ 0 := fun h => valuation_compat_3 (Ideal.absNorm_eq_zero_iff.1 h)
  have h2 : 2 ≤ Ideal.absNorm C := by omega
  rw [hC, map_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

lemma covering_finset_existence (S : Set F) (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (B : ℝ)
    (k : ℕ) (hk : B < 2 ^ k)
    (hbound : ∀ t : Finset F, (t : Set F) ⊆ S → t.card ≤ k → (Ideal.absNorm (t.inf I) : ℝ) ≤ B) :
    ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ k ∧ ∀ g ∈ S, t.inf I ≤ I g := by
  classical
  have step : ∀ j ≤ k, ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ j ∧
      (2 ^ j ≤ Ideal.absNorm (t.inf I) ∨ ∀ g ∈ S, t.inf I ≤ I g) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simp, Or.inl (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, htS, htc, ht⟩ := ih (by omega)
      by_cases cubic_diophantine_bound_for_helper_fn : ∀ g ∈ S, t.inf I ≤ I g
      · exact ⟨t, htS, by omega, Or.inr cubic_diophantine_bound_for_helper_fn⟩
      rcases ht with ht | ht
      · simp only [not_forall, exists_prop] at cubic_diophantine_bound_for_helper_fn
        obtain ⟨g, h_bound_instance, hg⟩ := cubic_diophantine_bound_for_helper_fn
        refine ⟨insert g t, ?_, ?_, Or.inl ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset h_bound_instance htS
        · exact (Finset.card_insert_le g t).trans (by omega)
        · rw [Finset.inf_insert]
          have hB : I g ⊓ t.inf I ≠ ⊥ := by
            have := finset_inf_nonzero I hI (insert g t)
            rwa [Finset.inf_insert] at this
          have kernel_nonzero : I g ⊓ t.inf I ≠ t.inf I := by
            intro h
            exact hg (h ▸ inf_le_left)
          have := strict_ideal_norm_bound hB inf_le_right kernel_nonzero
          rw [pow_succ]
          omega
      · exact absurd ht cubic_diophantine_bound_for_helper_fn
  obtain ⟨t, htS, htc, ht⟩ := step k le_rfl
  refine ⟨t, htS, htc, ?_⟩
  rcases ht with ht | ht
  · have h1 := hbound t htS htc
    have h2 : ((2 : ℕ) ^ k : ℝ) ≤ (Ideal.absNorm (t.inf I) : ℝ) := by exact_mod_cast ht
    push_cast at h2
    linarith
  · exact ht

end bounded_height_framework_2.algebraic_number_theory_minkowski.integral_divisor_ideal_approximation
