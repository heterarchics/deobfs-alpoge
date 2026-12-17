module
public import Proofs.height_function_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Module IsDedekindDomain
open Height
open scoped Real

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_mk_le_one_iff_valuation_le_one (l : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk l x ≤ 1 ↔ l.valuation F x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)

theorem valuation_le_one_iff_maximal_ideal (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  exact finite_place_mk_le_one_iff_valuation_le_one _ x

theorem integral_element_in_ring_of_integers_linear_recurrence_and_polynomial_bounds {x : F} (h : ∀ w : FinitePlace F, w x ≤ 1) :
    ∃ a : 𝓞 F, (a : F) = x := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x
    fun l ↦ (finite_place_mk_le_one_iff_valuation_le_one l x).1 (h _)
  exact ⟨a, ha⟩

private lemma finite_place_integral_bounded (w : FinitePlace F) {z : F} (hz : IsIntegral ℤ z) :
    w z ≤ 1 := by
  have := FinitePlace.norm_le_one (K := F) w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rwa [FinitePlace.norm_embedding_eq] at this

private lemma log_plus_has_finite_support (y : F) :
    (fun w : FinitePlace F ↦ log⁺ (w y)).HasFiniteSupport := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hy) fun w hw h ↦ hw ?_
    simp [show w y = 1 from h]

private lemma log_plus_prod_eq_sum {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    log⁺ (∏ i, max 1 (f i)) = ∑ i, log⁺ (f i) := by
  have h1 : 1 ≤ ∏ i, max 1 (f i) := Finset.one_le_prod₀ fun i _ ↦ le_max_left _ _
  rw [Real.posLog_eq_log_max_one (by linarith), max_eq_right h1,
    Real.log_prod fun i _ ↦ (lt_of_lt_of_le one_pos (le_max_left 1 (f i))).ne']
  exact Finset.sum_congr rfl fun i _ ↦ (Real.posLog_eq_log_max_one (hf i)).symm

private lemma log_height_one_eq_degree_times_height_linear_recurrence_and_polynomial_bounds (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  rw [ht, mul_div_cancel₀ _ finrank_positive_linear_recurrence_and_polynomial_bounds.ne']

theorem height_bound_by_product_linear_recurrence_and_polynomial_bounds {α : Type*} [Fintype α] (x : F) (y : α → F) {c : ℝ} (hc : 1 ≤ c)
    (hw : ∀ w : FinitePlace F, w x ≤ ∏ i, max 1 (w (y i)))
    (frame_derivative_formula : ∀ v : InfinitePlace F, v x ≤ c * ∏ i, max 1 (v (y i))) :
    ht x ≤ Real.log c + ∑ i, ht (y i) := by
  have hd := finrank_positive_linear_recurrence_and_polynomial_bounds (F := F)
  have hinf (v : InfinitePlace F) : log⁺ (v x) ≤ Real.log c + ∑ i, log⁺ (v (y i)) := by
    calc log⁺ (v x) ≤ log⁺ (c * ∏ i, max 1 (v (y i))) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (frame_derivative_formula v)
      _ ≤ log⁺ c + log⁺ (∏ i, max 1 (v (y i))) := Real.posLog_mul
      _ = _ := by
        rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by linarith)]),
          log_plus_prod_eq_sum _ fun i ↦ apply_nonneg v _]
  have hfin (w : FinitePlace F) : log⁺ (w x) ≤ ∑ i, log⁺ (w (y i)) := by
    rw [← log_plus_prod_eq_sum _ fun i ↦ apply_nonneg w _]
    exact Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hw w)
  have key : logHeight₁ x ≤ finrank ℚ F * Real.log c + ∑ i, logHeight₁ (y i) := by
    calc logHeight₁ x
        = ∑ v : InfinitePlace F, v.mult * log⁺ (v x) + ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          NumberField.logHeight₁_eq x
      _ ≤ ∑ v : InfinitePlace F, v.mult * (Real.log c + ∑ i, log⁺ (v (y i))) +
            ∑ᶠ w : FinitePlace F, ∑ i, log⁺ (w (y i)) :=
          add_le_add
            (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hinf v) (by positivity))
            (finsum_le_finsum (log_plus_has_finite_support x)
              (Function.HasFiniteSupport.sum (fun i ↦ log_plus_has_finite_support (y i)) _) hfin)
      _ = finrank ℚ F * Real.log c + ∑ i, logHeight₁ (y i) := by
        simp only [NumberField.logHeight₁_eq, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        have e1 : ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * log⁺ (v (y i)) =
            ∑ i, ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v (y i)) := Finset.sum_comm
        have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log c =
            finrank ℚ F * Real.log c := by
          rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
        rw [finsum_sum_comm _ _ fun i _ ↦ log_plus_has_finite_support (y i), e1, e2]
        ring
  rw [ht, div_le_iff₀ hd]
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ ↦ log_height_one_eq_degree_times_height_linear_recurrence_and_polynomial_bounds (y i), ← Finset.mul_sum]
  ring

theorem height_bound_by_infinite_places_linear_recurrence_and_polynomial_bounds (a : 𝓞 F) {c : ℝ} (hc : 1 ≤ c) (frame_derivative_formula : ∀ v : InfinitePlace F, v (a : F) ≤ c) :
    ht (a : F) ≤ Real.log c := by
  simpa using height_bound_by_product_linear_recurrence_and_polynomial_bounds (a : F) (Fin.elim0 : Fin 0 → F) hc
    (fun w ↦ by simpa using finite_place_integral_bounded w a.isIntegral_coe)
    (fun v ↦ by simpa using frame_derivative_formula v)

theorem log_infinite_place_le_degree_times_height (v : InfinitePlace F) (y : F) :
    Real.log (max 1 (v y)) ≤ finrank ℚ F * ht y := by
  rw [← log_height_one_eq_degree_times_height_linear_recurrence_and_polynomial_bounds, NumberField.logHeight₁_eq,
    ← Real.posLog_eq_log_max_one (apply_nonneg v y)]
  refine le_add_of_le_of_nonneg ?_ (finsum_nonneg fun _ ↦ Real.posLog_nonneg)
  calc log⁺ (v y) ≤ v.mult * log⁺ (v y) :=
        le_mul_of_one_le_left Real.posLog_nonneg (by exact_mod_cast v.one_le_mult)
    _ ≤ _ := Finset.single_le_sum (f := fun v : InfinitePlace F ↦ (v.mult : ℝ) * log⁺ (v y))
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)

theorem log_finite_place_le_degree_times_height (w : FinitePlace F) (y : F) :
    Real.log (max 1 (w y)) ≤ finrank ℚ F * ht y := by
  rw [← log_height_one_eq_degree_times_height_linear_recurrence_and_polynomial_bounds, NumberField.logHeight₁_eq,
    ← Real.posLog_eq_log_max_one (apply_nonneg w y)]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) ?_
  exact single_le_finsum w (log_plus_has_finite_support y) fun _ ↦ Real.posLog_nonneg

private lemma abs_log_bounded_by_max_log {t B : ℝ} (ht : 0 ≤ t) (h₁ : Real.log (max 1 t) ≤ B)
    (h₂ : Real.log (max 1 t⁻¹) ≤ B) : |Real.log t| ≤ B := by
  rw [← Real.posLog_eq_log_max_one ht] at h₁
  rw [← Real.posLog_eq_log_max_one (inv_nonneg.2 ht), Real.posLog_apply, Real.log_inv] at h₂
  rw [Real.posLog_apply] at h₁
  exact abs_le.2 ⟨by linarith [le_max_right 0 (-Real.log t)], (le_max_right _ _).trans h₁⟩

theorem abs_log_infinite_place_le_degree_times_height (v : InfinitePlace F) (y : F) : |Real.log (v y)| ≤ finrank ℚ F * ht y :=
  abs_log_bounded_by_max_log (apply_nonneg v y) (log_infinite_place_le_degree_times_height v y)
    (by simpa [map_inv₀] using log_infinite_place_le_degree_times_height v y⁻¹)

theorem abs_log_finite_place_bound (w : FinitePlace F) (y : F) : |Real.log (w y)| ≤ finrank ℚ F * ht y :=
  abs_log_bounded_by_max_log (apply_nonneg w y) (log_finite_place_le_degree_times_height w y)
    (by simpa [map_inv₀] using log_finite_place_le_degree_times_height w y⁻¹)

theorem division_elimination_bound {α : Type*} [Fintype α] (y : α → F) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (y i) ∧
      ∀ w : FinitePlace F, w (N : F) * ∏ i, max 1 (w (y i)) ≤ 1 := by
  choose n quadratic_form_real_part_nonnegativity hnle hint using fun i ↦ exists_nat_le_mulHeight₁ (y i)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (quadratic_form_real_part_nonnegativity i), ?_, fun w ↦ ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ ↦ by exact_mod_cast quadratic_form_real_part_nonnegativity i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← log_height_one_eq_degree_times_height_linear_recurrence_and_polynomial_bounds, Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (quadratic_form_real_part_nonnegativity i)) (hnle i)
  · rw [Nat.cast_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rw [mul_max_of_nonneg _ _ (apply_nonneg w _), mul_one, ← map_mul]
    exact max_le (finite_place_integral_bounded w (isIntegral_natCast (n i)))
      (finite_place_integral_bounded w (hint i))

theorem nonzero_integral_element_has_infinite_place {a : 𝓞 F} (ha : a ≠ 0) : ∃ v : InfinitePlace F, 1 ≤ v (a : F) := by
  by_contra h
  push Not at h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (h w).not_ge (InfinitePlace.one_le_of_lt_one ha fun z _ ↦ h z)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
