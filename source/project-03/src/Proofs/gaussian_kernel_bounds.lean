import Proofs.theta_series_quadratic_forms
import Proofs.complex_exp_fundamentals

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem exp_sum_bound_matrix_quadratic_forms {t : ℝ} (ht : 0 < t) (v : ℝ) (s : Finset ℤ) :
    ∑ l ∈ s, Real.exp (-(t * |v + l|)) ≤ 2 + 2 / t := by
  have poly_f : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have r1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have hg := hasSum_geometric_of_lt_one poly_f r1
  have hs := (Equiv.addRight ⌊v⌋).hasSum_iff.2 (hg.int_rec hg)
  have log_height_bound_2 : ∀ m : ℤ, Real.exp (-(t * |Int.fract v + m|)) ≤
      (Int.rec (fun n => Real.exp (-t) ^ n) (fun n => Real.exp (-t) ^ n) m : ℝ) := by
    have key : ∀ (n : ℕ) (y : ℝ), (n : ℝ) ≤ |y| → Real.exp (-(t * |y|)) ≤ Real.exp (-t) ^ n := fun n y h => by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    have pair_zero_eq_encode_decode_state := Int.fract_nonneg v
    have f1 := Int.fract_lt_one v
    rintro (n | n)
    · refine key n _ (le_trans ?_ (le_abs_self _))
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      linarith
    · refine key n _ (le_trans ?_ (neg_le_abs _))
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      linarith
  have hle : (1 - Real.exp (-t))⁻¹ ≤ 1 + 1 / t := by
    have h1 : Real.exp (-t) * (t + 1) ≤ 1 := by
      calc Real.exp (-t) * (t + 1) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) poly_f
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [inv_le_iff_one_le_mul₀ (by linarith), show 1 + 1 / t = (t + 1) / t by field_simp, div_mul_eq_mul_div,
      one_le_div ht]
    nlinarith
  refine le_trans ?_ ((sum_le_hasSum s (fun l _ => ?_) hs).trans ?_)
  · refine Finset.sum_le_sum fun l _ => le_trans (le_of_eq ?_) (log_height_bound_2 (l + ⌊v⌋))
    rw [Int.cast_add, Int.fract]
    congr 4
    ring
  · exact (Real.exp_pos _).le.trans (log_height_bound_2 (l + ⌊v⌋))
  · calc _ ≤ (1 + 1 / t) + (1 + 1 / t) := add_le_add hle hle
      _ = _ := by ring

omit [DecidableEq ν] in
theorem multidim_exp_summable_bound {t : ℝ} (ht : 0 < t) (v : ν → ℝ) :
    (Summable fun l : ν → ℤ => Real.exp (-(t * ∑ i, |v i + l i|))) ∧
      ∑' l : ν → ℤ, Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
  classical
  have key : ∀ s : Finset (ν → ℤ), ∑ l ∈ s, Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : ν => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    calc ∑ l ∈ s, Real.exp (-(t * ∑ i, |v i + l i|))
        ≤ ∑ l ∈ Fintype.piFinset fun _ : ν => u, Real.exp (-(t * ∑ i, |v i + l i|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
      _ = ∏ i : ν, ∑ k ∈ u, Real.exp (-(t * |v i + k|)) := by
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ _i : ν, (2 + 2 / t) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            fun i _ => exp_sum_bound_matrix_quadratic_forms ht (v i) u
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact ⟨summable_of_sum_le (fun _ => (Real.exp_pos _).le) key,
    Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) key⟩

omit [DecidableEq ν] in
theorem summable_exp_neg_abs_shift_bound (v : ν → ℝ) : (Summable fun l : ν → ℤ => Real.exp (-∑ i, |v i + l i|)) ∧
    ∑' l : ν → ℤ, Real.exp (-∑ i, |v i + l i|) ≤ 4 ^ Fintype.card ν := by
  simpa only [one_mul, show (2 : ℝ) + 2 / 1 = 4 by norm_num] using multidim_exp_summable_bound one_pos v

omit [DecidableEq ν] in
theorem norm_eq_exp_neg_pi_times (s x : ν → ℝ) : ‖gaussian_kernel Ω s x‖ = Real.exp (-(Real.pi * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) := by
  have h : (embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x).im = imaginary_quadratic_form_matrix_quadratic_forms Ω x := by
    simp [imaginary_quadratic_form_matrix_quadratic_forms, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, mulVec, Complex.im_sum]
  rw [gaussian_kernel, complex_exp_norm_complex_exponential_fundamentals, add_im, h]
  simp [embed_real_to_complex_complex_exponential_fundamentals, dotProduct, Complex.im_sum]

omit [DecidableEq ν] in
theorem pos_def_implies_exists_K (h : (Ω.map im).PosDef) : ∃ K, good_bound_structure_ackermann_iterate_bounds_3 K Ω := by
  obtain ⟨c, c0, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals h
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / c)
  refine ⟨K, fun x => ?_⟩
  have h1 : ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ => abs_nonneg (x i)
  have h2 : 1 ≤ K * c := (div_le_iff₀ c0).1 hK
  calc ∑ i, x i ^ 2 ≤ K * c * (∑ i, |x i|) ^ 2 := h1.trans (le_mul_of_one_le_left (sq_nonneg _) h2)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc x) K.cast_nonneg

omit [DecidableEq ν] in
theorem good_bound_structure_ackermann_iterate_bounds_3.symm_implies {K : ℕ} (k : good_bound_structure_ackermann_iterate_bounds_3 K Ω) (h : Ω.IsSymm) : symmetric_positive_definite_imaginary Ω := by
  refine ⟨h, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_⟩
  · simp [h.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩
    exact (pos_iff_pos_of_mul_pos (h1.trans_le (k x))).1 (lt_of_le_of_ne K.cast_nonneg fun e => by
      simpa [← e, h1.not_ge] using k x)

omit [DecidableEq ν] in
theorem option_elim_has_property (j : Option ν) : exp_growth_bound_matrix_quadratic_forms fun x : ν → ℝ => j.elim 1 fun i => (x i : ℂ) := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  cases j with
  | none => simpa using h0
  | some i =>
    have := Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h1 := Real.add_one_le_exp (∑ i, |x i|)
    simp only [Option.elim_some, norm_real, Real.norm_eq_abs]
    linarith

omit [DecidableEq ν] in
theorem bounded_matrix_quadratic_form_matrix_quadratic_forms_2 {D : Matrix ν ν ℂ} (h : ∀ i j, ‖D i j‖ ≤ 1) : exp_growth_bound_matrix_quadratic_forms fun x : ν → ℝ => embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ D *ᵥ embed_real_to_complex_complex_exponential_fundamentals x := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ D *ᵥ embed_real_to_complex_complex_exponential_fundamentals x‖ ≤ (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, embed_real_to_complex_complex_exponential_fundamentals, norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
    rw [norm_mul, embed_real_to_complex_complex_exponential_fundamentals, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (h i j)
  have h2 := Real.sum_le_exp_of_nonneg h0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
  norm_num at h2
  nlinarith [mul_nonneg h0 (sq_nonneg (∑ i, |x i| - 3 / 2))]

end matrix_quadratic_forms
