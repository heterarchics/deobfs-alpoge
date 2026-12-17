import Proofs.theta_series_quadratic
import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem exp_sum_bound_one_dim {t : ℝ} (ht : 0 < t) (v : ℝ) (s : Finset ℤ) :
    ∑ l ∈ s, Real.exp (-(t * |v + l|)) ≤ 2 + 2 / t := by
  have poly_f : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have r1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have hg := hasSum_geometric_of_lt_one poly_f r1
  have hs := (Equiv.addRight ⌊v⌋).hasSum_iff.2 (hg.int_rec hg)
  have log_height_bound : ∀ m : ℤ, Real.exp (-(t * |Int.fract v + m|)) ≤
      (Int.rec (fun n => Real.exp (-t) ^ n) (fun n => Real.exp (-t) ^ n) m : ℝ) := by
    have key : ∀ (n : ℕ) (y : ℝ), (n : ℝ) ≤ |y| → Real.exp (-(t * |y|)) ≤ Real.exp (-t) ^ n :=
      fun n y h => by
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
    rw [inv_le_iff_one_le_mul₀ (by linarith), show 1 + 1 / t = (t + 1) / t by
      field_simp, div_mul_eq_mul_div,
      one_le_div ht]
    nlinarith
  refine le_trans ?_ ((sum_le_hasSum s (fun l _ => ?_) hs).trans ?_)
  · refine Finset.sum_le_sum fun l _ => le_trans (le_of_eq ?_) (log_height_bound (l + ⌊v⌋))
    rw [Int.cast_add, Int.fract]
    congr 4
    ring
  · exact (Real.exp_pos _).le.trans (log_height_bound (l + ⌊v⌋))
  · calc _ ≤ (1 + 1 / t) + (1 + 1 / t) := add_le_add hle hle
      _ = _ := by ring

omit [DecidableEq ν] in
theorem exp_sum_bound_multidim {t : ℝ} (ht : 0 < t) (v : ν → ℝ) :
    (Summable fun l : ν → ℤ => Real.exp (-(t * ∑ i, |v i + l i|))) ∧
      ∑' l : ν → ℤ, Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
  classical
  have key : ∀ s : Finset (ν → ℤ), ∑ l ∈ s,
    Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : ν => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i,
        Finset.mem_univ _, rfl⟩⟩
    calc ∑ l ∈ s, Real.exp (-(t * ∑ i, |v i + l i|))
        ≤ ∑ l ∈ Fintype.piFinset fun _ : ν => u, Real.exp (-(t * ∑ i, |v i + l i|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
      _ = ∏ i : ν, ∑ k ∈ u, Real.exp (-(t * |v i + k|)) := by
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ _i : ν, (2 + 2 / t) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            fun i _ => exp_sum_bound_one_dim ht (v i) u
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact ⟨summable_of_sum_le (fun _ => (Real.exp_pos _).le) key,
    Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) key⟩

omit [DecidableEq ν] in
theorem summable_exp_neg_abs_shift_bound (v : ν → ℝ) : (Summable fun l : ν → ℤ => Real.exp (-∑ i, |v i + l i|)) ∧
    ∑' l : ν → ℤ, Real.exp (-∑ i, |v i + l i|) ≤ 4 ^ Fintype.card ν := by
  simpa only [one_mul, show (2 : ℝ) + 2 / 1 = 4 by norm_num] using exp_sum_bound_multidim one_pos v

omit [DecidableEq ν] in
theorem norm_of_theta_function_matrix_quadratic_forms (s x : ν → ℝ) : ‖quadratic_form_complex_matrix_quadratic_forms Ω s x‖ = Real.exp (-(Real.pi * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) := by
  have h : (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x).im = imaginary_quadratic_form_matrix_quadratic_forms Ω x := by
    simp [imaginary_quadratic_form_matrix_quadratic_forms, embed_real_to_complex_gaussian_sum_identities, dotProduct, mulVec, Complex.im_sum]
  rw [quadratic_form_complex_matrix_quadratic_forms, complex_exp_norm_gaussian_sum_identities, add_im, h]
  simp [embed_real_to_complex_gaussian_sum_identities, dotProduct, Complex.im_sum]

omit [DecidableEq ν] in
theorem exists_K_from_positive_definite (h : (Ω.map im).PosDef) : ∃ K, weighted_homogeneous_support_condition K Ω := by
  obtain ⟨c, c0, hc⟩ := posdef_l1_squared_bound h
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / c)
  refine ⟨K, fun x => ?_⟩
  have h1 : ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ =>
      abs_nonneg (x i)
  have h2 : 1 ≤ K * c := (div_le_iff₀ c0).1 hK
  calc ∑ i, x i ^ 2 ≤ K * c * (∑ i, |x i|) ^ 2 := h1.trans (le_mul_of_one_le_left (sq_nonneg _) h2)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc x) K.cast_nonneg

omit [DecidableEq ν] in
theorem weighted_homogeneous_support_condition.symmetric_implies {K : ℕ} (k : weighted_homogeneous_support_condition K Ω) (h : Ω.IsSymm) : valid_kahler_potential Ω := by
  refine ⟨h, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_⟩
  · simp [h.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩
    exact (pos_iff_pos_of_mul_pos (h1.trans_le (k x))).1 (lt_of_le_of_ne K.cast_nonneg fun e => by
      simpa [← e, h1.not_ge] using k x)

omit [DecidableEq ν] in
theorem option_elim_has_property (j : Option ν) : usc_locally_bounded_below fun x : ν → ℝ => j.elim 1 fun i => (x i : ℂ) := by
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
theorem bounded_matrix_quadratic_form_matrix_quadratic_forms_3 {D : Matrix ν ν ℂ} (h : ∀ i j, ‖D i j‖ ≤ 1) :
    usc_locally_bounded_below fun x : ν → ℝ => embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ D *ᵥ embed_real_to_complex_gaussian_sum_identities x := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ D *ᵥ embed_real_to_complex_gaussian_sum_identities x‖ ≤ (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, embed_real_to_complex_gaussian_sum_identities, norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      ?_)) (abs_nonneg _)
    rw [norm_mul, embed_real_to_complex_gaussian_sum_identities, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (h i j)
  have h2 := Real.sum_le_exp_of_nonneg h0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
  norm_num at h2
  nlinarith [mul_nonneg h0 (sq_nonneg (∑ i, |x i| - 3 / 2))]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem hermite_reduction_conditions.gen_set_at_j (h : hermite_reduction_conditions Ω) : weighted_homogeneous_support_condition (2 * (g + 1).factorial) Ω := by
  intro x
  have h1 := h.hermite.form x
  have h2 : ∑ i, x i ^ 2 ≤ 2 * ∑ i, (Ω.map im) i i * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.half_sum_bounded_by_top i
    rw [map_apply]
    nlinarith [sq_nonneg (x i)]
  rw [imaginary_quadratic_form_matrix_quadratic_forms]
  push_cast
  linarith

theorem hermite_reduction_conditions.symmetric_implies (h : hermite_reduction_conditions Ω) : valid_kahler_potential Ω := h.gen_set_at_j.symmetric_implies h.symm

theorem hermite_reduction_conditions.quadratic_form_bound_matrix_quadratic_forms (h : hermite_reduction_conditions Ω) {v : Fin g → ℝ} {r : ℝ} (frame_derivative_formula : ∀ i, |v i| ≤ r) :
    imaginary_quadratic_form_matrix_quadratic_forms Ω v ≤ g ^ 2 * r ^ 2 * trace_imaginary Ω := by
  have h1 : ∀ i j, v i * ((Ω i j).im * v j) ≤ g * r ^ 2 * (Ω j j).im := fun i j => by
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    have hr : 0 ≤ r := (abs_nonneg _).trans (frame_derivative_formula i)
    calc v i * ((Ω i j).im * v j) ≤ |v i| * (|(Ω i j).im| * |v j|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ r * (g * (Ω j j).im * r) := by
          have := (abs_nonneg _).trans hs
          gcongr
          exacts [frame_derivative_formula i, frame_derivative_formula j]
      _ = _ := by ring
  calc imaginary_quadratic_form_matrix_quadratic_forms Ω v = ∑ i, ∑ j, v i * ((Ω i j).im * v j) := by
        simp [imaginary_quadratic_form_matrix_quadratic_forms, dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ _i : Fin g, ∑ j, g * r ^ 2 * (Ω j j).im :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          trace_imaginary]
        ring

theorem hermite_reduction_conditions.quadratic_form_lower_bound_matrix_quadratic_forms (h : hermite_reduction_conditions Ω) {v : Fin g → ℝ} (frame_derivative_formula : ∀ i, 1 / 4 ≤ |v i|) :
    trace_imaginary Ω / (16 * (g + 1).factorial) ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω v := by
  have h1 := h.hermite.form v
  have h2 : trace_imaginary Ω ≤ 16 * ∑ i, (Ω.map im) i i * v i ^ 2 := by
    rw [Finset.mul_sum, trace_imaginary]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := h.half_sum_bounded_by_top i
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ v i ^ 2 := by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (by norm_num) (frame_derivative_formula i) 2
    rw [map_apply]
    nlinarith
  rw [div_le_iff₀ (by positivity), imaginary_quadratic_form_matrix_quadratic_forms]
  linarith

theorem set_property_closed (g : ℕ) : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω} := by
  have e : {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω} = {Ω | Ωᵀ = Ω} ∩ (⋂ i, ⋂ j,
    {Ω | |(Ω i j).re| ≤ 1 / 2}) ∩
      (⋂ i, {Ω | 1 / 2 ≤ (Ω i i).im}) ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).im| ≤ (g : ℝ) * (Ω j j).im}) ∩
      ⋂ x : Fin g → ℝ, {Ω | ∑ i, (Ω i i).im * x i ^ 2 ≤
        (g + 1).factorial * ∑ i, x i * ∑ j, (Ω i j).im * x j} := by
    ext Ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.symm, h.re_bound⟩, h.half_sum_bounded_by_top⟩, h.hermite.size⟩, h.hermite.form⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine ((((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

theorem set_property_bounded_compact (g : ℕ) (T : ℝ) :
    IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω ∧ trace_imaginary Ω ≤ T} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin g =>
    Set.univ.pi fun _ : Fin g =>
    Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) hK ?_ ?_
  · have hc : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | trace_imaginary Ω ≤ T} :=
      isClosed_le (by unfold trace_imaginary; fun_prop) continuous_const
    exact (set_property_closed g).inter hc
  · rintro Ω ⟨h, hT⟩ i - j -
    have h1 : (Ω j j).im ≤ T := (Finset.single_le_sum (f := fun i => (Ω i i).im)
      (fun i _ => le_trans (by norm_num) (h.half_sum_bounded_by_top i)) (Finset.mem_univ j)).trans hT
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.re_bound i j) (hs.trans ?_))
    gcongr

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {K : ℕ} {p : (ν → ℝ) → ℂ}

omit [DecidableEq ν] in
private theorem weighted_homogeneous_support_condition.maps_to_zero (k : weighted_homogeneous_support_condition 0 Ω) (x : ν → ℝ) : x = 0 := by
  have h := k x
  rw [Nat.cast_zero, zero_mul] at h
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h)
      (sq_nonneg _))

omit [DecidableEq ν] in
private theorem weighted_homogeneous_support_condition.kernel_quadratic_form_nonneg (k : weighted_homogeneous_support_condition K Ω) (x : ν → ℝ) : 0 ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [k.maps_to_zero x]
    simp [imaginary_quadratic_form_matrix_quadratic_forms]
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact (mul_nonneg_iff_of_pos_left hK').1 ((Finset.sum_nonneg fun i _ =>
      sq_nonneg (x i)).trans (k x))

omit [DecidableEq ν] in
theorem weighted_homogeneous_support_condition.kernel_function_bound (k : weighted_homogeneous_support_condition K Ω) (hp : usc_locally_bounded_below p) (s x : ν → ℝ) :
    ‖p x * quadratic_form_complex_matrix_quadratic_forms Ω s x‖ ≤
    3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) * Real.exp (-∑ i, |x i|) := by
  have hq := k.kernel_quadratic_form_nonneg x
  have h1 : 2 * ∑ i, |x i| ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω x + (K * Fintype.card ν : ℕ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h0 : x = 0 := k.maps_to_zero x
      subst h0
      simpa using hq
    · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 : K * (2 * ∑ i, |x i|) ≤ ∑ i, (x i ^ 2 + (K : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|x i| - K), sq_abs (x i)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      refine le_of_mul_le_mul_left ?_ hK'
      push_cast
      nlinarith [k x]
  have h3 : Real.exp (K * Fintype.card ν : ℕ) ≤ 3 ^ (K * Fintype.card ν) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc ‖p x * quadratic_form_complex_matrix_quadratic_forms Ω s x‖ ≤ Real.exp (∑ i, |x i|) * Real.exp (-(Real.pi * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) := by
        rw [norm_mul, norm_of_theta_function_matrix_quadratic_forms]
        exact mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le
    _ ≤ Real.exp (K * Fintype.card ν : ℕ) * Real.exp (-(Real.pi / 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) * Real.exp (-∑ i,
      |x i|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hq]
    _ ≤ _ := by gcongr

omit [DecidableEq ν] in
theorem weighted_homogeneous_support_condition.summable_shifted_product (k : weighted_homogeneous_support_condition K Ω) (hp : usc_locally_bounded_below p) {N : ℕ} (hN : N ≠ 0) (s v : ν → ℝ) :
    Summable fun n : ν → ℤ => p (fun i => v i + N * n i) * quadratic_form_complex_matrix_quadratic_forms Ω s fun i => v i + N * n i := by
  have hinj : Function.Injective fun n : ν → ℤ => fun i => (N : ℤ) * n i := fun n n' h =>
    funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) (congrFun h i)
  have hs := ((summable_exp_neg_abs_shift_bound v).1.comp_injective hinj).mul_left (3 ^ (K * Fintype.card ν))
  refine Summable.of_norm_bounded hs fun n => (k.kernel_function_bound hp s _).trans ?_
  have h1 : Real.exp (-(Real.pi / 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => v i + N * n i)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (k.kernel_quadratic_form_nonneg _)))
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) (Real.exp_pos _).le

omit [DecidableEq ν] in
theorem theta_series_expansion_matrix_quadratic_forms_8 (a : phase_space_pair ν) (p : (ν → ℝ) → ℂ) :
    bilinear_phase_function Ω a p = ∑' l : ν → ℤ, p (fun i => l i + a.1 i) * term Ω a l := by
  unfold bilinear_phase_function theta_series_sum_matrix_quadratic_forms
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun i => a.1 i + ((1 : ℕ) : ℝ) * l i) = fun i => l i + a.1 i := by
    funext i
    rw [Nat.cast_one, one_mul, add_comm]
  have e' : embed_real_to_complex_gaussian_sum_identities (fun i => (l i : ℝ) + a.1 i) = shifted_polynomial_map a l := by
    funext i
    simp [embed_real_to_complex_gaussian_sum_identities, shifted_polynomial_map]
  rw [e, mul_left_comm, quadratic_form_complex_matrix_quadratic_forms, term, ← is_additive_to_multiplicative, e']
  congr 2
  have e'' : (fun i => 2 * (l i : ℂ) + a.1 i) = (2 : ℂ) • shifted_polynomial_map a l - embed_real_to_complex_gaussian_sum_identities a.1 := by
    funext i
    simp only [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e'', sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ν] in
theorem partial_theta_as (a : phase_space_pair ν) (j : Option ν) :
    gaussian_sum_kernel Ω a j = bilinear_phase_function Ω a fun x => j.elim 1 fun i => (x i : ℂ) := by
  rw [theta_series_expansion_matrix_quadratic_forms_8, series_expansion_identity]
  refine tsum_congr fun l => ?_
  cases j <;> simp [shifted_polynomial_map]

omit [DecidableEq ν] in
theorem weighted_homogeneous_support_condition.product_term_growth_bound (k : weighted_homogeneous_support_condition K Ω) (hp : usc_locally_bounded_below p) (a : phase_space_pair ν) {m : ℝ}
    (hm : ∀ l : ν → ℤ, m ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => a.1 i + l i) :
    ‖bilinear_phase_function Ω a p‖ ≤ 12 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) := by
  have h0 : ‖complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2))‖ = 1 := by
    rw [complex_exp_norm_gaussian_sum_identities, complex_map_dot_product]
    simp
  obtain ⟨hs, ht⟩ := summable_exp_neg_abs_shift_bound a.1
  set C : ℝ := 3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) with hC
  have hb : ‖theta_series_sum_matrix_quadratic_forms 1 Ω a.2 a.1 p‖ ≤ C * ∑' l : ν → ℤ, Real.exp (-∑ i, |a.1 i + l i|) := by
    refine tsum_of_norm_bounded (hs.hasSum.mul_left C) fun l => ?_
    simp only [Nat.cast_one, one_mul]
    refine (k.kernel_function_bound hp _ _).trans ?_
    have := hm l
    rw [hC]
    gcongr
  have h4 : (4 : ℝ) ^ Fintype.card ν ≤ 4 ^ (K * Fintype.card ν) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : IsEmpty ν := ⟨fun i => one_ne_zero (congrFun (k.maps_to_zero 1) i)⟩
      simp
    · exact Nat.le_mul_of_pos_left _ hK
  rw [bilinear_phase_function, norm_mul, h0, one_mul]
  calc _ ≤ C * 4 ^ (K * Fintype.card ν) :=
          hb.trans (mul_le_mul_of_nonneg_left (ht.trans h4) (by positivity))
    _ = _ := by
      rw [hC, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
      ring

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} {v : Fin g → ℝ}

private theorem hermite_reduction_conditions.quadratic_form_expansion_in_t (h : hermite_reduction_conditions Ω) (t : ℝ) (v x : Fin g → ℝ) :
    imaginary_quadratic_form_matrix_quadratic_forms Ω (fun i => v i + t * x i) =
      imaginary_quadratic_form_matrix_quadratic_forms Ω v + 2 * t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) + t ^ 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω x := by
  have hs : ∑ i, ∑ j, x i * ((Ω i j).im * v j) = ∑ i, ∑ j, v i * ((Ω i j).im * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm.apply i j]; ring
  have e : 2 * t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) =
      t * (∑ i, ∑ j, v i * ((Ω i j).im * x j)) + t * ∑ i, ∑ j, x i * ((Ω i j).im * v j) := by
    rw [hs]; ring
  rw [e]
  simp only [imaginary_quadratic_form_matrix_quadratic_forms, dotProduct, mulVec, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem power_bound_U_sixty (hN : def_factorial_power_bound g ≤ N) : 16 * ((g : ℝ) + 2) * (g + 1).factorial ≤ N := by
  have h : 16 * (g + 2) * (g + 1).factorial ≤ N := by
    refine le_trans ?_ hN
    rw [def_factorial_power_bound, Nat.factorial_succ (g + 1), mul_assoc, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  exact_mod_cast h

private theorem linear_growth_bound_matrix_quadratic_forms (hN : def_factorial_power_bound g ≤ N) : 16 * ((g : ℝ) + 2) ≤ N := by
  have h1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos (g + 1)
  exact le_trans (le_mul_of_one_le_right (by positivity) h1) (power_bound_U_sixty hN)

private theorem abs_int_le_square (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ m ^ 2 := by
    rw [← sq_abs]; exact Int.le_self_sq _
  exact_mod_cast h

private theorem hermite_reduction_conditions.imaginary_part_sum_bound (h : hermite_reduction_conditions Ω) {r : ℝ} (frame_derivative_formula : ∀ i, |v i| ≤ r) (n : Fin g → ℤ) :
    |∑ i, ∑ j, v i * ((Ω i j).im * (n j : ℝ))| ≤ g ^ 2 * r * ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 := by
  calc _ ≤ ∑ i, ∑ j, |v i * ((Ω i j).im * (n j : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin g, ∑ j, r * (g * (Ω j j).im * (n j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (frame_derivative_formula i) (mul_le_mul h1 (abs_int_le_square _) (abs_nonneg _)
          ((abs_nonneg _).trans h1))
          (by positivity) ((abs_nonneg _).trans (frame_derivative_formula i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem hermite_reduction_conditions.quadratic_form_shift_inequality (h : hermite_reduction_conditions Ω) (hN : def_factorial_power_bound g ≤ N) (frame_derivative_formula : ∀ i,
    |v i| ≤ 2 / N) (n : Fin g → ℤ) :
    imaginary_quadratic_form_matrix_quadratic_forms Ω v + (g + 2) * N * ∑ i, |(n i : ℝ)| ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => v i + N * n i := by
  have hL := power_bound_U_sixty hN
  have hL' := linear_growth_bound_matrix_quadratic_forms hN
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  have hK : (0 : ℝ) < (g + 1).factorial := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hc := (abs_le.1 (h.imaginary_part_sum_bound frame_derivative_formula n)).1
  have hf : ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 ≤ (g + 1).factorial * imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => n i :=
    h.hermite.form fun i => n i
  have hS : ∑ i, |(n i : ℝ)| ≤ 2 * ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (abs_int_le_square _).trans ?_
    nlinarith [h.half_sum_bounded_by_top j, sq_nonneg (n j : ℝ)]
  have hS0 : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [h.quadratic_form_expansion_in_t N v fun i => n i]
  generalize ∑ i, |(n i : ℝ)| = S at *
  generalize ∑ j, (Ω j j).im * (n j : ℝ) ^ 2 = D at *
  generalize ∑ i, ∑ j, v i * ((Ω i j).im * (n j : ℝ)) = C at *
  generalize (imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => n i) = Q at *
  have hD : 0 ≤ D := by linarith
  have hQ : 0 ≤ Q := by
    by_contra hq
    nlinarith [mul_pos hK (neg_pos.2 (not_le.1 hq))]
  have h1 : -(4 * g ^ 2 * D) ≤ 2 * N * C := by
    have e : 2 * N * -(g ^ 2 * (2 / N) * D) = -(4 * (g : ℝ) ^ 2 * D) := by field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : 16 * (g + 2) * D ≤ N * Q := by
    calc _ ≤ 16 * ((g : ℝ) + 2) * ((g + 1).factorial * Q) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL hQ
  have h3 := mul_le_mul_of_nonneg_left h2 valuation_bound_submodule_2.le
  have h4 : (g + 2) * N * S ≤ (g + 2) * N * (2 * D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have h5 : 4 * (g : ℝ) ^ 2 * D ≤ 14 * (g + 2) * N * D :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  nlinarith

private theorem hermite_reduction_conditions.kernel_shifted_product_bound (h : hermite_reduction_conditions Ω) (hN : def_factorial_power_bound g ≤ N) (frame_derivative_formula : ∀ i,
    |v i| ≤ 2 / N)
    {p : (Fin g → ℝ) → ℂ} (hp : usc_locally_bounded_below p) (s : Fin g → ℝ) {n : Fin g → ℤ} (hn : n ≠ 0) :
    ‖p (fun i => v i + N * n i) * quadratic_form_complex_matrix_quadratic_forms Ω s fun i => v i + N * n i‖ ≤
      Real.exp (-((g + 2) * N)) * ‖quadratic_form_complex_matrix_quadratic_forms Ω s v‖ * Real.exp (-(2 * g)) * Real.exp (-∑ i,
        |(n i : ℝ)|) := by
  have hL := linear_growth_bound_matrix_quadratic_forms hN
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  have h1 := h.quadratic_form_shift_inequality hN frame_derivative_formula n
  have h2 : ∑ i, |v i + N * n i| ≤ 1 + N * ∑ i, |(n i : ℝ)| := by
    have e : (g : ℝ) * (2 / N) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one valuation_bound_submodule_2]; linarith
    calc _ ≤ ∑ i : Fin g, (2 / N + N * |(n i : ℝ)|) := Finset.sum_le_sum fun i _ => by
          refine (abs_add_le _ _).trans (add_le_add (frame_derivative_formula i) ?_)
          rw [abs_mul, abs_of_pos valuation_bound_submodule_2]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul,
            Finset.mul_sum]
          linarith
  have h3 : 1 ≤ ∑ i, |(n i : ℝ)| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    have e : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact e.trans (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ =>
      abs_nonneg _) (Finset.mem_univ i))
  rw [norm_mul, norm_of_theta_function_matrix_quadratic_forms, norm_of_theta_function_matrix_quadratic_forms]
  refine (mul_le_mul_of_nonneg_right (hp _) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  generalize ∑ i, |(n i : ℝ)| = S at *
  have h4 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have h5 : 3 * ((g + 2) * N * S) ≤ Real.pi * ((g + 2) * N * S) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have reduction_coordinate_height_dichotomy : (g + 2) * N ≤ (g + 2) * N * S := le_mul_of_one_le_right (by positivity) h3
  have h7 : S ≤ N * S := le_mul_of_one_le_left (by linarith) (by linarith)
  have z_sub_x_ne_zero : g * 1 ≤ g * (N * S) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith

theorem hermite_reduction_conditions.approximation_error_bound_matrix_quadratic_forms_3 (h : hermite_reduction_conditions Ω) (hN : def_factorial_power_bound g ≤ N) (frame_derivative_formula : ∀ i,
    |v i| ≤ 2 / N)
    {p : (Fin g → ℝ) → ℂ} (hp : usc_locally_bounded_below p) (s : Fin g → ℝ) :
    ‖theta_series_sum_matrix_quadratic_forms N Ω s v p - p v * quadratic_form_complex_matrix_quadratic_forms Ω s v‖ ≤ Real.exp (-((g + 2) * N)) * ‖quadratic_form_complex_matrix_quadratic_forms Ω s v‖ := by
  have valuation_bound_submodule_2 : N ≠ 0 := by
    have := linear_growth_bound_matrix_quadratic_forms hN
    rintro rfl
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    simp only [Nat.cast_zero] at *
    linarith
  have hs := summable_exp_neg_abs_shift_bound (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hs
  rw [theta_series_sum_matrix_quadratic_forms, (h.gen_set_at_j.summable_shifted_product hp valuation_bound_submodule_2 s v).tsum_eq_add_tsum_ite 0]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, add_sub_cancel_left]
  have h4 : Real.exp (-(2 * g)) * 4 ^ g ≤ 1 := by
    rw [show (-(2 * g) : ℝ) = g * -2 by ring, Real.exp_nat_mul, ← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    have e : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith [Real.exp_pos (-2), mul_le_mul e1 e1 (by norm_num) (Real.exp_pos 1).le]
  refine (tsum_of_norm_bounded (hs.1.mul_left
    (Real.exp (-((g + 2) * N)) * ‖quadratic_form_complex_matrix_quadratic_forms Ω s v‖ * Real.exp (-(2 * g)))).hasSum fun n =>
      ?_).trans ?_
  · split_ifs with hn
    · rw [norm_zero]; positivity
    · exact h.kernel_shifted_product_bound hN frame_derivative_formula hp s hn
  · rw [tsum_mul_left, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le).trans h4)

end matrix_quadratic_forms
