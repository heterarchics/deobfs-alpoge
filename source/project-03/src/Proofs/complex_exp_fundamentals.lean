import Proofs.symplectic_complex_fundamentals

namespace ring_automorphism_lifting.K

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem complex_exp_add_complex_exponential_fundamentals (s t : ℂ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [mul_add, exp_add]

theorem complex_exp_at_zero_equals_one : ex 0 = 1 := by simp [ex]

theorem complex_exp_ne_zero_complex_exponential_fundamentals (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem complex_exp_integer_pi (N : ℤ) : ex N = (-1 : ℂ) ^ N := by
  unfold ex; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem complex_exp_two_mul_integer (N : ℤ) : ex (2 * N) = 1 := by
  unfold ex
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem complex_exp_finset_sum {α : Type} (s : Finset α) (t : α → ℂ) :
    ex (∑ i ∈ s, t i) = ∏ i ∈ s, ex (t i) := by
  unfold ex; rw [Finset.mul_sum, exp_sum]

theorem complex_exp_norm_complex_exponential_fundamentals (t : ℂ) : ‖ex t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp

theorem complex_exp_differentiable_complex_exponential_fundamentals : Differentiable ℂ ex := by
  unfold ex; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem real_to_complex_additive (a b : n → ℝ) : embed_real_to_complex_complex_exponential_fundamentals (a + b) = embed_real_to_complex_complex_exponential_fundamentals a + embed_real_to_complex_complex_exponential_fundamentals b := by
  funext i; simp [embed_real_to_complex_complex_exponential_fundamentals]

omit [Fintype n] [DecidableEq n] in
theorem real_to_complex_neg (a : n → ℝ) : embed_real_to_complex_complex_exponential_fundamentals (-a) = -embed_real_to_complex_complex_exponential_fundamentals a := by
  funext i; simp [embed_real_to_complex_complex_exponential_fundamentals]

omit [Fintype n] [DecidableEq n] in
theorem real_to_complex_smul (c : ℝ) (a : n → ℝ) : embed_real_to_complex_complex_exponential_fundamentals (c • a) = (c : ℂ) • embed_real_to_complex_complex_exponential_fundamentals a := by
  funext i; simp [embed_real_to_complex_complex_exponential_fundamentals]

omit [DecidableEq n] in
theorem real_to_complex_dot_product (a b : n → ℝ) : embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [embed_real_to_complex_complex_exponential_fundamentals, dotProduct]

omit [DecidableEq n] in
theorem omega_form_additive (a b : V n) : affine_transform Ω (a + b) = affine_transform Ω a + affine_transform Ω b := by
  simp only [affine_transform, Prod.fst_add, Prod.snd_add, real_to_complex_additive, mulVec_add]; abel

omit [DecidableEq n] in
theorem omega_form_neg (a : V n) : affine_transform Ω (-a) = -affine_transform Ω a := by
  simp only [affine_transform, Prod.fst_neg, Prod.snd_neg, real_to_complex_neg, mulVec_neg]; abel

omit [DecidableEq n] in
theorem omega_form_smul (c : ℝ) (a : V n) : affine_transform Ω (c • a) = (c : ℂ) • affine_transform Ω a := by
  simp only [affine_transform, Prod.smul_fst, Prod.smul_snd, real_to_complex_smul, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem symmetric_matrix_dot_product_comm_complex_exponential_fundamentals (h : Ω.IsSymm) (x y : n → ℂ) : x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem sym_antisymmetry_identity (h : Ω.IsSymm) (a b : V n) :
    embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω b = embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ affine_transform Ω a + sym a b := by
  simp only [affine_transform, dotProduct_add, sym, real_to_complex_dot_product]
  rw [symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h (embed_real_to_complex_complex_exponential_fundamentals a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem sym_antisymmetric_complex_exponential_fundamentals (a b : V n) : sym b a = -sym a b := by
  simp only [sym]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem sym_self_zero_complex_exponential_fundamentals (a : V n) : sym a a = 0 := by
  simp only [sym]; rw [dotProduct_comm a.1]; ring

omit [DecidableEq n] in
theorem sym_add_left_complex_exponential_fundamentals_3 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem sym_add_right_complex_exponential_fundamentals_3 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem sym_smul_left_complex_exponential_fundamentals_3 (c : ℝ) (a b : V n) : sym (c • a) b = c * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_smul_right_complex_exponential_fundamentals_3 (c : ℝ) (a b : V n) : sym a (c • b) = c * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_lattice_formula (l l' : (n → ℤ) × (n → ℤ)) :
    sym (energy_vector l) (energy_vector l') = ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [sym, energy_vector, dotProduct]

omit [DecidableEq n] in
theorem dot_product_imaginary_part (x : n → ℝ) (z : n → ℂ) : (embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [embed_real_to_complex_complex_exponential_fundamentals, dotProduct]

omit [DecidableEq n] in
theorem matrix_imaginary_part_map (x : n → ℝ) : (fun i => ((Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct]

omit [DecidableEq n] in
theorem gaussian_shift_lattice (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    scaled_width_nnreal Ω (z + affine_transform Ω (energy_vector l)) =
      ex (-(embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 + 2 • z))) * scaled_width_nnreal Ω z := by
  unfold scaled_width_nnreal
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← complex_exp_add_complex_exponential_fundamentals]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 := by
    funext i; simp [embed_real_to_complex_complex_exponential_fundamentals, energy_vector]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [embed_real_to_complex_complex_exponential_fundamentals, energy_vector, dotProduct]
  rw [e1]
  have eval_rename_sum_inr_eq_aeval_map : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (m i : ℂ)) + 2 • (z + affine_transform Ω (energy_vector l))) =
      (-(embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1) + 2 • z)) + 2 * ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [affine_transform, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1) (fun i => (m i : ℂ))]
    ring
  rw [eval_rename_sum_inr_eq_aeval_map, complex_exp_add_complex_exponential_fundamentals, complex_exp_two_mul_integer, mul_one]

omit [DecidableEq n] in
theorem gaussian_negation_invariance (z : n → ℂ) : scaled_width_nnreal Ω (-z) = scaled_width_nnreal Ω z := by
  unfold scaled_width_nnreal
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem summable_gaussian_decay : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem posdef_lower_bound_complex_exponential_fundamentals {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have valuation_bound_submodule : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have poly_f : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, poly_f.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem dot_product_bound_by_sup_norm (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem gaussian_quadratic_form_bound {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (sym_implies : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = embed_real_to_complex_complex_exponential_fundamentals x := by funext i; simp [embed_real_to_complex_complex_exponential_fundamentals, hx]
  rw [e, complex_exp_norm_complex_exponential_fundamentals, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, dot_product_imaginary_part, dot_product_imaginary_part,
      matrix_imaginary_part_map, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine dot_product_bound_by_sup_norm _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact dot_product_bound_by_sup_norm _ _ fun j => by simpa using sym_implies i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := dot_product_bound_by_sup_norm _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ (embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end ring_automorphism_lifting.K
