module
public import Proofs.torus_projection_lift
public import Proofs.theta_series_shift

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private def fin_to_int_embedding_gaussian_theta_transformations {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma map_add_gaussian_theta_transformations (u v : Fin g → ℤ) : int_to_complex_embedding_gaussian_theta_transformations_2 (u + v) = int_to_complex_embedding_gaussian_theta_transformations_2 u + int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma cast_sub_vec (u v : Fin g → ℤ) : int_to_complex_embedding_gaussian_theta_transformations_2 (u - v) = int_to_complex_embedding_gaussian_theta_transformations_2 u - int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma map_smul_gaussian_theta_transformations (m : ℤ) (u : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (m • u) = (m : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 u := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma map_neg_gaussian_theta_transformations (u : Fin g → ℤ) : int_to_complex_embedding_gaussian_theta_transformations_2 (-u) = -int_to_complex_embedding_gaussian_theta_transformations_2 u := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma map_zero_gaussian_theta_transformations : int_to_complex_embedding_gaussian_theta_transformations_2 (0 : Fin g → ℤ) = 0 := by
  ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma dot_product_preserved (u v : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 u ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]

private lemma dft_basis_formula {M : ℕ} (a : Fin g → Fin M) :
    rational_embedding_gaussian_theta_transformations M a = (M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 (fin_to_int_embedding_gaussian_theta_transformations a) := by
  ext j; simp [rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2, fin_to_int_embedding_gaussian_theta_transformations, div_eq_inv_mul]

private lemma dft_dot_shift_invariance {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) :
    rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (u + (M : ℤ) • m) =
      rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 u + ((fin_to_int_embedding_gaussian_theta_transformations a ⬝ᵥ m : ℤ) : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [map_add_gaussian_theta_transformations, map_smul_gaussian_theta_transformations, dotProduct_add, dotProduct_smul]
  congr 1
  rw [dft_basis_formula, smul_dotProduct, dot_product_preserved]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma exp_periodic_2 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma geometric_sum_roots_of_unity_gaussian_theta_transformations_2 {M : ℕ} [NeZero M] (t : ℤ) :
    ∑ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set ζ : ℂ := exp (2 * Real.pi * I * t / M) with hζ
  have log_height_bound_2 : ∀ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) = ζ ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [log_height_bound_2]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hdvd
  · obtain ⟨s, hs⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, show (2 * Real.pi * I * t / M : ℂ) = s * (2 * Real.pi * I) by
        rw [hs, div_eq_iff hM]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I s
    simp [h1]
  · have kernel_nonzero : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * I) * (t : ℂ) = (2 * Real.pi * I) * ((M : ℂ) * n) := by
        rw [div_eq_iff hM] at hn
        rw [hn]
        ring
      exact_mod_cast mul_left_cancel₀ hpi h2
    have h_extra_hypothesis_9 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨t, by field_simp⟩
    rw [geom_sum_eq kernel_nonzero, h_extra_hypothesis_9, sub_self, zero_div]

private lemma multidim_roots_of_unity_sum_gaussian_theta_transformations_2 {M : ℕ} [NeZero M] (t : Fin g → ℤ) :
    ∑ a : Fin g → Fin M, exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 t)) =
      if ∀ j, (M : ℤ) ∣ t j then (M : ℂ) ^ g else 0 := by
  have H_product_rule : ∀ a : Fin g → Fin M, exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 t)) =
      ∏ j, exp (2 * Real.pi * I * (((a j : ℕ) : ℂ) / M * t j)) := by
    intro a
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [H_product_rule]
  rw [← Fintype.prod_sum (fun j (k : Fin M) => exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t j)))]
  simp_rw [geometric_sum_roots_of_unity_gaussian_theta_transformations_2]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma dft_injective_on_range {M : ℕ} [NeZero M] (q : Fin g → Fin M) :
    (∀ j, (M : ℤ) ∣ fin_to_int_embedding_gaussian_theta_transformations q j) ↔ q = 0 := by
  constructor
  · intro h
    funext j
    have hlt : |fin_to_int_embedding_gaussian_theta_transformations q j| < M := by
      rw [abs_of_nonneg (by simp [fin_to_int_embedding_gaussian_theta_transformations])]
      simp [fin_to_int_embedding_gaussian_theta_transformations]
    have h0 := Int.eq_zero_of_abs_lt_dvd (h j) hlt
    apply Fin.ext
    simp only [fin_to_int_embedding_gaussian_theta_transformations] at h0
    simp only [Pi.zero_apply, Fin.val_zero]
    exact_mod_cast h0
  · rintro rfl j
    simp [fin_to_int_embedding_gaussian_theta_transformations]

private lemma lift_mod_reduce {M : ℕ} (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    fin_to_int_embedding_gaussian_theta_transformations (residue_map_dual_number_valuation M hM u) j = u j % (M : ℤ) := by
  simp only [fin_to_int_embedding_gaussian_theta_transformations, residue_map_dual_number_valuation]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

private lemma periodic_sum_shift {M : ℕ} [NeZero M] (φ : (Fin g → ℤ) → ℂ)
    (hφ : ∀ u m, φ (u + (M : ℤ) • m) = φ u) (t : Fin g → ℤ) :
    ∑ q : Fin g → Fin M, φ (fin_to_int_embedding_gaussian_theta_transformations q + t) = ∑ q : Fin g → Fin M, φ (fin_to_int_embedding_gaussian_theta_transformations q) := by
  have hM : 0 < M := NeZero.pos M
  have key : ∀ u, φ u = φ (fin_to_int_embedding_gaussian_theta_transformations (residue_map_dual_number_valuation M hM u)) := by
    intro u
    have hu : u = fin_to_int_embedding_gaussian_theta_transformations (residue_map_dual_number_valuation M hM u) + (M : ℤ) • (fun j => u j / (M : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift_mod_reduce]
      exact (Int.emod_add_mul_ediv (u j) M).symm
    conv_lhs => rw [hu]
    exact hφ _ _
  refine Fintype.sum_bijective (fun q => residue_map_dual_number_valuation M hM (fin_to_int_embedding_gaussian_theta_transformations q + t)) ?_ _ _
    (fun q => key _)
  refine (Finite.injective_iff_bijective).mp fun q q' h => ?_
  funext j
  have h1 := congrArg (fun r : Fin g → Fin M => fin_to_int_embedding_gaussian_theta_transformations r j) h
  simp only [lift_mod_reduce, Pi.add_apply] at h1
  have h2 : fin_to_int_embedding_gaussian_theta_transformations q j % (M : ℤ) = fin_to_int_embedding_gaussian_theta_transformations q' j % (M : ℤ) :=
    Int.ModEq.add_right_cancel' (t j) h1
  have hq : ∀ r : Fin g → Fin M, 0 ≤ fin_to_int_embedding_gaussian_theta_transformations r j ∧ fin_to_int_embedding_gaussian_theta_transformations r j < M := fun r => by
    simp [fin_to_int_embedding_gaussian_theta_transformations]
  rw [Int.emod_eq_of_lt (hq q).1 (hq q).2, Int.emod_eq_of_lt (hq q').1 (hq q').2] at h2
  apply Fin.ext
  simp only [fin_to_int_embedding_gaussian_theta_transformations] at h2
  exact_mod_cast h2


private def theta_transform_kernel (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (q p : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 p ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p) + 2 * Real.pi * I * M * (int_to_complex_embedding_gaussian_theta_transformations_2 p ⬝ᵥ z)) *
    f (z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p))

private lemma theta_kernel_periodic {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : modular_form_transformation_property (M ^ 2) τ f) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_transform_kernel M τ f (q + (M : ℤ) • n) p z = theta_transform_kernel M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_transform_kernel
  have hz : z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 (q + (M : ℤ) • n) + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p) =
      (z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p)) + int_to_complex_embedding_gaussian_theta_transformations_2 n := by
    rw [map_add_gaussian_theta_transformations, map_smul_gaussian_theta_transformations]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).1)]

private lemma theta_periodic_in_momentum {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {f : (Fin g → ℂ) → ℂ} (hf : modular_form_transformation_property (M ^ 2) τ f) (q p n : Fin g → ℤ)
    (z : Fin g → ℂ) :
    theta_transform_kernel M τ f q (p + (M : ℤ) • n) z = theta_transform_kernel M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_transform_kernel
  have hz : z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (p + (M : ℤ) • n)) =
      (z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p)) + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n := by
    rw [map_add_gaussian_theta_transformations, map_smul_gaussian_theta_transformations, mulVec_add, mulVec_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).2), ← mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← exp_periodic_2 _ ((M : ℤ) * (n ⬝ᵥ q))]
  congr 1
  have hs := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ (int_to_complex_embedding_gaussian_theta_transformations_2 p) (int_to_complex_embedding_gaussian_theta_transformations_2 n)
  rw [map_add_gaussian_theta_transformations, map_smul_gaussian_theta_transformations]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_natCast, Int.cast_mul,
    ← dot_product_preserved, Nat.cast_pow]
  rw [hs]
  field_simp
  ring

private lemma theta_shift_charge {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (q p q₀ : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_transform_kernel M τ f q p (z + (M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 q₀) = theta_transform_kernel M τ f (q + q₀) p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_transform_kernel
  have hz : z + (M : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 q₀ + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p) =
      z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 (q + q₀) + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p) := by
    rw [map_add_gaussian_theta_transformations]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz]
  congr 1
  rw [← exp_periodic_2 _ (-(p ⬝ᵥ q₀))]
  congr 1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dot_product_preserved, Int.cast_neg]
  field_simp
  ring

private lemma theta_quadratic_shift_gaussian_theta_transformations_3 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (f : (Fin g → ℂ) → ℂ) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_transform_kernel M τ f q p (z + (M : ℂ)⁻¹ • (τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) =
      exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) +
        2 * Real.pi * I * M * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ z))) * theta_transform_kernel M τ f q (p + n) z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold theta_transform_kernel
  have hz : z + (M : ℂ)⁻¹ • (τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 p) =
      z + (M : ℂ)⁻¹ • (int_to_complex_embedding_gaussian_theta_transformations_2 q + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (p + n)) := by
    rw [map_add_gaussian_theta_transformations, mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hs := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ (int_to_complex_embedding_gaussian_theta_transformations_2 p) (int_to_complex_embedding_gaussian_theta_transformations_2 n)
  rw [map_add_gaussian_theta_transformations]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_eq_mul]
  rw [hs]
  field_simp
  ring

private lemma theta_differentiable_gaussian_theta_transformations_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (q p : Fin g → ℤ) :
    Differentiable ℂ (theta_transform_kernel M τ f q p) := by
  have h_linear_map : Differentiable ℂ fun z : Fin g → ℂ => int_to_complex_embedding_gaussian_theta_transformations_2 p ⬝ᵥ z := by
    unfold dotProduct; fun_prop
  unfold theta_transform_kernel
  exact (((h_linear_map.const_mul _).const_add _).cexp).mul (hf.comp (differentiable_id.add_const _))

private def phase_factor_gaussian_theta_transformations_2 {M : ℕ} (a : Fin g → Fin M) (q : Fin g → ℤ) : ℂ :=
  exp (-(2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 q)))

private lemma phase_factor_periodic {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) : phase_factor_gaussian_theta_transformations_2 a (u + (M : ℤ) • m) = phase_factor_gaussian_theta_transformations_2 a u := by
  unfold phase_factor_gaussian_theta_transformations_2
  rw [dft_dot_shift_invariance, ← exp_periodic_2 _ (fin_to_int_embedding_gaussian_theta_transformations a ⬝ᵥ m)]
  congr 1
  ring

private lemma phase_factor_subtraction {M : ℕ} (a : Fin g → Fin M) (u n : Fin g → ℤ) :
    phase_factor_gaussian_theta_transformations_2 a (u - n) =
      exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) * phase_factor_gaussian_theta_transformations_2 a u := by
  unfold phase_factor_gaussian_theta_transformations_2
  rw [← Complex.exp_add, cast_sub_vec, dotProduct_sub]
  congr 1
  ring

private def double_sum_theta_projection (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → Fin M) (z : Fin g → ℂ) : ℂ :=
  ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
    phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) * phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) *
      theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) (fin_to_int_embedding_gaussian_theta_transformations p) z

private lemma double_sum_proportional_to_scaled_theta {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {f : (Fin g → ℂ) → ℂ} (hf : modular_form_transformation_property (M ^ 2) τ f) (a b : Fin g → Fin M) :
    ∃ s : ℂ, ∀ z, double_sum_theta_projection M τ f a b z = s * theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) (a, b) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set H : (Fin g → ℂ) → ℂ := fun w => double_sum_theta_projection M τ f a b ((M : ℂ)⁻¹ • w) with hH
  have hdiff : Differentiable ℂ H := by
    have hS := fun q p => (theta_differentiable_gaussian_theta_transformations_3 M τ hf.1 q p).comp
      (differentiable_id.const_smul ((M : ℂ)⁻¹))
    simp only [hH, double_sum_theta_projection]
    refine Differentiable.fun_sum fun q _ => Differentiable.fun_sum fun p _ => ?_
    exact (hS _ _).const_mul _
  have h₁ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + int_to_complex_embedding_gaussian_theta_transformations_2 n) =
      exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) * H w := by
    intro n w
    simp only [hH, double_sum_theta_projection, smul_add, theta_shift_charge, Finset.mul_sum]
    have := periodic_sum_shift (M := M) (fun u => ∑ p : Fin g → Fin M,
      phase_factor_gaussian_theta_transformations_2 a (u - n) * phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) *
        theta_transform_kernel M τ f u (fin_to_int_embedding_gaussian_theta_transformations p) ((M : ℂ)⁻¹ • w)) (fun u m => by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [theta_kernel_periodic hf, add_sub_right_comm, phase_factor_periodic]) n
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [phase_factor_subtraction]
    ring
  have h₂ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) =
      exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) -
        2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (w + rational_embedding_gaussian_theta_transformations M b))) * H w := by
    intro n w
    simp only [hH, double_sum_theta_projection, smul_add, theta_quadratic_shift_gaussian_theta_transformations_3 hτ.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := periodic_sum_shift (M := M) (fun u =>
      phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) * phase_factor_gaussian_theta_transformations_2 b (-(u - n)) *
        theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) u ((M : ℂ)⁻¹ • w)) (fun u m => by
          rw [theta_periodic_in_momentum hτ.1 hf, add_sub_right_comm, neg_add, ← smul_neg,
            phase_factor_periodic]) n
    simp only [add_sub_cancel_right] at this
    have exp_nilpotent_intertiner : exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) -
        2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (w + rational_embedding_gaussian_theta_transformations M b))) =
        exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) +
          2 * Real.pi * I * M * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (M : ℂ)⁻¹ • w))) *
        exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M b ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-n))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [map_neg_gaussian_theta_transformations, dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_comm
        (rational_embedding_gaussian_theta_transformations M b)]
      simp only [smul_eq_mul]
      field_simp
      ring
    set E := exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) +
      2 * Real.pi * I * M * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (M : ℂ)⁻¹ • w))) with hE
    calc _ = E * ∑ p : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) *
          phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) *
            theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) (fin_to_int_embedding_gaussian_theta_transformations p + n) ((M : ℂ)⁻¹ • w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show -(fin_to_int_embedding_gaussian_theta_transformations p - n) = -fin_to_int_embedding_gaussian_theta_transformations p - -n by abel, phase_factor_subtraction]
          rw [exp_nilpotent_intertiner]
          ring
  obtain ⟨s, hs⟩ := theta_uniqueness theta_span_submodule_main hτ (rational_embedding_gaussian_theta_transformations M a)
    (rational_embedding_gaussian_theta_transformations M b) hdiff h₁ h₂
  refine ⟨s, fun z => ?_⟩
  have hz := hs ((M : ℂ) • z)
  simp only [hH, smul_smul, inv_mul_cancel₀ hM, one_smul] at hz
  rw [hz, theta_sum_decomposition_gaussian_theta_transformations]


private lemma sum_over_all_projections {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M, double_sum_theta_projection M τ f a b z =
      (M : ℂ) ^ g * (M : ℂ) ^ g * f z := by
  have hχ : ∀ q : Fin g → Fin M, ∑ a : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) =
      if q = 0 then (M : ℂ) ^ g else 0 := by
    intro q
    have h : ∀ a : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) =
        exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-fin_to_int_embedding_gaussian_theta_transformations q))) := by
      intro a
      unfold phase_factor_gaussian_theta_transformations_2
      rw [map_neg_gaussian_theta_transformations, dotProduct_neg, mul_neg]
    simp_rw [h, multidim_roots_of_unity_sum_gaussian_theta_transformations_2]
    simp only [Pi.neg_apply, Int.dvd_neg, dft_injective_on_range]
  have hψ : ∀ p : Fin g → Fin M, ∑ b : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) =
      if p = 0 then (M : ℂ) ^ g else 0 := by
    intro p
    have h : ∀ b : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) =
        exp (2 * Real.pi * I * (rational_embedding_gaussian_theta_transformations M b ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (fin_to_int_embedding_gaussian_theta_transformations p))) := by
      intro b
      unfold phase_factor_gaussian_theta_transformations_2
      rw [map_neg_gaussian_theta_transformations, dotProduct_neg, mul_neg, neg_neg]
    simp_rw [h, multidim_roots_of_unity_sum_gaussian_theta_transformations_2, dft_injective_on_range]
  have h0 : theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations (0 : Fin g → Fin M)) (fin_to_int_embedding_gaussian_theta_transformations (0 : Fin g → Fin M)) z =
      f z := by
    have hr : fin_to_int_embedding_gaussian_theta_transformations (0 : Fin g → Fin M) = 0 := by
      funext j
      simp [fin_to_int_embedding_gaussian_theta_transformations]
    simp [theta_transform_kernel, hr, map_zero_gaussian_theta_transformations]
  calc _ = ∑ a : Fin g → Fin M, ∑ q : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) * phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) *
          theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) (fin_to_int_embedding_gaussian_theta_transformations p) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) * phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) *
          theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) (fin_to_int_embedding_gaussian_theta_transformations p) z := Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ p : Fin g → Fin M,
        ∑ b : Fin g → Fin M,
          phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q) * phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p) *
          theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) (fin_to_int_embedding_gaussian_theta_transformations p) z :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
        (∑ a : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 a (fin_to_int_embedding_gaussian_theta_transformations q)) *
          (∑ b : Fin g → Fin M, phase_factor_gaussian_theta_transformations_2 b (-fin_to_int_embedding_gaussian_theta_transformations p)) *
            theta_transform_kernel M τ f (fin_to_int_embedding_gaussian_theta_transformations q) (fin_to_int_embedding_gaussian_theta_transformations p) z := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        simp only [hχ, hψ]
        rw [Fintype.sum_eq_single 0 fun q hq => by simp [hq]]
        rw [Fintype.sum_eq_single 0 fun p hp => by simp [hp]]
        simp only [↓reduceIte, h0]

theorem f_in_span_of_theta_functions {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {f : (Fin g → ℂ) → ℂ}
    (hf : modular_form_transformation_property (M ^ 2) τ f) :
    f ∈ Submodule.span ℂ
      (Set.range fun c : derivation_rank_kernel_structure g M => fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) c) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  have house_pow_le_pow_house : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM)
  choose s hs using double_sum_proportional_to_scaled_theta hτ hf
  have hf' : f = ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
      (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * s a b) •
        fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) (a, b) := by
    funext z
    have h := sum_over_all_projections (M := M) τ f z
    simp only [hs] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc f z = (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ((M : ℂ) ^ g * (M : ℂ) ^ g)) * f z := by
          rw [inv_mul_cancel₀ house_pow_le_pow_house, one_mul]
      _ = ((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
          s a b * theta_series_with_shift_gaussian_theta_transformations_3 M τ ((M : ℂ) • z) (a, b) := by rw [mul_assoc, ← h]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hf']
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)


end bounded_height_framework_2.gaussian_theta_transformations
