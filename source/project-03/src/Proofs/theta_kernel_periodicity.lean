module
public import Proofs.shifted_box_lattice_injectivity

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_kernel_quasi_periodicity

open Complex Matrix MeasureTheory

variable {g M : ℕ}

private def theta_function_kernel (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma theta_series_as_tsum_gaussian_theta_transformations_3 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) : theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = ∑' n, theta_function_kernel M τ z c n :=
  rfl

private lemma theta_kernel_shift_identity {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u m z B P : Fin g → ℂ) (k : ℤ) (hk : u ⬝ᵥ P - m ⬝ᵥ B = k) :
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B))) =
      exp (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z)) *
        exp (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B))) := by
  have hsym : m ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  have he : Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B)) =
      (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z) +
        (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B)))) + k * (2 * Real.pi * I) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (2 * Real.pi * I) * hk - (Real.pi * I) * hsym
  rw [he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma dot_product_integer_expansion (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (n p q : Fin g → ℤ) :
    (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (M : ℂ) * p j) -
        (fun j => (M : ℂ) * q j) ⬝ᵥ (fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, (M * n j * p j + (c.1 j : ℕ) * p j - q j * (c.2 j : ℕ)) : ℤ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma theta_kernel_translation_rule {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    theta_function_kernel M τ (z + scaled_integer_combination τ M p q) c n =
      exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
          2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)) *
        theta_function_kernel M τ z c (n + fun j => (M : ℤ) * q j) := by
  have h := theta_kernel_shift_identity hτ (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M)
    (fun j => (M : ℂ) * q j) z (fun j => ((c.2 j : ℕ) : ℂ) / M) (fun j => (M : ℂ) * p j) _
    (dot_product_integer_expansion hM c n p q)
  have hu : ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + fun j => (M : ℂ) * q j) =
      fun j => (((n + fun j => (M : ℤ) * q j) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hu] at h
  unfold theta_function_kernel scaled_integer_combination
  convert h using 3

theorem theta_function_quasi_periodicity {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) :
    ∃ E : ℂ, E ≠ 0 ∧ ∀ c : derivation_rank_kernel_structure g M,
      theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + scaled_integer_combination τ M p q) c = E * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  refine ⟨exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)), exp_ne_zero _, fun c => ?_⟩
  rw [theta_series_as_tsum_gaussian_theta_transformations_3, theta_series_as_tsum_gaussian_theta_transformations_3]
  simp_rw [theta_kernel_translation_rule hτ hM p q z c]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight (fun j => (M : ℤ) * q j)).tsum_eq (theta_function_kernel M τ z c)

private def real_to_complex_linear_map_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun image_of_X_in_quotient := (fun j => (image_of_X_in_quotient.1 j : ℂ)) + τ *ᵥ fun j => (image_of_X_in_quotient.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma real_to_complex_linear_map_apply (τ : Matrix (Fin g) (Fin g) ℂ)
    (image_of_X_in_quotient : (Fin g → ℝ) × (Fin g → ℝ)) :
    real_to_complex_linear_map_gaussian_theta_transformations τ image_of_X_in_quotient = (fun j => (image_of_X_in_quotient.1 j : ℂ)) + τ *ᵥ fun j => (image_of_X_in_quotient.2 j : ℂ) :=
  rfl

private lemma imaginary_part_of_matrix_vector (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma real_to_complex_map_injective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    Function.Injective (real_to_complex_linear_map_gaussian_theta_transformations τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have hasFDeriv_im_of_hasDerivAt : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [real_to_complex_linear_map_apply, imaginary_part_of_matrix_vector] using this
    simp [hasFDeriv_im_of_hasDerivAt] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [real_to_complex_linear_map_apply, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma real_to_complex_map_surjective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    Function.Surjective (real_to_complex_linear_map_gaussian_theta_transformations τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (real_to_complex_map_injective hτ)

private lemma floor_approximation_in_lattice (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    real_to_complex_linear_map_gaussian_theta_transformations τ (x, y) - scaled_integer_combination τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ shifted_box_set τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [scaled_integer_combination, real_to_complex_linear_map_apply, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma floor_div_bounded_by_ceil {M : ℕ} (hM : 0 < M) {t R : ℝ} (ht : |t| ≤ R) :
    ⌊t / M⌋ ∈ Set.Icc (-⌈R / M⌉) ⌈R / M⌉ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : -R / M ≤ t / M := div_le_div_of_nonneg_right (by linarith [neg_abs_le t]) hM'.le
  have h2 : t / M ≤ R / M := div_le_div_of_nonneg_right (le_trans (le_abs_self t) ht) hM'.le
  constructor
  · calc -⌈R / M⌉ = ⌊-(R / M)⌋ := Int.floor_neg.symm
      _ ≤ ⌊t / M⌋ := Int.floor_mono (by rw [neg_div] at h1; exact h1)
  · exact (Int.floor_le_ceil _).trans (Int.ceil_mono h2)

theorem periodic_function_compact_integral_finite {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ENNReal}
    (hper : ∀ p q, ∀ᵐ z, f (z + scaled_integer_combination τ M p q) = f z)
    (hD : ∫⁻ z in shifted_box_set τ M, f z < ⊤) {K : Set (Fin g → ℂ)} (hK : IsCompact K) :
    ∫⁻ z in K, f z < ⊤ := by
  let e := (LinearEquiv.ofBijective (real_to_complex_linear_map_gaussian_theta_transformations τ)
    ⟨real_to_complex_map_injective hτ, real_to_complex_map_surjective hτ⟩).toContinuousLinearEquiv
  have hK' : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.2 hK
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  let N : ℤ := ⌈R / M⌉
  let S : Finset ((Fin g → ℤ) × (Fin g → ℤ)) :=
    Finset.Icc (fun _ => -N) (fun _ => N) ×ˢ Finset.Icc (fun _ => -N) (fun _ => N)
  let T : S → Set (Fin g → ℂ) := fun scaled_rational_vector_pair =>
    (fun z => z - scaled_integer_combination τ M scaled_rational_vector_pair.1.1 scaled_rational_vector_pair.1.2) ⁻¹' shifted_box_set τ M
  have hcover : K ⊆ ⋃ scaled_rational_vector_pair, T scaled_rational_vector_pair := by
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := real_to_complex_map_surjective hτ z
    have hxy : ‖(x, y)‖ ≤ R := hR _ (by exact hz)
    have hx : ∀ j, |x j| ≤ R := fun j =>
      ((norm_le_pi_norm x j).trans (norm_fst_le (x, y))).trans hxy
    have hy : ∀ j, |y j| ≤ R := fun j =>
      ((norm_le_pi_norm y j).trans (norm_snd_le (x, y))).trans hxy
    refine Set.mem_iUnion.2 ⟨⟨(fun j => ⌊x j / M⌋, fun j => ⌊y j / M⌋), ?_⟩,
      floor_approximation_in_lattice τ hM x y⟩
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨fun j => (floor_div_bounded_by_ceil hM (hx j)).1, fun j => (floor_div_bounded_by_ceil hM (hx j)).2⟩,
      ⟨fun j => (floor_div_bounded_by_ceil hM (hy j)).1, fun j => (floor_div_bounded_by_ceil hM (hy j)).2⟩⟩
  have hT : ∀ scaled_rational_vector_pair, ∫⁻ z in T scaled_rational_vector_pair, f z = ∫⁻ z in shifted_box_set τ M, f z := by
    intro scaled_rational_vector_pair
    set v := scaled_integer_combination τ M scaled_rational_vector_pair.1.1 scaled_rational_vector_pair.1.2
    have h_next_component := (MeasurableEquiv.subRight v).measurableEmbedding
    have hmp : MeasurePreserving (fun z => z - v) volume volume := measurePreserving_sub_right _ v
    calc ∫⁻ z in T scaled_rational_vector_pair, f z = ∫⁻ z in T scaled_rational_vector_pair, (fun w => f (w + v)) (z - v) := by
          simp only [sub_add_cancel]
      _ = ∫⁻ w in shifted_box_set τ M, f (w + v) :=
          hmp.setLIntegral_comp_preimage_emb h_next_component (fun w => f (w + v)) (shifted_box_set τ M)
      _ = ∫⁻ w in shifted_box_set τ M, f w := lintegral_congr_ae (ae_restrict_of_ae (hper _ _))
  calc ∫⁻ z in K, f z ≤ ∫⁻ z in ⋃ scaled_rational_vector_pair, T scaled_rational_vector_pair, f z := lintegral_mono_set hcover
    _ ≤ ∑' scaled_rational_vector_pair, ∫⁻ z in T scaled_rational_vector_pair, f z := lintegral_iUnion_le _ _
    _ < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun scaled_rational_vector_pair _ => by rw [hT scaled_rational_vector_pair]; exact hD

end bounded_height_framework.gaussian_theta_transformations.theta_kernel_quasi_periodicity
