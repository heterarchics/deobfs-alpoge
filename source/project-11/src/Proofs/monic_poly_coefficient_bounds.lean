import Proofs.number_field_degree_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField Polynomial

section term_avvrpu

variable {f : ℤ[X]} {d : ℕ}

private theorem monic_mod_degree_lt (hf : f.Monic) (hd : f.natDegree = d)
    (moller_column_decomposition : 1 ≤ d) (p : ℤ[X]) : (p %ₘ f).natDegree < d :=
  hd ▸ natDegree_modByMonic_lt p hf (by rintro rfl; simp at hd; omega)

private theorem monic_X_mod_formula (hf : f.Monic) (hd : f.natDegree = d)
    {r : ℤ[X]} (hr : r.natDegree < d) : (X * r) %ₘ f = X * r - C (r.coeff (d - 1)) * f := by
  rw [modByMonic_eq_of_dvd_sub hf (p₂ := X * r - C (r.coeff (d - 1)) * f) ⟨C (r.coeff (d - 1)),
    by ring⟩, modByMonic_eq_self_iff hf, degree_eq_natDegree hf.ne_zero, hd,
    degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_C_mul, coeff_X_mul]
  rcases Nat.lt_or_ge k d with h | h
  · rw [show k = d - 1 by omega, show d - 1 + 1 = f.natDegree by omega, hf.coeff_natDegree,
      mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1), mul_zero, sub_zero]

private theorem monic_mod_coeff_bound (hf : f.Monic) (hd : f.natDegree = d) (moller_column_decomposition : 1 ≤ d)
    {E : ℝ} (h_e_eq_zero : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) (n b : ℕ) :
    |(((X ^ n : ℤ[X]) %ₘ f).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have h_pow_identity : (1 : ℝ) ≤ 1 + E := by linarith
  have h_j_bound_2 (n : ℕ) (hn : n < d) (b : ℕ) :
      |(((X ^ n : ℤ[X]) %ₘ f).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    rw [(modByMonic_eq_self_iff hf).2
      (by rw [degree_X_pow, degree_eq_natDegree hf.ne_zero, hd]; exact_mod_cast hn), coeff_X_pow]
    split_ifs <;> simp [one_le_pow₀ h_pow_identity, pow_nonneg (zero_le_one.trans h_pow_identity)]
  induction n generalizing b with
  | zero => exact h_j_bound_2 0 (by omega) b
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact h_j_bound_2 _ hn b
    have reduce_polynomial_identity_to_S : (X ^ (n + 1) : ℤ[X]) %ₘ f = (X * ((X ^ n : ℤ[X]) %ₘ f)) %ₘ f := by
      refine modByMonic_eq_of_dvd_sub hf ⟨X * ((X ^ n : ℤ[X]) /ₘ f), ?_⟩
      linear_combination (-X) * modByMonic_add_div (X ^ n : ℤ[X]) f
    have hX : |((X * ((X ^ n : ℤ[X]) %ₘ f)).coeff b : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
      rcases b with _ | b
      · simp [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + E)]
      · rw [coeff_X_mul]; exact ih b
    rw [reduce_polynomial_identity_to_S,
      monic_X_mod_formula hf hd (monic_mod_degree_lt hf hd moller_column_decomposition _),
      coeff_sub, coeff_C_mul, show n + 1 + 1 - d = n + 1 - d + 1 by omega, pow_succ, mul_one_add]
    push_cast
    refine (abs_sub _ _).trans (add_le_add hX ?_)
    rw [abs_mul]
    exact mul_le_mul (ih _) (hE _) (abs_nonneg _) (by positivity)

private theorem root_power_expansion_number_field_height_witt {A : Type} [CommRing A] {θ : A} (hf : f.Monic)
    (hd : f.natDegree = d) (moller_column_decomposition : 1 ≤ d) (hθ : aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, ((X ^ n : ℤ[X]) %ₘ f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (aeval θ) (modByMonic_add_div (X ^ n : ℤ[X]) f)
  rw [map_add, map_mul, hθ, zero_mul, add_zero, map_pow, aeval_X] at h
  rw [← h, aeval_eq_sum_range' (monic_mod_degree_lt hf hd moller_column_decomposition _), Finset.sum_range]

end term_avvrpu

private def reduced_power_coeff (f : ℤ[X]) (d : ℕ) (i j a : Fin d) : ℤ :=
  ((X ^ ((a : ℕ) + j) : ℤ[X]) %ₘ f).coeff i

private def weighted_matrix (f : ℤ[X]) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * reduced_power_coeff f d i j a

private def determinant_mv_polynomial (f : ℤ[X]) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.univ,
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * ∏ i, reduced_power_coeff f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)

private theorem eval_equals_det (f : ℤ[X]) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (determinant_mv_polynomial f d) = (weighted_matrix f d m).det := by
  simp only [Matrix.det_apply, determinant_mv_polynomial, weighted_matrix, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Matrix.of_apply, Finset.prod_univ_sum,
    Units.smul_def, smul_eq_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun φ _ => ?_
  ring

private theorem determinant_poly_total_degree_bound (f : ℤ[X]) (d : ℕ) :
    (determinant_mv_polynomial f d).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

private theorem determinant_poly_coeff_bound (f : ℤ[X]) (d : ℕ) {T : ℝ} (valuation_subring_integral_2 : 0 ≤ T)
    (hT : ∀ i j a, |(reduced_power_coeff f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((determinant_mv_polynomial f d).coeff e : ℝ)| ≤ (d.factorial * d ^ d : ℕ) * T ^ d := by
  have log_height_bound (σ : Equiv.Perm (Fin d)) (φ : Fin d → Fin d) :
      |((MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * ∏ i, reduced_power_coeff f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℝ)| ≤ T ^ d := by
    have hX : (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ) =
        MvPolynomial.monomial (∑ i, Finsupp.single (φ i) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]; rfl
    rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    split_ifs
    · have bounded_dep_constant : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      push_cast
      rw [abs_mul, bounded_dep_constant, one_mul, Finset.abs_prod]
      calc ∏ i, |(reduced_power_coeff f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr; exact hT _ _ _
        _ = T ^ d := by simp
    · simp [pow_nonneg valuation_subring_integral_2]
  simp only [determinant_mv_polynomial, MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.univ,
        T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => log_height_bound σ φ)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

private theorem mul_theta_power_identity {A : Type} [CommRing A] {θ : A} {f : ℤ[X]} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (moller_column_decomposition : 1 ≤ d) (hθ : aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) =
      ∑ i : Fin d, weighted_matrix f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, ∑ i : Fin d, (m a * reduced_power_coeff f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_mul .. |>.trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [smul_mul_assoc, ← pow_add, root_power_expansion_number_field_height_witt hf hd moller_column_decomposition hθ, Finset.smul_sum]
        simp_rw [smul_smul, reduced_power_coeff]
    _ = ∑ i : Fin d, weighted_matrix f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        simp only [weighted_matrix, Matrix.of_apply, Finset.sum_smul]

private theorem norm_equals_det {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = d) (moller_column_decomposition : 1 ≤ d) (hθ : aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ fun a : Fin d => θ ^ (a : ℕ))
    (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (weighted_matrix f d m).det := by
  have linear_indep_lifts : LinearIndependent ℚ fun a : Fin d => (θ : F) ^ (a : ℕ) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    convert hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F)) using 1
    ext a
    simp
  have : Nonempty (Fin d) := ⟨⟨0, moller_column_decomposition⟩⟩
  let B : Module.Basis (Fin d) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank linear_indep_lifts (by simp [hrank])
  have hB (a : Fin d) : B a = (θ : F) ^ (a : ℕ) := by simp [B]
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ))) =
      (weighted_matrix f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    have hx : algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j =
        ∑ i : Fin d, ((weighted_matrix f d m i j : ℤ) : ℚ) • B i := by
      simp_rw [hB, ← map_pow, ← map_mul, mul_theta_power_identity hf hd moller_column_decomposition hθ m j, map_sum, map_zsmul,
        Int.cast_smul_eq_zsmul]
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  simpa using (RingHom.map_det (Int.castRingHom ℚ) (weighted_matrix f d m)).symm

private theorem norm_coeff_height_bound {F : Type} [Field F] [NumberField F] {d : ℕ}
    {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = d) (moller_column_decomposition : 1 ≤ d)
    (hcoeff : ∀ i, bounded_height_framework.negation_vector (f.coeff i) ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) (e : Fin
        d →₀ ℕ) :
    bounded_height_framework.negation_vector ((determinant_mv_polynomial f d).coeff e) ≤ quintic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have h_log_d_le_e : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
    linarith [Real.log_nonneg this]
  set c : ℝ := cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  have hc0 : 0 ≤ c := by positivity
  have hE (i : ℕ) : |(f.coeff i : ℝ)| ≤ Real.exp c :=
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hcoeff i))
  have hentry (i j a : Fin d) : |(reduced_power_coeff f d i j a : ℝ)| ≤ Real.exp (1 + c) ^ d := by
    refine (monic_mod_coeff_bound hf hd moller_column_decomposition (Real.exp_pos c).le hE _ _).trans ?_
    have h2 : 1 + Real.exp c ≤ Real.exp (1 + c) := by
      rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp hc0]
    calc (1 + Real.exp c) ^ ((a : ℕ) + j + 1 - d) ≤ (1 + Real.exp c) ^ d :=
          pow_le_pow_right₀ (by linarith [Real.exp_pos c]) (by omega)
      _ ≤ Real.exp (1 + c) ^ d := by gcongr
  have hK : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.exp (2 * d ^ 2) := by
    calc ((d.factorial * d ^ d : ℕ) : ℝ) ≤ ((d ^ d * d ^ d : ℕ) : ℝ) := by
          gcongr; exact Nat.factorial_le_pow d
      _ ≤ Real.exp d ^ d * Real.exp d ^ d := by
          push_cast; gcongr <;> linarith [Real.add_one_le_exp (d : ℝ)]
      _ = Real.exp (2 * d ^ 2) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hbound := (determinant_poly_coeff_bound f d (by positivity) hentry e).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add] at hbound
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
    (hbound.trans (Real.exp_le_exp.2 ?_)))
  have coefficients_realizable_as_mvpolynomials : (3 * d ^ 2 + 16 * d ^ 2 * (d + 1) ^ 3 : ℝ) ≤ 16 * (d + 2) ^ 5 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 4,
      pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3, sq_nonneg (d : ℝ)]
  simp only [c, cubic_degree_bound_number_field_height_witt, quintic_degree_bound_number_field_height_witt]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right coefficients_realizable_as_mvpolynomials (zero_le_one.trans h_log_d_le_e), sq_nonneg (d : ℝ)]

theorem norm_polynomial_existence {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : number_field_power_basis_structure F d θ f Δ co) :
    ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, bounded_height_framework.negation_vector (Nf.coeff a) ≤ quintic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ∧
      ∀ m : Fin d → ℤ,
        MvPolynomial.eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
  have moller_column_decomposition : 1 ≤ d := hT.finrank_eq ▸ Module.finrank_pos
  refine ⟨determinant_mv_polynomial f d, determinant_poly_total_degree_bound f d,
    norm_coeff_height_bound hT.monic hT.natDegree_eq moller_column_decomposition hT.coeff_height_bound,
    fun m => ?_⟩
  rw [eval_equals_det, norm_equals_det hT.monic hT.natDegree_eq moller_column_decomposition hT.aeval_eq_zero
    hT.finrank_eq hT.linearIndependent]

end multivariate_polynomial_homogeneous.number_field_height_witt
