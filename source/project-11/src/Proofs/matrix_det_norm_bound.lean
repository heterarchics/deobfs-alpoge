import Proofs.number_field_degree_bounds
import Proofs.house_bound_infinite_places

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField

private theorem matrix_determinant_norm_bound_number_field_height_witt {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := by
  have h := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) hc
  simp only [NormedField.toAbsoluteValue_apply, nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc0 _))
  exact_mod_cast Nat.factorial_le_pow _

theorem algebraic_integer_coefficient_log_bound (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (hd : Module.finrank ℚ F = d) (h_nat_degree_bound : f.Monic)
    (total_coeff_degree : f.natDegree = d) (bounded_integral_power_and_root : Polynomial.aeval θ f = 0)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) (hΔ : Δ ≠ 0)
    (h_last_intro : bounded_height_framework.negation_vector Δ ≤ 4 * (d + 1) ^ 3 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) (x : 𝓞 F) (v : Fin d → ℤ)
    (boolean_component_weight : (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)) (a : Fin d) :
    bounded_height_framework.negation_vector (v a) ≤ Real.log (max 1 (house (x : F))) + cubic_degree_bound_number_field_height_witt d *
        bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  set H : ℝ := max 1 (house (θ : F))
  set X : ℝ := max 1 (house (x : F))
  set C : ℝ := max 1 |(Δ : ℝ)|
  have hH : 1 ≤ H := le_max_left _ _
  have hX : 1 ≤ X := le_max_left _ _
  have hC : 1 ≤ C := le_max_left _ _
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    convert hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F)) using 1
    ext j
    simp
  have : Nonempty (Fin d) := ⟨a⟩
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ
    (by rw [Fintype.card_fin, hd])
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hd, Fintype.card_fin])
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hb : ⇑b = fun j : Fin d => (θ : F) ^ (j : ℕ) :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have m_eq_n_mul_two_t : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  rw [m_eq_n_mul_two_t, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := Algebra.discr_isIntegral ℚ fun j => by
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by rw [← hn]; simp)
  have det_bound_divisibility : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs quadratic_form_real_part_nonnegativity
    nlinarith [norm_nonneg M.det]
  have h_aeval_eq_zero : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) boolean_component_weight
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    change (Δ : ℂ) * e i (algebraMap (𝓞 F) F x) = _ at h
    simp [Matrix.mulVec, dotProduct, M, h, mul_comm]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun (congrArg M.adjugate.mulVec h_aeval_eq_zero) a
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have h_p_divides : ∀ i j, ‖M i j‖ ≤ H ^ d := fun i j => by
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house _ _).trans
      (le_max_right _ _)) _).trans (pow_le_pow_right₀ hH j.isLt.le)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := fun i => by
    rw [Matrix.adjugate_apply]
    simpa using matrix_determinant_norm_bound_number_field_height_witt (M.updateRow i (Pi.single a 1))
      (pow_nonneg (zero_le_one.trans hH) d) fun k l => by
      rcases eq_or_ne k i with rfl | hk
      · rw [Matrix.updateRow_self]
        exact (by by_cases hl : l = a <;> simp [hl] : ‖(Pi.single a 1 : Fin d → ℂ) l‖ ≤ 1).trans
          (one_le_pow₀ hH)
      · rw [Matrix.updateRow_ne hk]
        exact h_p_divides k l
  have hrhs : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ C * X := fun i => by
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((norm_embedding_le_house _ _).trans (le_max_right _ _))
      (norm_nonneg _) (by positivity)
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast a.pos
  have hbound : max 1 |(v a : ℝ)| ≤ d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le moller_column_decomposition
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ moller_column_decomposition) (one_le_pow₀ (one_le_pow₀ hH))))
      (one_le_mul_of_one_le_of_one_le hC hX)) ?_
    calc |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) det_bound_divisibility
      _ = ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := by
        rw [← hca, norm_mul, Complex.norm_intCast]
      _ ≤ ∑ _i : Fin d, (d : ℝ) ^ d * (H ^ d) ^ d * (C * X) :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (hadj i) (hrhs i) (norm_nonneg _) (by positivity)
      _ = d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X) := by simp [mul_assoc]
  have hL : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    simp only [bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system]
    linarith [Real.log_nonneg h]
  have moller_character_formula : (0 : ℝ) < d := by linarith
  have hP : 0 < (d : ℝ) ^ d * (H ^ d) ^ d := by
    have : 0 < H := by linarith
    positivity
  have nonvanishing_log_representation : Real.log (d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X)) =
      Real.log d + (d * Real.log d + d * (d * Real.log H)) + (Real.log C + Real.log X) := by
    rw [Real.log_mul (by positivity) (by nlinarith), Real.log_mul moller_character_formula.ne' hP.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by linarith) (by linarith),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have log_place_lower_bound := (Real.log_le_log (by positivity) hbound).trans_eq nonvanishing_log_representation
  have log_le_id_2 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos moller_character_formula).trans (by linarith)
  have t1 : (d : ℝ) * Real.log d ≤ d * d := mul_le_mul_of_nonneg_left log_le_id_2 moller_character_formula.le
  have t2 : (d : ℝ) * (d * Real.log H) ≤ d * (d * (2 * (d + 1) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)) := by gcongr
  have log_delta_bound : Real.log C ≤ 4 * (d + 1) ^ 3 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := h_last_intro
  change Real.log (max 1 |(v a : ℝ)|) ≤ _
  simp only [cubic_degree_bound_number_field_height_witt]
  push_cast
  nlinarith [mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3) (sub_nonneg.2 hL),
    mul_nonneg (mul_nonneg moller_character_formula.le moller_character_formula.le) (sub_nonneg.2 hL)]

end multivariate_polynomial_homogeneous.number_field_height_witt
