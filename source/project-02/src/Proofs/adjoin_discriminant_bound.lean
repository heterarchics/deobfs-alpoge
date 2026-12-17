module
public import Proofs.valuation_poly_annihilation
public import Proofs.schur_vanishing_degree_bound
public import Proofs.growth_bound_consequence
public import Proofs.univariate_coefficient_bounds
public import Proofs.primitive_element
public import Proofs.discriminant_embedding_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.primitive_element_discriminant_bounds
open NumberField Module Polynomial bounded_height_framework.V.algebraic_independence_bounding

theorem log_discr_bound_from_power_relation {g : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E)
    (hV : bounded_finset_derivation_height_main g V) :
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)),
      finrank F (IntermediateField.adjoin F (V : Set E)) ≤ (g + 1) ^ g ∧
      ∃ c : ℕ, c ≤ ((g + 1) ^ g) ^ 2 * g ∧
        Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
          ((finrank ℚ (IntermediateField.adjoin F (V : Set E)) *
            factorial_power_bound_matrix_quadratic_forms_3 (finrank ℚ (IntermediateField.adjoin F (V : Set E))) c g : ℕ) : ℝ) +
          finrank F (IntermediateField.adjoin F (V : Set E)) * Real.log |(discr F : ℝ)| := by
  classical
  set K := IntermediateField.adjoin F (V : Set E) with hK
  have coefficients_realizable_as_mvpolynomials : ∀ t ∈ V, ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ i, |p.coeff i| ≤ 2 ^ g) ∧
      aeval t p = 0 := by
    intro t ht
    obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_coeff_degree_3⟩ := hV.2 t ht
    obtain ⟨p, hp0, hpd, hpc, hpe⟩ := univariate_reduction_bounded_coefficients h_alg_indep_apply h_second_component_24
    exact ⟨p, hp0, hpd, hpc, by rw [← hpe E t]; exact h_coeff_degree_3⟩
  have hint : ∀ t ∈ V, IsIntegral F t := fun t ht => by
    obtain ⟨p, hp0, -, -, hpz⟩ := coefficients_realizable_as_mvpolynomials t ht
    exact IsAlgebraic.isIntegral ⟨p.map (algebraMap ℤ F),
      (Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 hp0, by rw [aeval_map_algebraMap]; exact hpz⟩
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin fun t ht => hint t ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have h_k_2 : NumberField K := ⟨⟩
  set k := V.card with hk
  let e : Fin k ≃ V := V.equivFin.symm
  choose p hp0 hpd hpc hpz using fun i : Fin k => coefficients_realizable_as_mvpolynomials (e i) (e i).2
  have uniformizer_prop : ∀ i, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval (e i : E) q = 0 := fun i =>
    ⟨(p i).map (algebraMap ℤ F), (Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 (hp0 i),
      natDegree_map_le.trans (hpd i), by rw [aeval_map_algebraMap]; exact hpz i⟩
  obtain ⟨F', hF', h_fprime_property, h_degree_lt⟩ :=
    schur_vanishing_and_height_bounds.number_field_degree_bound_schur_vanishing_and_height_bounds (F := F) (E := E) (fun i => (e i : E)) (fun _ => g) uniformizer_prop
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  have hle : K ≤ F' := IntermediateField.adjoin_le_iff.2 fun t ht => by
    simpa using h_fprime_property (e.symm ⟨t, ht⟩)
  have hm : finrank F K ≤ (g + 1) ^ g := by
    refine (IntermediateField.finrank_le_of_le_right hle).trans (h_degree_lt.trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ g) k).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hV.1)
  refine ⟨h_k_2, hm, ?_⟩
  let gamma_def : Fin k → K := fun i => ⟨e i, IntermediateField.subset_adjoin F _ (Finset.mem_coe.2 (e i).2)⟩
  have aeval_gamma_zero : ∀ i, aeval (gamma_def i) (p i) = 0 := fun i => by
    have h := aeval_algHom_apply (K.val.restrictScalars ℤ) (gamma_def i) (p i)
    rw [AlgHom.coe_restrictScalars', show K.val (gamma_def i) = e i from rfl, hpz i] at h
    simpa using h.symm
  let u : Fin k → K := fun i => ((p i).leadingCoeff : K) * gamma_def i
  have hui : ∀ i, IsIntegral ℤ (u i) := fun i => by
    have h := isIntegral_leadingCoeff_smul (p i) (gamma_def i) (aeval_gamma_zero i)
    rwa [zsmul_eq_mul] at h
  have hu : ∀ (A : Type) [Field A] [Algebra F A] (φ ψ : K →ₐ[F] A),
      (∀ i, φ (u i) = ψ (u i)) → φ = ψ := by
    intro A _ _ φ ψ h
    have : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
    refine IntermediateField.adjoin_algHom_ext F fun t ht => ?_
    set i := e.symm ⟨t, Finset.mem_coe.1 ht⟩
    have hti : gamma_def i = ⟨t, IntermediateField.subset_adjoin F _ ht⟩ := Subtype.ext (by simp [gamma_def, i])
    have h1 := h i
    simp only [u, map_mul, map_intCast] at h1
    have hA : (((p i).leadingCoeff : ℤ) : A) ≠ 0 := Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (hp0 i))
    rw [← hti]
    exact mul_left_cancel₀ hA h1
  obtain ⟨c, hc, hprim⟩ := exists_integral_element_small_house_bounded_height_framework_3 u hu
  refine ⟨c, hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hV.1), ?_⟩
  set x : K := ∑ i : Fin k, (c : K) ^ (i : ℕ) * u i with hx
  have h_nonunit_lt_one : IsIntegral ℤ (c : K) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (c : ℤ))
  have h_is_integral_7 : IsIntegral ℤ x := IsIntegral.sum _ fun i _ => (h_nonunit_lt_one.pow _).mul (hui i)
  set bounded_analytic_matrix_approximation : ℕ := (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) with h_polarization
  have hB1 : (1 : ℝ) ≤ bounded_analytic_matrix_approximation := by
    have : 1 ≤ bounded_analytic_matrix_approximation := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hB : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ bounded_analytic_matrix_approximation := by
    intro σ
    have h_sigma_property_2 : ∀ i, ‖σ (u i)‖ ≤ 2 * 2 ^ g := fun i => by
      have hz : aeval (σ (gamma_def i)) (p i) = 0 := by
        have h := (aeval_algHom_apply (σ.restrictScalars ℤ) (gamma_def i) (p i)).symm
        rw [AlgHom.coe_restrictScalars', aeval_gamma_zero i, map_zero] at h
        exact h.symm
      have h := root_magnitude_bound_primitive_element_discriminant_bounds (hp0 i) (C := 2 ^ g) (fun j => by exact_mod_cast hpc i j) hz
      simpa [u, map_mul, map_intCast] using h
    have log_height_bound : ∀ i : Fin k, ‖(c : ℂ) ^ (i : ℕ) * σ (u i)‖ ≤ (c + 1 : ℝ) ^ g * (2 * 2 ^ g) := by
      intro i
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : (c : ℝ) ^ (i : ℕ) ≤ (c + 1 : ℝ) ^ g :=
        (pow_le_pow_left₀ (Nat.cast_nonneg c) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)])
            (by have := i.2; have := hV.1; omega))
      exact mul_le_mul h1 (h_sigma_property_2 i) (norm_nonneg _) (by positivity)
    calc ‖σ x‖ = ‖∑ i : Fin k, (c : ℂ) ^ (i : ℕ) * σ (u i)‖ := by
          simp [x, map_sum, map_mul, map_pow, map_natCast]
      _ ≤ ∑ i : Fin k, ‖(c : ℂ) ^ (i : ℕ) * σ (u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (c + 1 : ℝ) ^ g * (2 * 2 ^ g) := Finset.sum_le_sum fun i _ => log_height_bound i
      _ = k * ((c + 1 : ℝ) ^ g * (2 * 2 ^ g)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ ≤ (g + 1) * ((c + 1 : ℝ) ^ g * (2 * 2 ^ g)) := by
          gcongr
          have : (k : ℝ) ≤ g := by exact_mod_cast hV.1
          linarith
      _ = bounded_analytic_matrix_approximation := by rw [h_polarization]; push_cast; ring
  have hdisc := discriminant_bound_via_embeddings (F := F) (⟨x, h_is_integral_7⟩ : 𝓞 K) hprim hB1 hB
  set N := finrank ℚ K
  have hDF : (1 : ℝ) ≤ (discr F).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have prod_ne_zero_3 : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero K)
  have h_pos_n : 0 < N := Module.finrank_pos
  have complex_sign_to_zmod2 : ((factorial_power_bound_matrix_quadratic_forms_3 N c g : ℕ) : ℝ) = (N : ℝ) ^ 2 * 2 ^ N * (bounded_analytic_matrix_approximation : ℝ) ^ N := by
    simp only [factorial_power_bound_matrix_quadratic_forms_3, h_polarization]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * 2 ^ N * (bounded_analytic_matrix_approximation : ℝ) ^ N := by
    have : 1 ≤ factorial_power_bound_matrix_quadratic_forms_3 N c g := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_pos_n.ne') (by positivity)) (pow_ne_zero _ (by positivity)))
    rw [← complex_sign_to_zmod2]; exact_mod_cast this
  have h_discr_abs : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have discr_abs_eq_nat_abs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h_log_nonneg_10 : Real.log ((discr K).natAbs : ℝ) ≤
      N * Real.log ((N : ℝ) ^ 2 * 2 ^ N * (bounded_analytic_matrix_approximation : ℝ) ^ N) + finrank F K * Real.log ((discr F).natAbs : ℝ) := by
    calc Real.log ((discr K).natAbs : ℝ)
        ≤ Real.log (((N : ℝ) ^ 2 * 2 ^ N * (bounded_analytic_matrix_approximation : ℝ) ^ N) ^ N * ((discr F).natAbs : ℝ) ^ finrank F K) :=
          Real.log_le_log prod_ne_zero_3 hdisc
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_log_nonneg_4 : Real.log ((N : ℝ) ^ 2 * 2 ^ N * (bounded_analytic_matrix_approximation : ℝ) ^ N) ≤ (N : ℝ) ^ 2 * 2 ^ N * (bounded_analytic_matrix_approximation : ℝ) ^ N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [h_discr_abs, discr_abs_eq_nat_abs]
  push_cast
  rw [complex_sign_to_zmod2]
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end valuation_height_bounds_3.derivation_height_main.primitive_element_discriminant_bounds
