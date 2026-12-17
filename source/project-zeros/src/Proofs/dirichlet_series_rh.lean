module

public import Proofs.galois_conjugate_involution
public import Proofs.artin_l_function_extension
public import Proofs.gamma_factor_decomposition
public import Proofs.xi_nonvanishing_l_function
public import Proofs.finite_group_characters
public import Proofs.l_function_analytic_order
public import Proofs.dedekind_zeta_riemann
public import Proofs.gamma_inverse_analytic
public import Proofs.positive_definite_indicators
public import Proofs.product_diff_nonvanishing
public import Proofs.prod_pow_identities
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem nonneg_real_from_complex_eq (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem character_sum_average_formula (hMI : induced_character_orthogonality) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (character_triviality_indicator (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold character_triviality_indicator
  split_ifs <;> simp

theorem character_symmetrization_identity {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (induced_character (H i) (ψ i) 1 + ε * induced_character (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem dirichlet_series_nonvanishing {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (factorization_eq_2 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [factorization_eq_2 s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem product_dirichlet_series_factorization {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (character_triviality_indicator (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (factorization_eq_2 : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ character_triviality_indicator (ψ i) * Complex.exp (L_function_series (induced_character (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (L_function_series χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [factorization_eq_2 i s hs],
    prod_pow_exp_eq_pow_sum (s - 1) hs1 (fun i => character_triviality_indicator (ψ i)) (fun i => L_function_series (induced_character (H i) (ψ i)) s) n]
  have h_linear_map_2 : L_function_series χ s = ∑ i, (n i : ℂ) * L_function_series (induced_character (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * induced_character (H i) (ψ i) g from funext hχ]
    exact galois_l_function.full_series_linear_in_coefficients Finset.univ (fun i => (n i : ℂ)) (fun i => induced_character (H i) (ψ i)) hs
  have hm' : ∑ i, (character_triviality_indicator (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h_linear_map_2, hm', zpow_natCast]

theorem scaled_gamma_minus_mu (hH : Hecke_functional_equation_and_growth) (hR : Artin_from_Hecke) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (h_weighted_homog_sum : induced_character_power_sum) (h_param_scheme : column_orthogonality) (hMI : induced_character_orthogonality)
    (hE : ∀ D : analytic_input_data (additive_combinatorics_sieve.arith_frob_density M), ∑ σ, D.average_gap 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.average_gap γ σ).re) → ∀ γ : ℝ, positive_definite (D.average_gap γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g)
    (hpos : positive_type_character χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (L_function_series χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, tau_in_coset⟩ := ring_hom_to_complex_is_galois_conj (M := M)
  choose F hF factorization_eq_2 _ using fun i => arthin_l_function_entire_extension hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_stabilizer_36 h_xi_product_formula using fun i =>
    gamma_factor_decomposition hH hR (H i) (ψ i) (F i) (hF i) (factorization_eq_2 i) φ τ hτ
  have h_last_hyp_3 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    xi_nonvanishing_l_function_analytic hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum (H i) (ψ i) (F i) (hF i) (factorization_eq_2 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_stabilizer_36 i) (h_xi_product_formula i)
  obtain ⟨D⟩ := existence_of_structured_object_under_hecke_hypotheses (M := M) hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum h_param_scheme hMI
  obtain ⟨product_term_definition, spectrum_map_composition_2, h_constants_coords, -⟩ := arthin_l_function_entire_extension hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.average_gap γ σ = (analyticOrderNatAt product_term_definition (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [l_function_analytic_order_formula hR hMI D ⊤ 1 product_term_definition spectrum_map_composition_2 h_constants_coords γ]
    simp [top_trivial_one]
  have h0 : ∑ σ, D.average_gap 0 σ = 0 := by
    rw [hθ 0]
    have kernel_nonzero_2 : product_term_definition (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using differentiable_function_nonvanishing_at_half product_term_definition spectrum_map_composition_2 h_constants_coords
    have h_val_bound_8 : analyticOrderNatAt product_term_definition (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact kernel_nonzero_2 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [h_val_bound_8]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.average_gap γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have h_product_bound_6 := hE D h0 hnn
  have h_main_result_3 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => dirichlet_series_nonvanishing (factorization_eq_2 i)
  have h_sieve_weight_2 := character_sum_average_formula hMI H ψ n χ hχ
  rw [hm] at h_sieve_weight_2
  have witt_map_eq : ∑ i, n i * (character_triviality_indicator (ψ i) : ℤ) = m := by exact_mod_cast h_sieve_weight_2.symm
  have hA := character_symmetrization_identity H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := character_symmetrization_identity H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := character_involution_real_part_nonneg χ hpos τ tau_in_coset
  have h_polarization : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    nonneg_real_from_complex_eq _ _ (by rw [hB]; ring) hg1
  have h_key_result_3 : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    nonneg_real_from_complex_eq _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have add_order_eq_n : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.average_gap γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [l_function_analytic_order_formula hR hMI D (H i) (ψ i) (F i) (hF i) (factorization_eq_2 i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact nonneg_real_from_complex_eq _ _ hsum (hpos _ (h_product_bound_6 γ))
    · have key := fun i => analytic_order_of_Xi_decomposition (F i) (Ξ i) (character_triviality_indicator (ψ i)) (a i) (b i) (hF i) (h_stabilizer_36 i)
        (h_main_result_3 i) (h_xi_product_formula i) z (h_last_hyp_3 i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (character_triviality_indicator (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ conditional_weight_function box_theta_transform nat_matrix_to_real : ℤ, ∑ i, n i * (conditional_weight_function * (a i : ℤ) + box_theta_transform * (b i : ℤ) - nat_matrix_to_real * (character_triviality_indicator (ψ i) : ℤ)) =
          conditional_weight_function * ∑ i, n i * (a i : ℤ) + box_theta_transform * ∑ i, n i * (b i : ℤ) -
            nat_matrix_to_real * ∑ i, n i * (character_triviality_indicator (ψ i) : ℤ) := by
        intro conditional_weight_function box_theta_transform nat_matrix_to_real
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, witt_map_eq]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have h_map_ne_zero : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_theta_nonzero : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_indicator_le : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases norm_nonneg_z : z = 0
        · rw [if_pos norm_nonneg_z, if_pos (hCA norm_nonneg_z)]
        · rw [if_neg norm_nonneg_z]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg h_map_ne_zero h_key_result_3, mul_nonneg h_theta_nonzero h_polarization, mul_nonneg (sub_nonneg.mpr h_indicator_le) hm0]
  obtain ⟨f, hf, hfe⟩ := product_of_differentiable_functions_nonvanishing F n hF h_main_result_3 add_order_eq_n
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs bilinear_form_sub_left
    by_contra has_deriv_at_smul_single
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i k_nonneg
      apply h_last_hyp_3 i s has_deriv_at_smul_single
      rw [h_xi_product_formula i s hs, k_nonneg, mul_zero]
    rw [hfe s hFs] at bilinear_form_sub_left
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) bilinear_form_sub_left
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => h_main_result_3 i s hs, product_dirichlet_series_factorization H ψ n χ hχ m witt_map_eq F factorization_eq_2 s hs]
    field_simp

theorem gamma_support_indicator (hH : Hecke_functional_equation_and_growth) (hR : Artin_from_Hecke) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (h_weighted_homog_sum : induced_character_power_sum) (hMI : induced_character_orthogonality) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ satisfies_system is_norm_on_R2 : ℕ, (χ 1 + χ τ) / 2 = satisfies_system ∧
      (χ 1 - χ τ) / 2 = is_norm_on_R2 ∧ m ≤ satisfies_system) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (L_function_series χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, tau_in_coset⟩ := ring_hom_to_complex_is_galois_conj (M := M)
  obtain ⟨satisfies_system, is_norm_on_R2, h_intro_20, mem_adjoin_inverse_eval, hmN⟩ := hN τ tau_in_coset
  choose F hF factorization_eq_2 _ using fun i => arthin_l_function_entire_extension hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_stabilizer_36 h_xi_product_formula using fun i =>
    gamma_factor_decomposition hH hR (H i) (ψ i) (F i) (hF i) (factorization_eq_2 i) φ τ hτ
  have h_last_hyp_3 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    xi_nonvanishing_l_function_analytic hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum (H i) (ψ i) (F i) (hF i) (factorization_eq_2 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_stabilizer_36 i) (h_xi_product_formula i)
  have h_sieve_weight_2 := character_sum_average_formula hMI H ψ n χ hχ
  rw [hm] at h_sieve_weight_2
  have witt_map_eq : ∑ i, n i * (character_triviality_indicator (ψ i) : ℤ) = m := by exact_mod_cast h_sieve_weight_2.symm
  have hA := character_symmetrization_identity H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := character_symmetrization_identity H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have h_free_eval : ∑ i, n i * (a i : ℤ) = satisfies_system := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((satisfies_system : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← h_intro_20]
      ring
    exact_mod_cast h1
  have h_omega_bound_2 : ∑ i, n i * (b i : ℤ) = is_norm_on_R2 := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((is_norm_on_R2 : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← mem_adjoin_inverse_eval]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, term_evmpeq⟩ := exists_nonvanishing_gamma_product m satisfies_system is_norm_on_R2 hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (h_stabilizer_36 i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (h_last_hyp_3 i 2 (by norm_num))
  · intro s hs
    by_contra has_deriv_at_smul_single
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_last_hyp_3 i s has_deriv_at_smul_single)) hs
  · intro s hs bilinear_form_sub_left
    by_contra has_deriv_at_smul_single
    rcases mul_eq_zero.mp bilinear_form_sub_left with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_last_hyp_3 i s has_deriv_at_smul_single)) h
    · exact (term_evmpeq s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have has_deriv_at_smul_single : s.re ≠ 1 / 2 := by intro h; linarith
    have h_m_eq_scaled : ∀ i, Ξ i s ≠ 0 := fun i => h_last_hyp_3 i s has_deriv_at_smul_single
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have log_height_upper_bound_height_bounds_and_monotonicity : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have wronskian_valuation_bounds_2 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have term_pfijol : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := div_prod_nat_pow_eq_int_pow (fun i => Ξ i s) h_m_eq_scaled n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (satisfies_system : ℤ) * Complex.Gammaℝ (s + 1) ^ (is_norm_on_R2 : ℤ) *
        ((s - 1) ^ m * Complex.exp (L_function_series χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [h_xi_product_formula i s hs0],
        prod_three_bases_pow_eq s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) log_height_upper_bound_height_bounds_and_monotonicity wronskian_valuation_bounds_2 term_pfijol (fun i => character_triviality_indicator (ψ i)) a b
          (fun i => F i s) n, product_dirichlet_series_factorization H ψ n χ hχ m witt_map_eq F factorization_eq_2 s hs]
      have e1 : ∑ i, (character_triviality_indicator (ψ i) : ℤ) * n i = m := by
        rw [← witt_map_eq]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = satisfies_system := by
        rw [← h_free_eval]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have eval_rename_sum_inr_eq_aeval_map : ∑ i, (b i : ℤ) * n i = is_norm_on_R2 := by
        rw [← h_omega_bound_2]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    have hWs := (term_evmpeq s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_m_eq_scaled i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ satisfies_system * Complex.Gammaℝ (s + 1) ^ is_norm_on_R2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ log_height_upper_bound_height_bounds_and_monotonicity) (pow_ne_zero _ wronskian_valuation_bounds_2)) (pow_ne_zero _ term_pfijol)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end spectral_character_approximation.l_function_analytic
