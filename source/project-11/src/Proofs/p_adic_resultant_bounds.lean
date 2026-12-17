import Proofs.matrix_height_bounds
import Proofs.matrix_rank_determinant_bound
import Proofs.sylvester_matrix_construction
import Proofs.stage_threshold_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section

def degree_count_formula (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def composite_degree_bound_root_height_bounds_3 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * degree_count_formula a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * degree_count_formula a N + 3)

end

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

private theorem derivative_house_bound {a N : ℕ} {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : monic_homogeneous_coeff_structure a N index_type_b_index_type_construction) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (power_series_homogenized_eval : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [derivative_coeff_formula_root_height_bound_homogenization, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := log_max_one_house_nat_le (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [log_max_one_house_mul_le_add ((i : F)       + 1) (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F),
      power_series_homogenized_eval (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show index_type_b_index_type_construction.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero_eq_zero_multivariate_polynomial_homogeneous]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem composite_house_bound {a N : ℕ}
    {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_coeff_structure a N index_type_b_index_type_construction) (ha : 1 ≤ a) {α β : 𝓞
                                          F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (is_homogeneous_2 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (power_series_homogenized_eval : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((linear_pde_operator index_type_b_index_type_construction α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have corollary_Q : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (index_type_b_index_type_construction.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (index_type_b_index_type_construction.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_max_one_house_of_zero_is_zero]
      exact corollary_Q
    have total_coeff_degree := support_degree_bound_two_vars hG i (MvPolynomial.mem_support_iff.2 hc)
    have main_conjunction_third_group_holds : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at total_coeff_degree ⊢ <;> omega
    have from_membership := log_max_one_house_nat_le (F := F) (m k + 1)
    push_cast at from_membership ⊢
    linarith [log_max_one_house_mul_le_add (γ : F)
        ((((index_type_b_index_type_construction.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      log_max_one_house_mul_le_add (((index_type_b_index_type_construction.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      power_series_homogenized_eval i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (index_type_b_index_type_construction.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := homogeneous_support_card_bound_multivariate_polynomial_homogeneous (is_homogeneous_2.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := log_max_one_house_finset_sum_le lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (index_type_b_index_type_construction.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with boolean_component_weight
    · rw [mul_comm (index_type_b_index_type_construction.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := log_max_one_house_nat_le (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [log_max_one_house_mul_le_add ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          log_max_one_house_mul_le_add ((i : F) + 1) (((index_type_b_index_type_construction.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, power_series_homogenized_eval (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show index_type_b_index_type_construction.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero_eq_zero_multivariate_polynomial_homogeneous]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [log_max_one_house_of_zero_is_zero]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [linear_pde_operator_coeff]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := log_max_one_house_add_le (by positivity) (log_max_one_house_add_le corollary_Q h0 h1) hL
  linarith

end approximation_condition_weighted_triple_approximation

private theorem resultant_map_commutes_root_height_bound_homogenization {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (bivariate_norm G H) =
      project_x (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  norm_commutes_with_ring_map _ _ f G H hG

theorem main_p_adic_result :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_2 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      monic_homogeneous_coeff_structure a N index_type_b_index_type_construction → matrix_step_function_data_structure a N (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_2.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((h_aux_2.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ bounded_height_framework.negation_vector E ≤ (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E →
            total_degree_bound_root_height_bound_homogenization a N d < p →
          ∀ h : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), h ∣ project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (derivative (map_poly_via_witt_vectors σ index_type_b_index_type_construction)) →
            h ∣ project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (linear_combination_derivatives_root_height_bounds_3 (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (witt_constant_coeff_ring_hom (σ α₁)) (witt_constant_coeff_ring_hom (σ
                β₁)) (h_aux_2.map
              (witt_constant_coeff_ring_hom.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd index_type_b_index_type_construction α₁ β₁ h_aux_2 Λ hΛ h_ring_2 h_nonvanishing height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  classical
  set cr := degree_bound_formula_root_height_bound_homogenization_3 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := bivariate_norm index_type_b_index_type_construction (derivative index_type_b_index_type_construction)
  set Φ := bivariate_norm index_type_b_index_type_construction (linear_pde_operator index_type_b_index_type_construction α₁ β₁ h_aux_2)
  have h_resultant_map : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      project_x (index_type_b_index_type_construction.map (MvPolynomial.map f)) (derivative (index_type_b_index_type_construction.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [resultant_map_commutes_root_height_bound_homogenization f h_ring_2.monic, Polynomial.derivative_map]
  have h_map_resultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      project_x (index_type_b_index_type_construction.map (MvPolynomial.map f))
        (linear_combination_derivatives_root_height_bounds_3 (index_type_b_index_type_construction.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_aux_2)) := by
    intro K _ f
    rw [resultant_map_commutes_root_height_bound_homogenization f h_ring_2.monic, linear_pde_operator_map_compat]
    rfl
  have h_alg_map_apply := h_resultant_map F (algebraMap (𝓞 F) F)
  have h_indep_pair_7 := h_map_resultant F (algebraMap (𝓞 F) F)
  have h_derivative_hom := hD ▸ resultant_is_homogeneous_root_height_bound_homogenization h_nonvanishing.form
  have h_derivative_homogeneous := he ▸ resultant_with_twist_is_homogeneous h_nonvanishing.form h_nonvanishing.a1 h_nonvanishing.is_homogeneous_2 (α₁ : F) (β₁ : F)
  have h_is_homogeneous : Δ.IsHomogeneous D := homogeneous_reflects_injective_map hinj (h_alg_map_apply ▸ h_derivative_hom)
  have h_subalgebra : Φ.IsHomogeneous e := homogeneous_reflects_injective_map hinj (h_indep_pair_7 ▸ h_derivative_homogeneous)
  have is_homogeneous_2 : h_aux_2.IsHomogeneous (a - 1) := homogeneous_reflects_injective_map hinj h_nonvanishing.is_homogeneous_2
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have l_pos : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_house_log_bound : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [power_series_homogenized_eval i m]
  have log_height_upper_bound := house_bound_product_polys a N d F hd index_type_b_index_type_construction (derivative index_type_b_index_type_construction) L l_pos h_ring_2
    ((Polynomial.natDegree_derivative_le index_type_b_index_type_construction).trans (by rw [h_ring_2.natDegree_eq]; omega))
    (fun i => (derivative_coeff_is_homogeneous_root_height_bound_homogenization h_ring_2 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_house_log_bound (fun i m => by linarith [derivative_house_bound h_ring_2 hΛ power_series_homogenized_eval i m])
  have h_log_height_bound_4 := house_bound_product_polys a N d F hd index_type_b_index_type_construction (linear_pde_operator index_type_b_index_type_construction α₁ β₁ h_aux_2) L
    l_pos h_ring_2
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      pde_operator_coeff_vanishes h_ring_2 hi.le)
    (fun i => (pde_operator_coeff_homogeneous h_ring_2 h_nonvanishing.a1 is_homogeneous_2 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_house_log_bound (fun i m => composite_house_bound h_ring_2 h_nonvanishing.a1 is_homogeneous_2 hΛ power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have h_last_bound : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((multivariate_polynomial_homogeneous.alg_hom_option_elim P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := univariate_coeff_exists_monomial hP k
    exact hm ▸ hb m
  set A := sylvester_matrix_root_height_bounds_3 e D (multivariate_polynomial_homogeneous.alg_hom_option_elim Δ) (multivariate_polynomial_homogeneous.alg_hom_option_elim Φ)
  have prod_in_weight_submodule : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_is_homogeneous log_height_upper_bound _
      · rw [log_max_one_house_of_zero_is_zero]
        exact h_last_bound
    | right j =>
      simp only [A, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_subalgebra h_log_height_bound_4 _
      · rw [log_max_one_house_of_zero_is_zero]
        exact h_last_bound
  obtain ⟨E₁, h_approx_condition, extension_membership, h_e_witness⟩ := nonzero_integer_rank_preservation d F hd (e + D) (e + D) A l h_last_bound prod_in_weight_submodule
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (multivariate_polynomial_homogeneous.alg_hom_option_elim Δ).coeff D
  obtain ⟨E₂, h_prob_indep_bound, h_embed_cond, w_eisenstein_result⟩ :=
    nonzero_integer_rank_preservation d F hd 1 1 A₀ l h_last_bound (fun _ _ => hentry _ _ h_is_homogeneous log_height_upper_bound D)
  refine ⟨E₁ * E₂, mul_ne_zero h_approx_condition h_prob_indep_bound, ?_, ?_⟩
  ·
    have hS : degree_count_formula a N = e + D := by rw [degree_count_formula, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have h_kernel_2 : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have omega1_relation : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_log_nonneg_7 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_log_two_nonneg : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : bounded_height_framework.negation_vector E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      extension_membership.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : bounded_height_framework.negation_vector E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_embed_cond.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [composite_degree_bound_root_height_bounds_3, hS, C, cr]
      push_cast
      ring
    calc bounded_height_framework.negation_vector (E₁ * E₂) ≤ bounded_height_framework.negation_vector E₁ + bounded_height_framework.negation_vector E₂ := abs_val_submultiplicative _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ h_mul_ne_zero _ h norm_le_one_2 h_infimum
    set φp : 𝓞 F →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := witt_constant_coeff_ring_hom.comp σ
    have h_trunc_error_bound : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun E hE h0 =>
      h_mul_ne_zero (((CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p E).1 h0).trans hE)
    have h_aeval_eq_eval : MvPolynomial.map φp Δ = project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (derivative (map_poly_via_witt_vectors σ index_type_b_index_type_construction)) := by
      rw [witt_vector_map_composition_root_height_bound_homogenization]
      exact h_resultant_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp
    have h_extra_17 : MvPolynomial.map φp Φ = project_x (map_poly_via_witt_vectors σ index_type_b_index_type_construction)
        (linear_combination_derivatives_root_height_bounds_3 (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (witt_constant_coeff_ring_hom (σ α₁)) (witt_constant_coeff_ring_hom (σ β₁)) (h_aux_2.map
                                                             (witt_constant_coeff_ring_hom.comp σ))) := by
      rw [witt_vector_map_composition_root_height_bound_homogenization]
      exact h_map_resultant (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp
    rw [← h_aeval_eq_eval] at norm_le_one_2
    rw [← h_extra_17] at h_infimum
    have map_phi_p := h_is_homogeneous.map φp
    have h_mapped := h_subalgebra.map φp
    have hcF : (multivariate_polynomial_homogeneous.alg_hom_option_elim (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction)))).coeff D ≠
        0 := by
      rwa [← eval_at_zero_one_equals_leading_coeff h_derivative_hom]
    have h_eval_ne_zero_5 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [eval_at_zero_one_equals_leading_coeff map_phi_p, ← univariate_commutes_with_map, Polynomial.coeff_map]
      intro h0
      have hr := w_eisenstein_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp (h_trunc_error_bound E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, univariate_commutes_with_map, h_alg_map_apply] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have mapped_resultant_ne_zero : multivariate_polynomial_homogeneous.alg_hom_option_elim (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply h_eval_ne_zero_5
      rw [eval_at_zero_one_equals_leading_coeff map_phi_p, h0, Polynomial.coeff_zero]
    have from_membership := divisor_degree_bound_via_univariate map_phi_p h_eval_ne_zero_5 norm_le_one_2
    have hD1 := rank_bound_with_common_divisor (e := e)
      ((univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous _).trans map_phi_p.totalDegree_le) mapped_resultant_ne_zero
      ((univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous _).trans h_mapped.totalDegree_le) (map_dvd multivariate_polynomial_homogeneous.alg_hom_option_elim norm_le_one_2)
      (map_dvd multivariate_polynomial_homogeneous.alg_hom_option_elim h_infimum)
    have lt_max_right : A.map φp = sylvester_matrix_root_height_bounds_3 e D (multivariate_polynomial_homogeneous.alg_hom_option_elim (MvPolynomial.map φp Δ))
        (multivariate_polynomial_homogeneous.alg_hom_option_elim (MvPolynomial.map φp Φ)) := by
      rw [sylvester_matrix_construction_commutes_with_ring_map, univariate_commutes_with_map, univariate_commutes_with_map]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvester_matrix_root_height_bounds_3 e D
        (multivariate_polynomial_homogeneous.alg_hom_option_elim (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))))
        (multivariate_polynomial_homogeneous.alg_hom_option_elim (project_x (map_poly_to_base_field index_type_b_index_type_construction) (linear_combination_derivatives_root_height_bounds_3 (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F)
          (h_aux_2.map (algebraMap (𝓞 F) F))))) := by
      rw [sylvester_matrix_construction_commutes_with_ring_map, univariate_commutes_with_map, univariate_commutes_with_map, h_alg_map_apply, h_indep_pair_7]
    have h_hom_nonzero : multivariate_polynomial_homogeneous.alg_hom_option_elim (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have local_cont_diff_congruence_2 := rank_lower_bound_with_gcd (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous _).trans h_derivative_hom.totalDegree_le) hcF) h_hom_nonzero
      ((univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous _).trans h_derivative_homogeneous.totalDegree_le)
    have hC := gcd_univariate_degree_bound h_derivative_hom h_derivative_homogeneous h_nonvanishing.R h_hom_nonzero
    have hrank := h_e_witness (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp (h_trunc_error_bound E₁ (dvd_mul_right _ _))
    rw [lt_max_right, hAF] at hrank
    omega

end multivariate_polynomial_homogeneous.heights_valuations_kahler
