import Proofs.degree_bound_computation
import Proofs.minkowski_rank_instance
import Proofs.resultant_house_bounds
import Proofs.linear_diff_operator
import Proofs.resultant_norm_ring_hom

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem homogeneous_preserved_under_injective_map_algebraic_number_theory_minkowski {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem witt_vector_map_composition_algebraic_number_theory_minkowski {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduce_mod_p_witt σ G = G.map (MvPolynomial.map (witt_vector_constant_coeff.comp σ)) := by
  rw [reduce_mod_p_witt, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem derivative_coeff_total_degree_bound_algebraic_number_theory_minkowski {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_degree_structure a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.coeff_total_degree_bound_root_height_bounds_3 (i + 1)

private theorem sum_upper_bound_inequality {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (extension_membership : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (h_embed_cond : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (poly_bound_pow24_b a N : ℝ) * (1 + Λ) := by
  have l_pos : 0 ≤ L := by rw [hL]; positivity
  have h_last_bound : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have implies_sum_bounds : 1 ≤ W := by linarith
  have h_bound_plus_kappa : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have image_bound : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have c_le_x : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have h_le_degree : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have h_commute_3 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast image_bound
  have h_card_bijection : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have linear_bound_3 : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast c_le_x
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast h_le_degree
    linarith
  have h_pow_le_pow_three : 1 ≤ Y ^ 3 := one_le_pow₀ h_r_bound_le_qy
  have one_le_pow_six : 1 ≤ Y ^ 6 := one_le_pow₀ h_r_bound_le_qy
  have sq_le_pow_six : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ h_r_bound_le_qy (by norm_num)
  have h_pow_lower_bound : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_bound_plus_kappa 5)
  have term_jljfke : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right h_pow_lower_bound (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have h_y8_le_u : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) implies_sum_bounds
  have h_log_height_nonneg_2 : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have h_mul_le_mul_18 := mul_le_mul_of_nonneg_right one_le_pow_six hΛ
    have lattice_eq_2 : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul h_card_bijection lattice_eq_2 (add_nonneg h_log_height_nonneg_2 l_pos) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_log_nonneg_9 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_log_nonneg_15 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_log_two_nonneg : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have h_log_two_gt : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    extension_membership.trans (mul_le_mul hsY (by linarith) (add_nonneg h_last_bound h_log_nonneg_15) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    h_embed_cond.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg h_last_bound h_log_two_gt) (by norm_num))
  have y_pow_bound : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_bound_plus_kappa 13)
  have h_mul_bound : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right y_pow_bound (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (poly_bound_pow24_b a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold poly_bound_pow24_b
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right h_mul_bound hu0
    _ = (poly_bound_pow24_b a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem gcd_degree_bound_condition_lemma : gcd_degree_bound_condition poly_bound_pow24_b := by
  intro a N F _ _ index_type_b_index_type_construction α₁ β₁ h_aux_3 Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have h_ring : monic_homogeneous_degree_structure a N index_type_b_index_type_construction := hI.form
  have power_series_homogenized_eval : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have height_zero_one_bound := hI.lead
  have h_nonvanishing := hI.data
  have nonvanishing_persists : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have h_conjugation_transfer : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ m, Real.log (max 1 (house ((h_aux_3.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have h_injective_4 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have h_resultant_map : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) =
      project_x (index_type_b_index_type_construction.map (MvPolynomial.map f)) (derivative (index_type_b_index_type_construction.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [resultant_map_commutes_root_height_bounds_3 (𝓞 F) K f index_type_b_index_type_construction (derivative index_type_b_index_type_construction) h_ring.monic, Polynomial.derivative_map]
    rfl
  have h_map_resultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_3)) =
      project_x (index_type_b_index_type_construction.map (MvPolynomial.map f)) (weighted_derivative_combination (index_type_b_index_type_construction.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_aux_3)) := by
    intro K _ f
    rw [resultant_map_commutes_root_height_bounds_3 (𝓞 F) K f index_type_b_index_type_construction _ h_ring.monic, linear_diff_op_commutes_with_map]
    rfl
  have h_alg_map_apply := h_resultant_map F (algebraMap (𝓞 F) F)
  have h_indep_pair_8 := h_map_resultant F (algebraMap (𝓞 F) F)
  have h_derivative_hom := derivative_is_homogeneous h_nonvanishing.form
  have h_derivative_homogeneous := derivative_of_transformed_is_homogeneous h_nonvanishing.form h_nonvanishing.a1 h_nonvanishing.is_homogeneous_2 (α₁ : F) (β₁ : F)
  rw [hD] at h_derivative_hom
  rw [he] at h_derivative_homogeneous
  have h_homogeneous_2 : (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)).IsHomogeneous D :=
    homogeneous_preserved_under_injective_map_algebraic_number_theory_minkowski h_injective_4 (by rw [h_alg_map_apply]; exact h_derivative_hom)
  have h_homogeneous_3 : (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_3)).IsHomogeneous e :=
    homogeneous_preserved_under_injective_map_algebraic_number_theory_minkowski h_injective_4 (by rw [h_indep_pair_8]; exact h_derivative_homogeneous)
  have h_is_homogeneous : h_aux_3.IsHomogeneous (a - 1) := homogeneous_preserved_under_injective_map_algebraic_number_theory_minkowski h_injective_4 h_nonvanishing.is_homogeneous_2
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have l_pos : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_house_log_bound : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := power_series_homogenized_eval i m
    linarith
  have log_height_upper_bound := resultant_coefficient_log_house_bound (H := derivative index_type_b_index_type_construction) l_pos h_ring
    ((Polynomial.natDegree_derivative_le index_type_b_index_type_construction).trans (by rw [h_ring.deg]; omega))
    (derivative_coeff_total_degree_bound_algebraic_number_theory_minkowski h_ring) h_house_log_bound
    (fun i m => by have := derivative_coeff_house_log_bound h_ring hΛ power_series_homogenized_eval i m; linarith)
  have h_log_height_bound_7 := resultant_coefficient_log_house_bound (H := linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_3) l_pos h_ring
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => linear_diff_op_coeff_vanishes_above_degree h_ring hi.le)
    (fun i => (linear_diff_op_coeff_homogeneous h_ring h_nonvanishing.a1 h_is_homogeneous α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_house_log_bound (fun i m => by have := log_house_coefficient_bound h_ring h_nonvanishing.a1 h_is_homogeneous hΛ power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have h_last_bound : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((section_variable_assignment P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_exists_monomial_homogeneous hP k
    rw [hm]
    exact hb m
  set A := sylvester_matrix_root_height_bounds_3 e D (section_variable_assignment (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))) (section_variable_assignment (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_3)))
    with hA
  have prod_in_weight_submodule : ∀ i j, log_house (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_homogeneous_2 log_height_upper_bound _
      · exact (house_integral_zero_log (F := F)).trans_le h_last_bound
    | right j =>
      simp only [hA, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_homogeneous_3 h_log_height_bound_7 _
      · exact (house_integral_zero_log (F := F)).trans_le h_last_bound
  obtain ⟨E₁, h_approx_condition, extension_membership, h_e_witness⟩ := instance_algebraic_number_theory_minkowski_2 F (e + D) (e + D) A l h_last_bound prod_in_weight_submodule
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (section_variable_assignment (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))).coeff D
    with hA₀
  obtain ⟨E₂, h_prob_indep_bound, h_embed_cond, w_eisenstein_result⟩ := instance_algebraic_number_theory_minkowski_2 F 1 1 A₀ l h_last_bound (fun _ _ => hentry _ _ h_homogeneous_2 log_height_upper_bound D)
  refine ⟨E₁ * E₂, mul_ne_zero h_approx_condition h_prob_indep_bound, ?_, ?_⟩
  · exact (house_integral_mul_log E₁ E₂).trans (sum_upper_bound_inequality he hD hΛ rfl rfl rfl extension_membership h_embed_cond)
  ·
    intro p _ σ h_mul_ne_zero _ h norm_le_one_2 h_infimum
    set φp : 𝓞 F →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := witt_vector_constant_coeff.comp σ with h_phi_p
    have hu : IsUnit (φp (E₁ * E₂)) := h_mul_ne_zero.map witt_vector_constant_coeff
    rw [map_mul, IsUnit.mul_iff] at hu
    have h_e1_ne_zero : φp E₁ ≠ 0 := hu.1.ne_zero
    have h_e2_ne_zero : φp E₂ ≠ 0 := hu.2.ne_zero
    have h_main_bound_3 := witt_vector_map_composition_algebraic_number_theory_minkowski σ index_type_b_index_type_construction
    have h_aeval_eq_eval : MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) =
        project_x (reduce_mod_p_witt σ index_type_b_index_type_construction) (derivative (reduce_mod_p_witt σ index_type_b_index_type_construction)) := by
      rw [h_main_bound_3]
      exact h_resultant_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp
    have h_extra_44 : MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_3)) = project_x (reduce_mod_p_witt σ index_type_b_index_type_construction)
        (weighted_derivative_combination (reduce_mod_p_witt σ index_type_b_index_type_construction) (witt_vector_constant_coeff (σ α₁)) (witt_vector_constant_coeff (σ β₁)) (h_aux_3.map (witt_vector_constant_coeff.comp σ))) := by
      rw [h_main_bound_3]
      exact h_map_resultant (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp
    rw [← h_aeval_eq_eval] at norm_le_one_2
    rw [← h_extra_44] at h_infimum
    have map_phi_p := h_homogeneous_2.map φp
    have h_mapped := h_homogeneous_3.map φp
    have coeff_nonzero : algebraMap (𝓞 F) F ((section_variable_assignment (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_commutes_with_univariate_hom, h_alg_map_apply, ← eval_at_zero_one_gives_top_coeff h_derivative_hom]
      exact height_zero_one_bound
    have h_eval_ne_zero_6 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))) ≠ 0 := by
      rw [eval_at_zero_one_gives_top_coeff map_phi_p, ← map_commutes_with_univariate_hom, Polynomial.coeff_map]
      intro h0
      have hr := w_eisenstein_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp h_e2_ne_zero
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using coeff_nonzero)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have from_membership := factor_degree_bound_homogeneous map_phi_p h_eval_ne_zero_6 norm_le_one_2
    have mapped_resultant_ne_zero : section_variable_assignment (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))) ≠ 0 := by
      intro h0
      apply h_eval_ne_zero_6
      rw [eval_at_zero_one_gives_top_coeff map_phi_p, h0, Polynomial.coeff_zero]
    have hD1 := common_divisor_degree_rank_bound (e := e) ((nat_degree_of_dehomogenization_bounded _).trans map_phi_p.totalDegree_le) mapped_resultant_ne_zero
      ((nat_degree_of_dehomogenization_bounded _).trans h_mapped.totalDegree_le) (map_dvd section_variable_assignment norm_le_one_2) (map_dvd section_variable_assignment h_infimum)
    have lt_max_right : A.map φp = sylvester_matrix_root_height_bounds_3 e D (section_variable_assignment (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))))
        (section_variable_assignment (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_3)))) := by
      rw [hA, sylvester_matrix_map, map_commutes_with_univariate_hom, map_commutes_with_univariate_hom]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvester_matrix_root_height_bounds_3 e D
        (section_variable_assignment (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))))
        (section_variable_assignment (project_x (lift_to_field index_type_b_index_type_construction) (weighted_derivative_combination (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_3.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, sylvester_matrix_map, map_commutes_with_univariate_hom, map_commutes_with_univariate_hom, h_alg_map_apply, h_indep_pair_8]
    have hcF : (section_variable_assignment (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)))).coeff D ≠ 0 := by
      rw [← eval_at_zero_one_gives_top_coeff h_derivative_hom]
      exact height_zero_one_bound
    have h_det_eq_7 : (section_variable_assignment (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_of_dehomogenization_bounded _).trans h_derivative_hom.totalDegree_le) hcF
    have h_hom_nonzero : section_variable_assignment (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have local_cont_diff_congruence_2 := gcd_degree_rank_lower_bound (e := e) h_det_eq_7 h_hom_nonzero ((nat_degree_of_dehomogenization_bounded _).trans h_derivative_homogeneous.totalDegree_le)
    have hC := gcd_degree_bound h_derivative_hom h_derivative_homogeneous h_nonvanishing.R h_hom_nonzero
    have hrank := h_e_witness (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp h_e1_ne_zero
    rw [lt_max_right, hAF] at hrank
    omega

end bounded_height_framework.algebraic_number_theory_minkowski
