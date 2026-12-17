import Mathlib
import Proofs.complex_strip_compactness
import Proofs.weighted_poly_approximation
import Proofs.pigeonhole_log_shift
import Proofs.complex_norm_approximation_bounds
import Proofs.analytic_approximation_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_polynomial_construction

open Metric abc_analytic_foundation.A.abc_counting_estimates

theorem log_inequalities_for_bound (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (h_cc_nonzero : 0 < η) (eta_le_one_2 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ h_cc_nonzero]; linarith
  have div_as_mul : Y / η = Y * (1 / η) := by ring
  have z_sub_x_ne_zero : 4 * Y ≤ Y / η := by rw [div_as_mul]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [div_as_mul]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have complexification_tensor_lift_2 : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ h_cc_nonzero]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg complexification_tensor_lift_2, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [div_as_mul]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem product_divisor_pairs_bound {D C1 is_integer_matrix_shimura_heights_and_zariski_topology E ℓ galois_root_adjoin Λ lL box_nat limit_commutator_implies_centralization zero_locus_homogeneous_zero_locus mv_poly_zero_coeff c2 lie_adjoint_and_bilinear_forms power_bound_property peirce_condition G : ℝ} (hD : 0 ≤ D) (valuation_compat : 0 ≤ galois_root_adjoin)
    (h_norm_nonzero : 0 ≤ Λ) (h_lambda_le_d : Λ ≤ D * galois_root_adjoin * ℓ) (height_bound_12 : 2 ≤ ℓ) (h_main_result_5 : 0 ≤ C1 + 1) (h_ll_nonneg : 0 ≤ lL)
    (h_lift_mem_span : lL ≤ C1 * ℓ) (norm_inv_two_complex_le_one : c2 ≤ lie_adjoint_and_bilinear_forms) (h_nu_eval : 0 ≤ c2) (hcz : mv_poly_zero_coeff = zero_locus_homogeneous_zero_locus) (w_closure_le : zero_locus_homogeneous_zero_locus ≤ is_integer_matrix_shimura_heights_and_zariski_topology)
    (h_z_nonneg : 0 ≤ zero_locus_homogeneous_zero_locus) (h_eta_2 : power_bound_property ≤ peirce_condition) (h_power_bound_3 : 0 ≤ power_bound_property) (hG : G ≤ E * galois_root_adjoin) (h_min_spec : 0 ≤ G)
    (h_r_bound_le_qy : box_nat / limit_commutator_implies_centralization + 2 ≤ 3 * ℓ) (log_height_nonneg_5 : 0 ≤ box_nat / limit_commutator_implies_centralization + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + mv_poly_zero_coeff * (4 * Λ) +
      zero_locus_homogeneous_zero_locus * (box_nat / limit_commutator_implies_centralization + 2) * power_bound_property * G ≤
      ((C1 + 1) * D + lie_adjoint_and_bilinear_forms * (C1 + 1) * D + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * D + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * peirce_condition * E) * galois_root_adjoin * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have h_div_le_self_2 : lL / Real.pi ≤ lL := div_le_self h_ll_nonneg (by linarith)
  have div_le_self_2 : lL / (2 * Real.pi) ≤ lL := div_le_self h_ll_nonneg (by linarith)
  have h_height_nonneg_3 : 0 ≤ is_integer_matrix_shimura_heights_and_zariski_topology := h_z_nonneg.trans w_closure_le
  have coproduct_pair_prop : 0 ≤ D * galois_root_adjoin := mul_nonneg hD valuation_compat
  have h_span_ideal : 0 ≤ (C1 + 1) * ℓ := mul_nonneg h_main_result_5 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * galois_root_adjoin * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg h_ll_nonneg (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * galois_root_adjoin * ℓ) := mul_le_mul hm1 h_lambda_le_d h_norm_nonzero h_span_ideal
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ lie_adjoint_and_bilinear_forms * (C1 + 1) * D * galois_root_adjoin * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * galois_root_adjoin * ℓ) := mul_le_mul hm h_lambda_le_d h_norm_nonzero h_span_ideal
    calc _ ≤ lie_adjoint_and_bilinear_forms * (((C1 + 1) * ℓ) * (D * galois_root_adjoin * ℓ)) :=
          mul_le_mul norm_inv_two_complex_le_one this (by positivity) (h_nu_eval.trans norm_inv_two_complex_le_one)
      _ = _ := by ring
  have bound_on_bind_one_pow_height_bound_parameters : mv_poly_zero_coeff * (4 * Λ) ≤ 2 * is_integer_matrix_shimura_heights_and_zariski_topology * D * galois_root_adjoin * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * galois_root_adjoin * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 coproduct_pair_prop
      nlinarith
    calc _ ≤ is_integer_matrix_shimura_heights_and_zariski_topology * (2 * (D * galois_root_adjoin * ℓ ^ 2)) := mul_le_mul w_closure_le this (by positivity) h_height_nonneg_3
      _ = _ := by ring
  have symplectic_action_implies_matrix_en : zero_locus_homogeneous_zero_locus * (box_nat / limit_commutator_implies_centralization + 2) * power_bound_property * G ≤ 2 * is_integer_matrix_shimura_heights_and_zariski_topology * peirce_condition * E * galois_root_adjoin * ℓ ^ 2 := by
    have h_mem_integer_ne : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ is_integer_matrix_shimura_heights_and_zariski_topology * (2 * ℓ ^ 2) * peirce_condition * (E * galois_root_adjoin) := by
          refine mul_le_mul ?_ hG h_min_spec (mul_nonneg (mul_nonneg h_height_nonneg_3 (by positivity)) (h_power_bound_3.trans h_eta_2))
          refine mul_le_mul ?_ h_eta_2 h_power_bound_3 (mul_nonneg h_height_nonneg_3 (by positivity))
          exact mul_le_mul w_closure_le (h_r_bound_le_qy.trans h_mem_integer_ne) log_height_nonneg_5 h_height_nonneg_3
      _ = _ := by ring
  have : ((C1 + 1) * D + lie_adjoint_and_bilinear_forms * (C1 + 1) * D + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * D + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * peirce_condition * E) * galois_root_adjoin * ℓ ^ 2 =
      (C1 + 1) * D * galois_root_adjoin * ℓ ^ 2 + lie_adjoint_and_bilinear_forms * (C1 + 1) * D * galois_root_adjoin * ℓ ^ 2 + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * D * galois_root_adjoin * ℓ ^ 2 +
        2 * is_integer_matrix_shimura_heights_and_zariski_topology * peirce_condition * E * galois_root_adjoin * ℓ ^ 2 := by ring
  linarith

end abc_analytic_foundation.A.abc_polynomial_construction

namespace abc_analytic_foundation.A

open Metric abc_analytic_foundation.A.abc_counting_estimates abc_analytic_foundation.A.abc_polynomial_construction

set_option maxHeartbeats 400000 in
theorem uniform_covering_bound_from_wronskian (reduction_coordinate_height_dichotomy : height_bound_thue_siegel) (h7 : wronskian_nonvanishing_implies_condition) : covering_bound_halfplane_intersection_abc_approximation_bounds_2 := by
  intro N δ g m p hg
  classical
  obtain ⟨K, rank_preserving_extension, twisted_period_cond, hT⟩ := main_approximation_bound_holds N δ g hg
  obtain ⟨D, hD, h_norm_bound_8⟩ := bounded_composition_estimate reduction_coordinate_height_dichotomy h7 N δ g m p hg
  set A : ℝ := max 4 ((rank_preserving_extension + K) * m * (δ + 1) * 2 ^ δ) with ha_def_2
  have homogeneous_ideal_mem : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with spectrum_map_comp_4
  set is_integer_matrix_shimura_heights_and_zariski_topology : ℝ := 1 + p * m * (K + 1) * δ with digit_weighted_surjective
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * D + 2 * is_integer_matrix_shimura_heights_and_zariski_topology * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι left_kernel_of_one_minus_eps hc kernel_nonzero hr0 hr1 h_cc_nonzero eta_le_one_2 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with hessian_def
  obtain ⟨height_bound_12, h_log_q_bound, witt_vector_log_bound, log_q_bound, h_ll_nonneg, h_lift_mem_span⟩ := log_inequalities_for_bound Y η A δ hY h_cc_nonzero eta_le_one_2 homogeneous_ideal_mem
  set ℓ := Real.log (Y / η) with h_lift_sum
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have t_inv_sq_le : η * L = A * (Y + 2) ^ (2 * δ) := by rw [hessian_def]; field_simp
  have analytic_coord_subalg : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [hessian_def, le_div_iff₀ h_cc_nonzero]
    linarith
  have h_product_le_eta_l : (rank_preserving_extension + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [t_inv_sq_le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, iterated_weighted_evaluation K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, kernel_nonzero⟩ := kernel_nonzero a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := schmidt_rank_bound_under_approximation approximation_transfer_to_covering_holds g c w r η L rank_preserving_extension Y m hr0 h_cc_nonzero.le analytic_coord_subalg twisted_period_cond (by linarith) left_kernel_of_one_minus_eps h_product_le_eta_l
    (fun a α => (hT (w a α)).1) hne' hc
  have corollary_Q : ∀ a l, 0 ≤ coefficient_sum_norm K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (degree_embedding K) := fun x y h => Fin.ext (by simpa [degree_embedding] using h)
  have hA2 := fun a => exponential_sum_gap_holds (Fin (K + 1)) (coefficient_sum_norm K g w a) (degree_embedding K) L (corollary_Q a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, auxiliary_structure_for_height_bound c r η (U t) M) →
      auxiliary_structure_for_height_bound c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := coverable_iUnion_abc_approximation_bounds ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine subset_monotone_bound c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have h_kernel_nonzero_7 := h_norm_bound_8 ι J c w r η hι left_kernel_of_one_minus_eps hc kernel_nonzero hr0 hr1 h_cc_nonzero eta_le_one_2
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := h_kernel_nonzero_7 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => subset_monotone_bound c r η (h_kernel_nonzero_7 _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg h_ll_nonneg hπ.le)]))
  have h3 := hfin {z // z ∈ root_finset K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => subset_monotone_bound c r η (h_kernel_nonzero_7 _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have cubic_diophantine_bound_for_helper_fn := union_additive_bound c r η (union_additive_bound c r η (union_additive_bound c r η h1 h2) h3) hH
  refine subset_monotone_bound c r η cubic_diophantine_bound_for_helper_fn ?_ ?_
  ·
    rintro u ⟨hR, h_det_is_unit_2⟩
    have h_im_ge_one : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖e_anticommutation u‖ ≤ 1
    · by_cases hg' : ∀ a, good_basis_data (coefficient_sum_norm K g w a) (degree_embedding K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ root_finset K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, h_det_is_unit_2, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, h_z_eq, coordinate_satisfies_H⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, h_z_eq⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [q_param_norm_formula] at hq
      have nonvanishing_log_representation := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at nonvanishing_log_representation
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have valuation_compat : 0 ≤ r⁻¹ ^ 2 := by positivity
    have h_lambda_le_d : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left witt_vector_log_bound (by positivity)
    have h_norm_nonzero : 0 ≤ Λ := by rw [hΛ]; positivity
    have h_div_le_self_2 : Real.log L / Real.pi ≤ Real.log L := div_le_self h_ll_nonneg (by linarith [Real.pi_gt_three])
    have div_le_self_2 : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self h_ll_nonneg (by linarith [Real.pi_gt_three])
    have w_closure_le : ((root_finset K g w).card : ℝ) ≤ is_integer_matrix_shimura_heights_and_zariski_topology := by
      have hn : (root_finset K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold root_finset
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (bidegree_submodule K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (poly_from_coeffs_nat_degree_le _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (left_kernel_of_one_minus_eps a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [digit_weighted_surjective]
      exact_mod_cast hn
    have h_z_nonneg : (0 : ℝ) ≤ (root_finset K g w).card := by positivity
    have h_height_nonneg_3 : 0 ≤ is_integer_matrix_shimura_heights_and_zariski_topology := h_z_nonneg.trans w_closure_le
    have norm_inv_two_complex_le_one : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have h_eta_2 : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have h_aeval_map_zero : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have h_log_two_nonneg : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_r_bound_le_qy : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have blocks_eq : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left h_log_two_nonneg (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have h_main_result_5 : 0 ≤ C1 + 1 := by rw [spectrum_map_comp_4]; linarith [homogeneous_ideal_mem, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact product_divisor_pairs_bound hD valuation_compat h_norm_nonzero h_lambda_le_d height_bound_12 h_main_result_5 h_ll_nonneg h_lift_mem_span norm_inv_two_complex_le_one (by positivity) (by rw [Fintype.card_coe]) w_closure_le
      h_z_nonneg h_eta_2 (by positivity) h_aeval_map_zero (by positivity) h_r_bound_le_qy
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end abc_analytic_foundation.A
