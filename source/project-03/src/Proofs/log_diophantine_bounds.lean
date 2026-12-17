module
public import Proofs.witt_truncation_hensel
public import Proofs.filtered_poly_witt_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem log_of_nonneg_diophantine_approximation_bounds_3_2 (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (continuity_law_structure F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [continuity_law_structure, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem main_assembly : main_assembly_prop := by
  unfold main_assembly_prop
  intro volume_zero h_intro_6 reduction_coordinate_height_dichotomy h_theta_transform_3 h_e_three h_coord_height_2 h_intro_var_2 strong_approximation n d k K h e t₀ ν κ hd hκ hA h_param_6
  obtain ⟨hn, ht₀, h_compact_covering, hh, hgk_component, k_at_least_three⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h_d_exists_2, h_prime_2⟩ := volume_zero d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h_d_exists_2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_of_nonneg_diophantine_approximation_bounds_3_2 F]))
    exact_mod_cast k_at_least_three
  intro x y hx hy hxy hF0 p hp hkp h_dvd_discr lam s τ is_homogeneous_3 hs g_nonzero_tau tau_nonneg hτ1 h_tau_exists hτ2 h_adjoin_ext
  have h_max_power : ¬ (p : ℤ) ∣ D := fun h' => h_dvd_discr (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => h_dvd_discr (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := h_prime_2 p h_max_power
  obtain ⟨α, β, h_eval_factor, hprim, hind⟩ := h_intro_6 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, h_log_height_nonneg_2, hQ, nu_positive⟩ := h_param_6 p α β hprim
  have hS : ∑ l : Fin 2, (const_dep_two n l - 1) ≤ 2 * (n - 1) := by simp [const_dep_two, Fin.sum_univ_two]
  obtain ⟨f, δ, rational_in_zmultiples_implies_zero, hfh, hδ, h_final_bound_5⟩ := h_e_three (2 * (n - 1)) e p (by omega) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin 2) (const_dep_two n) Q e
    (fun _ => hn) hS h_log_height_nonneg_2 hQ le_rfl
  refine ⟨map_stab p _ _ (X 0 * X 1) ^ (2 * h), ?_, strong_approximation p n h F x y hn hpxy⟩
  refine main_nullstellensatz_membership h_coord_height_2 hn rational_in_zmultiples_implies_zero hfh (by omega) hgk_component hQ h_final_bound_5 (fun I hI => ?_) tau_nonneg h_tau_exists
  refine hensel_approximation_main h_intro_var_2 reduction_coordinate_height_dichotomy h_theta_transform_3 hn (by omega) hF.1 h_eval_factor hprim hind hQ nu_positive h_compact_covering (by omega) hκ is_homogeneous_3 hs
    g_nonzero_tau tau_nonneg hτ1 h_tau_exists hτ2 h_adjoin_ext I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2
