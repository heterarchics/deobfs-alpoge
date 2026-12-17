module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection

theorem eta_nonneg_derivation_approximation_main (𝒮 : setup_data) : 0 ≤ 𝒮.η := by
  obtain ⟨i, left_kernel_of_one_minus_eps, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) left_kernel_of_one_minus_eps]

theorem derivation_bound_by_eta (dichotomy : main_alternative) (mono : derivation_measure_monotone_in_set) (step : inductive_step_property_derivation_approximation_main)
    (recursive_finset : negative_eigenvalue_implies_validity_adelic_transcendence_setup) (space : main_assembly_and_implication_chain) (𝒮 : setup_data) :
    ∀ (r : ℕ) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.fiber_data_structure Φ → X.lie_closed v → X.defect_at_b Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ boolean_component_weight
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, h_lam_def⟩ : ∃ lam : ℝ, lam = (X.defect_at_b Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have is_homogeneous_2 : 0 < lam := by rw [h_lam_def]; exact div_pos (by linarith) (by positivity)
  have hint : X.completable_to_basis v := by
    refine recursive_finset 𝒮 X Φ r v lam is_homogeneous_2 hΦ boolean_component_weight ?_
    intro Φ' diagonalize_cover_result hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) diagonalize_cover_result boolean_component_weight.1 lam is_homogeneous_2 with group_convolution_form | hbasis
    · exfalso
      obtain ⟨X'', weight_data_hypothesis, r'', v'', phi_sum_le_r, h_eval_sum_endo, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) diagonalize_cover_result boolean_component_weight group_convolution_form
      have h1 := ih r'' phi_sum_le_r X'' weight_data_hypothesis v'' h_eval_sum_endo hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ diagonalize_cover_result hsub boolean_component_weight.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 is_homogeneous_2.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.defect_at_b Φ v - 𝒮.η) / 2) := by
        rw [h_lam_def]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ boolean_component_weight.1 hint)

theorem free_hypothesis_chain_main : free_hypothesis_chain_implies_conclusion := by
  intro lintegral_tsum_ite_eq_change_of_vars dichotomy mono step recursive_finset space 𝒮 X Φ hΦ ε hε
  have hη := eta_nonneg_derivation_approximation_main 𝒮
  have hD : X.lie_closed X.D := (lintegral_tsum_ite_eq_change_of_vars 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with group_convolution_form | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', diagonalize_cover_result, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD group_convolution_form
    have h1 := derivation_bound_by_eta dichotomy mono step recursive_finset space 𝒮 r' X' Φ' v' diagonalize_cover_result hv'
    have h0 : X.defect_at_b Φ X.D = 0 := by simp [structure_submodule_embedding_data.defect_at_b]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have exists_orthogonal_nilpotent_element : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, exists_orthogonal_nilpotent_element] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
