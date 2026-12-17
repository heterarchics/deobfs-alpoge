import Mathlib
import Proofs.theta_series_surjectivity
import Proofs.germ_ring_polynomial_eval
import Proofs.discriminant_cusp_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem fundamental_domain_equivalence (h_j_fund_dom : j_invariant_fundamental_domain) {w z : ℂ} (hw : w ∈ bounded_coefficient_condition_bounded_growth_radical) (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) (h : upper_half_part z = upper_half_part w) :
    ∃ g : SL(2, ℤ), z = gamma_order_equiv g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : j_invariant_abc_analytic_foundation τ = j_invariant_abc_analytic_foundation τ' := by
    rw [← j_invariant_coeq, ← j_invariant_coeq]
    exact h.symm
  obtain ⟨g, hg⟩ := h_j_fund_dom τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← sl2z_action_compat_coe] at h2
  exact h2

theorem index_type_constructor (h_j_fund_dom : j_invariant_fundamental_domain) {n : ℕ} (V : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n) (hi : i ∈ V.S) (A B : main_hypotheses_bundle_automorphic_transfer_framework_2)
    (h_nonneg_product_13 : number_field_height_bounds_2 A B) :
    ∃ (M : ℕ+) (combined_construction_result : ℝ), 0 ≤ combined_construction_result ∧ ∀ one_le_y_x : ℝ, combined_construction_result ≤ one_le_y_x →
      ∀ (block_index_injection : ℕ) (h_quotient_injective_2 : ℂ → ℂ), DifferentiableOn ℂ h_quotient_injective_2 (ball 0 1) →
        (∃ shift_le_out : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_quotient_injective_2 q‖ ≤ shift_le_out) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_quotient_injective_2 q).im) →
      ∃ shifted_basis_orthogonal : Finset (analytic_data_structure n),
        (∀ β ∈ shifted_basis_orthogonal, β.e i = block_index_injection ∧ β.φ i = h_quotient_injective_2 ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ bounded_coefficient_condition_bounded_growth_radical) → componentwise_lift z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          of_Over_pair B (exp_decay_factor (u + Complex.I * one_le_y_x) ^ (M : ℕ)) ≠ 0 →
          upper_half_part (z i) = of_Over_pair A (exp_decay_factor (u + Complex.I * one_le_y_x) ^ (M : ℕ)) /
            of_Over_pair B (exp_decay_factor (u + Complex.I * one_le_y_x) ^ (M : ℕ)) →
          ∃ β ∈ shifted_basis_orthogonal, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = gamma_order_equiv g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ bounded_coefficient_condition_bounded_growth_radical ∧ upper_half_part w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 (V.c k)
    exact ⟨τ, τ.im_pos, by rw [j_invariant_coeq, hτ]⟩
  choose w hwH w_nonzero using hw
  set F : Fin n → Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2 := fun k => transported_element (V.matrix_step_poly i k) A B with h_theta_zero_linear
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => lift_nonzero h_nonneg_product_13 (V.matrix_entry_nonzero i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset main_hypotheses_bundle_automorphic_transfer_framework_2), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (eval_polynomial_at (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = of_Over_pair y s / of_Over_pair (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := newton_polygon_root_asymptotic_alt (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose eisenstein_e2 action_end hP using h2
  set make_tuple : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2 := fun k => sc_implies (eisenstein_e2 k) (F k).leadingCoeff with make_tuple_def
  have h_dim_bound : ∀ k ∈ V.S, make_tuple k ≠ 0 := fun k hk =>
    nonzero_exponential_theta_surjectivity_bounds _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : main_hypotheses_bundle_automorphic_transfer_framework_2), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : main_hypotheses_bundle_automorphic_transfer_framework_2),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ covering_property_fast_growing_bounds_algebraic : ℝ, ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im →
        of_Over_pair y (exp_decay_factor u ^ ((f * m : ℕ+) : ℕ)) / of_Over_pair (make_tuple k) (exp_decay_factor u ^ ((f * m : ℕ+) : ℕ)) =
          upper_half_part ((e' : ℂ) * u + of_Over_pair φ (exp_decay_factor u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := ratio_approximation_unconditional y (make_tuple k) (h_dim_bound k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL h_diff_det_2 using h3
  have h4 : ∀ k (y : main_hypotheses_bundle_automorphic_transfer_framework_2) (m : ℕ+), ∃ (e' : ℕ) (φ : main_hypotheses_bundle_automorphic_transfer_framework_2) (covering_property_fast_growing_bounds_algebraic : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im →
        of_Over_pair y (exp_decay_factor u ^ ((fL k y * m : ℕ+) : ℕ)) / of_Over_pair (make_tuple k) (exp_decay_factor u ^ ((fL k y * m : ℕ+) : ℕ)) =
          upper_half_part ((e' : ℂ) * u + of_Over_pair φ (exp_decay_factor u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, covering_property_fast_growing_bounds_algebraic, h2⟩ := h_diff_det_2 k y hk m
      exact ⟨e', φ, covering_property_fast_growing_bounds_algebraic, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL h_galois_embedding h_el hL using h4
  obtain ⟨decision_tree_structure, h_decision_tree⟩ : ∃ decision_tree_structure : ℕ, decision_tree_structure = (∏ k ∈ V.S, (eisenstein_e2 k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (action_end k).toFinset, ((eisenstein_e2 k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have h_power_ineq_5 : 0 < decision_tree_structure := by
    rw [h_decision_tree]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have h_nonvanishing_div : ∀ k ∈ V.S, (eisenstein_e2 k : ℕ) ∣ decision_tree_structure := fun k hk => by
    rw [h_decision_tree]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (eisenstein_e2 k : ℕ)) hk) _
  have h_dvd_card : ∀ k ∈ V.S, ∀ y ∈ (action_end k).toFinset, (eisenstein_e2 k : ℕ) * (fL k y : ℕ) ∣ decision_tree_structure :=
    fun k hk y hy => by
      rw [h_decision_tree]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (eisenstein_e2 k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (action_end k).toFinset, (eisenstein_e2 k : ℕ) * (fL k y : ℕ)) hk)) _
  set seminorm_vanishes_on_j : Fin n → ℕ := fun k => decision_tree_structure / (eisenstein_e2 k : ℕ) with prod_map_scalar
  have hdk : ∀ k ∈ V.S, seminorm_vanishes_on_j k * (eisenstein_e2 k : ℕ) = decision_tree_structure := fun k hk => Nat.div_mul_cancel (h_nonvanishing_div k hk)
  have h_prod_nonzero : ∀ k ∈ V.S, seminorm_vanishes_on_j k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2 → ℕ+ := fun k y => Nat.toPNat' (decision_tree_structure / ((eisenstein_e2 k : ℕ) * (fL k y : ℕ)))
    with h_with_cond
  have h_nonzero_conductor : ∀ k ∈ V.S, ∀ y ∈ (action_end k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = seminorm_vanishes_on_j k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := h_dvd_card k hk y hy
    have he : 0 < (eisenstein_e2 k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : decision_tree_structure / ((eisenstein_e2 k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : seminorm_vanishes_on_j k = (fL k y : ℕ) * c := by
      simp only [prod_map_scalar]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [h_with_cond, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have h_eval_eq_17 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (eval_polynomial_at (F k) ((q ^ seminorm_vanishes_on_j k) ^ (eisenstein_e2 k : ℕ))).IsRoot x →
        ∃ y ∈ action_end k, x = of_Over_pair y (q ^ seminorm_vanishes_on_j k) / of_Over_pair (F k).leadingCoeff ((q ^ seminorm_vanishes_on_j k) ^ (eisenstein_e2 k : ℕ))) ∧
      (∀ x y : ℂ, of_Over_pair B (q ^ decision_tree_structure) ≠ 0 → x = of_Over_pair A (q ^ decision_tree_structure) / of_Over_pair B (q ^ decision_tree_structure) →
        evalEval x y (V.matrix_step_poly i k) = 0 → (eval_polynomial_at (F k) (q ^ decision_tree_structure)).IsRoot y) ∧
      of_Over_pair (make_tuple k) (q ^ seminorm_vanishes_on_j k) = of_Over_pair (F k).leadingCoeff ((q ^ seminorm_vanishes_on_j k) ^ (eisenstein_e2 k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((analytic_germ_fundamentals.pow_tendsto_punctured_zero (seminorm_vanishes_on_j k) (h_prod_nonzero k hk)).eventually (hP k hk)).and
      (((analytic_germ_fundamentals.tendsto_pow_zero_analytic_germ_fundamentals decision_tree_structure h_power_ineq_5.ne').eventually (lift_root_property (V.matrix_step_poly i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((analytic_germ_fundamentals.tendsto_pow_zero_analytic_germ_fundamentals (seminorm_vanishes_on_j k) (h_prod_nonzero k hk)).eventually
      (analytic_germ_fundamentals.germ_comp_pow_eq (eisenstein_e2 k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h_eval_eq_17)
  obtain ⟨parameter_norm_bound, norm_bound_witness, h_norm_bound_48⟩ := q_parameter_norm_bound hε
  have h5 : ∀ k (y : main_hypotheses_bundle_automorphic_transfer_framework_2), ∃ h_meromorphic : ℝ, k ∈ V.S → ∀ one_le_y_x : ℝ, h_meromorphic ≤ one_le_y_x →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * one_le_y_x) +
        of_Over_pair (h_galois_embedding k y (mult k y)) ((Real.exp (-2 * Real.pi * one_le_y_x) : ℂ) * q)) (ball 0 1) ∧
      (∃ shift_le_out : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * one_le_y_x) +
        of_Over_pair (h_galois_embedding k y (mult k y)) ((Real.exp (-2 * Real.pi * one_le_y_x) : ℂ) * q)‖ ≤ shift_le_out) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * one_le_y_x) +
        of_Over_pair (h_galois_embedding k y (mult k y)) ((Real.exp (-2 * Real.pi * one_le_y_x) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨h_meromorphic, eval_option_bound⟩ := scaled_composition_differentiable_bounded (h_galois_embedding k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨h_meromorphic, fun _ => eval_option_bound⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose expression_valuation_geometric_conditions_5 h_continuous_ext using h5
  set false_side_finset : Finset main_hypotheses_bundle_automorphic_transfer_framework_2 := V.S.biUnion (fun k => (action_end k).toFinset) with h_finset_def
  obtain ⟨field_bound_b_exponential, h_kappa_prop⟩ := finset_real_valued_bounded_above (V.S ×ˢ false_side_finset)
    (fun p => max (expression_valuation_geometric_conditions_5 p.1 p.2) (h_el p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨decision_tree_structure, h_power_ineq_5⟩, max (max parameter_norm_bound 0) field_bound_b_exponential, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro one_le_y_x hy1 block_index_injection h_quotient_injective_2 h_intro_82 h_extra_hypothesis_9 h_inj_prop
  have y_lower_bound : parameter_norm_bound ≤ one_le_y_x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have h_y_pow_bound : 0 ≤ one_le_y_x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have h_lift_preserves_pair : ∀ k ∈ V.S, ∀ y ∈ (action_end k).toFinset, expression_valuation_geometric_conditions_5 k y ≤ one_le_y_x ∧ h_el k y (mult k y) ≤ one_le_y_x := by
    intro k hk y hy
    have h := h_kappa_prop (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set product_triple_le : ℝ := Real.exp (-2 * Real.pi * one_le_y_x) with exp_neg_two_pi
  set T : Fin n → Finset main_hypotheses_bundle_automorphic_transfer_framework_2 := fun k => if k ∈ V.S ∧ k ≠ i then (action_end k).toFinset else {0}
    with ht_def
  set sign_eq_eval : (Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2) → Fin n → ℕ := fun σ k =>
    if k = i then block_index_injection else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with h_block_val
  set sigma_map_x : (Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then h_quotient_injective_2 else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * one_le_y_x) + of_Over_pair (h_galois_embedding k (σ k) (mult k (σ k))) ((product_triple_le : ℂ) * q)) else fun _ => w k
    with graded_submodule_mem
  have diff_on_ball : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (sigma_map_x σ k) (ball 0 1) ∧
      (∃ shift_le_out : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖sigma_map_x σ k q‖ ≤ shift_le_out) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (sigma_map_x σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [graded_submodule_mem, if_pos hki]
      exact ⟨h_intro_82, h_extra_hypothesis_9, h_inj_prop⟩
    · by_cases hk : k ∈ V.S
      · have h_sigma_lower_bound_2 : σ k ∈ (action_end k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [ht_def, if_pos (And.intro hk hki)] using this
        simp only [graded_submodule_mem, if_neg hki, if_pos hk]
        exact h_continuous_ext k (σ k) hk one_le_y_x (h_lift_preserves_pair k hk (σ k) h_sigma_lower_bound_2).1
      · simp only [graded_submodule_mem, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2) → σ ∈ Fintype.piFinset T → analytic_data_structure n := fun σ hσ =>
    mk_exponential_theta_surjectivity_bounds (sign_eq_eval σ) (sigma_map_x σ) (fun k => (diff_on_ball σ hσ k).1)
      (energy_bounded_above_critical _ (fun k => (diff_on_ball σ hσ k).2.1) (fun k => (diff_on_ball σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, mk_exponential_theta_surjectivity_bounds, h_block_val], by simp [mk, mk_exponential_theta_surjectivity_bounds, graded_submodule_mem], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, mk_exponential_theta_surjectivity_bounds, h_block_val, hki, hk], w k, fun q => by
      simp [mk, mk_exponential_theta_surjectivity_bounds, graded_submodule_mem, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := exp_decay_factor (u + Complex.I * one_le_y_x) with hq0_def
    have zero_character_bounded_denominator : q0 ≠ 0 := exponential_nonzero_exponential_theta_surjectivity_bounds _
    have h_dist_lt_eps : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact h_norm_bound_48 _ (by simp; linarith)
    have hE := hball h_dist_lt_eps (Set.mem_compl_singleton_iff.mpr zero_character_bounded_denominator)
    change of_Over_pair B (q0 ^ decision_tree_structure) ≠ 0 at hB
    change upper_half_part (z i) = of_Over_pair A (q0 ^ decision_tree_structure) / of_Over_pair B (q0 ^ decision_tree_structure) at hA
    have hex : ∀ k, ∃ y : main_hypotheses_bundle_automorphic_transfer_framework_2, k ∈ V.S → k ≠ i → y ∈ action_end k ∧
        upper_half_part (z k) = of_Over_pair y (q0 ^ seminorm_vanishes_on_j k) / of_Over_pair (F k).leadingCoeff ((q0 ^ seminorm_vanishes_on_j k) ^ (eisenstein_e2 k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have bounded_integral_power_and_root := (hE k hk).2.1 (upper_half_part (z i)) (upper_half_part (z k)) hB hA (V.eval_poly_system_zero i hi k hk (componentwise_lift z) hV)
        rw [← hdk k hk, pow_mul] at bounded_integral_power_and_root
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (upper_half_part (z k)) bounded_integral_power_and_root
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose h_prime_order h_sigma_exists_2 using hex
    set σ : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2 := fun k => if k ∈ V.S ∧ k ≠ i then h_prime_order k else 0 with sigma_def
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [sigma_def, ht_def, if_pos h]
        exact Multiset.mem_toFinset.mpr (h_sigma_exists_2 k h.1 h.2).1
      · simp [sigma_def, ht_def, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have h_beta_bounded : (mk σ hσ).β u k ∈ bounded_coefficient_condition_bounded_growth_radical := beta_maps_upper_half_plane _ hu k
    apply fundamental_domain_equivalence h_j_fund_dom h_beta_bounded (hz k)
    by_cases hk : k ∈ V.S
    · have h_sigma_lower_bound_2 : σ k = h_prime_order k := by simp [sigma_def, hk, hki]
      obtain ⟨hy, hx⟩ := h_sigma_exists_2 k hk hki
      have primitive_recursive_primitive_recursive_approximation_3 : h_prime_order k ∈ (action_end k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (h_prime_order k) (mult k (h_prime_order k)) hk).2 (u + Complex.I * one_le_y_x) (by
        have := (h_lift_preserves_pair k hk (h_prime_order k)   primitive_recursive_primitive_recursive_approximation_3).2
        simp
        linarith)
      rw [h_nonzero_conductor k hk (h_prime_order k) primitive_recursive_primitive_recursive_approximation_3, ← hq0_def, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, mk_exponential_theta_surjectivity_bounds, analytic_data_structure.β,    h_block_val, graded_submodule_mem, if_neg hki, if_pos hk, h_sigma_lower_bound_2]
      rw [← theta_shift_by_imaginary, ← hq0_def]
      ring
    · rw [show upper_half_part (z k) = V.c k from V.const k hk (componentwise_lift z) hV, ← w_nonzero k]
      congr 1
      simp [mk, mk_exponential_theta_surjectivity_bounds, analytic_data_structure.β, h_block_val, graded_submodule_mem, hki, hk]

end

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds
