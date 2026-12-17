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

theorem fundamental_domain_equivalence (h_j_fund_dom : j_invariant_fundamental_domain) {w z : ℂ} (hw : w ∈ upper_half_plane_abc_analytic_foundation) (hz : z ∈ upper_half_plane_abc_analytic_foundation) (h : upper_half_part z = upper_half_part w) :
    ∃ g : SL(2, ℤ), z = F_gl_action_compat g w := by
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

theorem index_type_constructor (h_j_fund_dom : j_invariant_fundamental_domain) {n : ℕ} (V : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n) (hi : i ∈ V.S) (A B : computable_with_exp_bound)
    (h_nonneg_product_13 : number_field_height_bounds_2 A B) :
    ∃ (M : ℕ+) (combined_construction_result : ℝ), 0 ≤ combined_construction_result ∧ ∀ parameter_y_at_least_one : ℝ, combined_construction_result ≤ parameter_y_at_least_one →
      ∀ (block_index_injection : ℕ) (h_quotient_injective : ℂ → ℂ), DifferentiableOn ℂ h_quotient_injective (ball 0 1) →
        (∃ bounded_by_m : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_quotient_injective q‖ ≤ bounded_by_m) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_quotient_injective q).im) →
      ∃ theta_matrix_first_moment : Finset (analytic_data_structure n),
        (∀ β ∈ theta_matrix_first_moment, β.e i = block_index_injection ∧ β.φ i = h_quotient_injective ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ upper_half_plane_abc_analytic_foundation) → componentwise_lift z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          fin_succ_is_type_fn B (e_anticommutation (u + Complex.I * parameter_y_at_least_one) ^ (M : ℕ)) ≠ 0 →
          upper_half_part (z i) = fin_succ_is_type_fn A (e_anticommutation (u + Complex.I * parameter_y_at_least_one) ^ (M : ℕ)) /
            fin_succ_is_type_fn B (e_anticommutation (u + Complex.I * parameter_y_at_least_one) ^ (M : ℕ)) →
          ∃ β ∈ theta_matrix_first_moment, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = F_gl_action_compat g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ upper_half_plane_abc_analytic_foundation ∧ upper_half_part w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 (V.c k)
    exact ⟨τ, τ.im_pos, by rw [j_invariant_coeq, hτ]⟩
  choose w hwH w_nonzero using hw
  set F : Fin n → Polynomial computable_with_exp_bound := fun k => map_field_element (V.matrix_step_poly i k) A B with h_theta_zero_linear
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => lift_nonzero h_nonneg_product_13 (V.matrix_entry_nonzero i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset computable_with_exp_bound), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (eval_polynomial_at (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = fin_succ_is_type_fn y s / fin_succ_is_type_fn (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := newton_polygon_root_asymptotic_alt (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose eisenstein_e2 action_end hP using h2
  set make_tuple : Fin n → computable_with_exp_bound := fun k => abs_val (eisenstein_e2 k) (F k).leadingCoeff with make_tuple_def
  have h_dim_bound : ∀ k ∈ V.S, make_tuple k ≠ 0 := fun k hk =>
    nonzero_exponential_theta_surjectivity_bounds _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : computable_with_exp_bound), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : computable_with_exp_bound),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ covering_property_fast_growing_bounds_algebraic : ℝ, ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im →
        fin_succ_is_type_fn y (e_anticommutation u ^ ((f * m : ℕ+) : ℕ)) / fin_succ_is_type_fn (make_tuple k) (e_anticommutation u ^ ((f * m : ℕ+) : ℕ)) =
          upper_half_part ((e' : ℂ) * u + fin_succ_is_type_fn φ (e_anticommutation u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := ratio_approximation_unconditional y (make_tuple k) (h_dim_bound k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL h_diff_det_2 using h3
  have h4 : ∀ k (y : computable_with_exp_bound) (m : ℕ+), ∃ (e' : ℕ) (φ : computable_with_exp_bound) (covering_property_fast_growing_bounds_algebraic : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im →
        fin_succ_is_type_fn y (e_anticommutation u ^ ((fL k y * m : ℕ+) : ℕ)) / fin_succ_is_type_fn (make_tuple k) (e_anticommutation u ^ ((fL k y * m : ℕ+) : ℕ)) =
          upper_half_part ((e' : ℂ) * u + fin_succ_is_type_fn φ (e_anticommutation u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, covering_property_fast_growing_bounds_algebraic, h2⟩ := h_diff_det_2 k y hk m
      exact ⟨e', φ, covering_property_fast_growing_bounds_algebraic, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL h_galois_embedding h_el hL using h4
  obtain ⟨decision_tree_structure, h_decision_tree⟩ : ∃ decision_tree_structure : ℕ, decision_tree_structure = (∏ k ∈ V.S, (eisenstein_e2 k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (action_end k).toFinset, ((eisenstein_e2 k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have h_power_ineq_3 : 0 < decision_tree_structure := by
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
  set prod_map_scalar_id : Fin n → ℕ := fun k => decision_tree_structure / (eisenstein_e2 k : ℕ) with prod_map_scalar
  have hdk : ∀ k ∈ V.S, prod_map_scalar_id k * (eisenstein_e2 k : ℕ) = decision_tree_structure := fun k hk => Nat.div_mul_cancel (h_nonvanishing_div k hk)
  have h_prod_nonzero : ∀ k ∈ V.S, prod_map_scalar_id k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → computable_with_exp_bound → ℕ+ := fun k y => Nat.toPNat' (decision_tree_structure / ((eisenstein_e2 k : ℕ) * (fL k y : ℕ)))
    with h_with_cond
  have h_nonzero_conductor : ∀ k ∈ V.S, ∀ y ∈ (action_end k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = prod_map_scalar_id k := by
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
    have h2 : prod_map_scalar_id k = (fL k y : ℕ) * c := by
      simp only [prod_map_scalar]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [h_with_cond, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have h_eval_eq_21 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (eval_polynomial_at (F k) ((q ^ prod_map_scalar_id k) ^ (eisenstein_e2 k : ℕ))).IsRoot x →
        ∃ y ∈ action_end k, x = fin_succ_is_type_fn y (q ^ prod_map_scalar_id k) / fin_succ_is_type_fn (F k).leadingCoeff ((q ^ prod_map_scalar_id k) ^ (eisenstein_e2 k : ℕ))) ∧
      (∀ x y : ℂ, fin_succ_is_type_fn B (q ^ decision_tree_structure) ≠ 0 → x = fin_succ_is_type_fn A (q ^ decision_tree_structure) / fin_succ_is_type_fn B (q ^ decision_tree_structure) →
        evalEval x y (V.matrix_step_poly i k) = 0 → (eval_polynomial_at (F k) (q ^ decision_tree_structure)).IsRoot y) ∧
      fin_succ_is_type_fn (make_tuple k) (q ^ prod_map_scalar_id k) = fin_succ_is_type_fn (F k).leadingCoeff ((q ^ prod_map_scalar_id k) ^ (eisenstein_e2 k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((analytic_germ_fundamentals.pow_tendsto_punctured_zero (prod_map_scalar_id k) (h_prod_nonzero k hk)).eventually (hP k hk)).and
      (((analytic_germ_fundamentals.tendsto_pow_zero_analytic_germ_fundamentals decision_tree_structure h_power_ineq_3.ne').eventually (lift_root_property (V.matrix_step_poly i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((analytic_germ_fundamentals.tendsto_pow_zero_analytic_germ_fundamentals (prod_map_scalar_id k) (h_prod_nonzero k hk)).eventually
      (analytic_germ_fundamentals.germ_comp_pow_eq (eisenstein_e2 k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h_eval_eq_21)
  obtain ⟨parameter_norm_bound, norm_bound_witness, h_norm_bound_31⟩ := q_parameter_norm_bound hε
  have h5 : ∀ k (y : computable_with_exp_bound), ∃ h_meromorphic : ℝ, k ∈ V.S → ∀ parameter_y_at_least_one : ℝ, h_meromorphic ≤ parameter_y_at_least_one →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * parameter_y_at_least_one) +
        fin_succ_is_type_fn (h_galois_embedding k y (mult k y)) ((Real.exp (-2 * Real.pi * parameter_y_at_least_one) : ℂ) * q)) (ball 0 1) ∧
      (∃ bounded_by_m : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * parameter_y_at_least_one) +
        fin_succ_is_type_fn (h_galois_embedding k y (mult k y)) ((Real.exp (-2 * Real.pi * parameter_y_at_least_one) : ℂ) * q)‖ ≤ bounded_by_m) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * parameter_y_at_least_one) +
        fin_succ_is_type_fn (h_galois_embedding k y (mult k y)) ((Real.exp (-2 * Real.pi * parameter_y_at_least_one) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨h_meromorphic, eval_option_bound⟩ := scaled_composition_differentiable_bounded (h_galois_embedding k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨h_meromorphic, fun _ => eval_option_bound⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose expression_valuation_geometric_conditions_5 h_continuous_ext using h5
  set false_side_finset : Finset computable_with_exp_bound := V.S.biUnion (fun k => (action_end k).toFinset) with h_finset_def
  obtain ⟨field_bound_b_exponential, h_kappa_prop⟩ := finset_real_valued_bounded_above (V.S ×ˢ false_side_finset)
    (fun p => max (expression_valuation_geometric_conditions_5 p.1 p.2) (h_el p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨decision_tree_structure, h_power_ineq_3⟩, max (max parameter_norm_bound 0) field_bound_b_exponential, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro parameter_y_at_least_one hy1 block_index_injection h_quotient_injective h_intro_98 h_extra_hypothesis_10 h_inj_prop
  have y_lower_bound : parameter_norm_bound ≤ parameter_y_at_least_one := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have h_y_pow_bound : 0 ≤ parameter_y_at_least_one := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have h_lift_preserves_pair : ∀ k ∈ V.S, ∀ y ∈ (action_end k).toFinset, expression_valuation_geometric_conditions_5 k y ≤ parameter_y_at_least_one ∧ h_el k y (mult k y) ≤ parameter_y_at_least_one := by
    intro k hk y hy
    have h := h_kappa_prop (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set product_triple_le : ℝ := Real.exp (-2 * Real.pi * parameter_y_at_least_one) with exp_neg_two_pi
  set T : Fin n → Finset computable_with_exp_bound := fun k => if k ∈ V.S ∧ k ≠ i then (action_end k).toFinset else {0}
    with ht_def
  set sign_eq_eval : (Fin n → computable_with_exp_bound) → Fin n → ℕ := fun σ k =>
    if k = i then block_index_injection else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with h_block_val
  set sigma_map_x : (Fin n → computable_with_exp_bound) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then h_quotient_injective else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * parameter_y_at_least_one) + fin_succ_is_type_fn (h_galois_embedding k (σ k) (mult k (σ k))) ((product_triple_le : ℂ) * q)) else fun _ => w k
    with graded_submodule_mem
  have diff_on_ball_3 : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (sigma_map_x σ k) (ball 0 1) ∧
      (∃ bounded_by_m : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖sigma_map_x σ k q‖ ≤ bounded_by_m) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (sigma_map_x σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [graded_submodule_mem, if_pos hki]
      exact ⟨h_intro_98, h_extra_hypothesis_10, h_inj_prop⟩
    · by_cases hk : k ∈ V.S
      · have h_sigma_lower_bound_2 : σ k ∈ (action_end k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [ht_def, if_pos (And.intro hk hki)] using this
        simp only [graded_submodule_mem, if_neg hki, if_pos hk]
        exact h_continuous_ext k (σ k) hk parameter_y_at_least_one (h_lift_preserves_pair k hk (σ k) h_sigma_lower_bound_2).1
      · simp only [graded_submodule_mem, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → computable_with_exp_bound) → σ ∈ Fintype.piFinset T → analytic_data_structure n := fun σ hσ =>
    graded_polynomial_tuple_submodule (sign_eq_eval σ) (sigma_map_x σ) (fun k => (diff_on_ball_3 σ hσ k).1)
      (bounded_image_under_lift _ (fun k => (diff_on_ball_3 σ hσ k).2.1) (fun k => (diff_on_ball_3 σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, graded_polynomial_tuple_submodule, h_block_val], by simp [mk, graded_polynomial_tuple_submodule, graded_submodule_mem], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, graded_polynomial_tuple_submodule, h_block_val, hki, hk], w k, fun q => by
      simp [mk, graded_polynomial_tuple_submodule, graded_submodule_mem, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := e_anticommutation (u + Complex.I * parameter_y_at_least_one) with hq0_def
    have zero_character_bounded_denominator : q0 ≠ 0 := exponential_nonzero_exponential_theta_surjectivity_bounds _
    have h_dist_lt_eps : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact h_norm_bound_31 _ (by simp; linarith)
    have hE := hball h_dist_lt_eps (Set.mem_compl_singleton_iff.mpr zero_character_bounded_denominator)
    change fin_succ_is_type_fn B (q0 ^ decision_tree_structure) ≠ 0 at hB
    change upper_half_part (z i) = fin_succ_is_type_fn A (q0 ^ decision_tree_structure) / fin_succ_is_type_fn B (q0 ^ decision_tree_structure) at hA
    have hex : ∀ k, ∃ y : computable_with_exp_bound, k ∈ V.S → k ≠ i → y ∈ action_end k ∧
        upper_half_part (z k) = fin_succ_is_type_fn y (q0 ^ prod_map_scalar_id k) / fin_succ_is_type_fn (F k).leadingCoeff ((q0 ^ prod_map_scalar_id k) ^ (eisenstein_e2 k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have bounded_integral_power_and_root := (hE k hk).2.1 (upper_half_part (z i)) (upper_half_part (z k)) hB hA (V.eval_poly_system_zero i hi k hk (componentwise_lift z) hV)
        rw [← hdk k hk, pow_mul] at bounded_integral_power_and_root
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (upper_half_part (z k)) bounded_integral_power_and_root
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose h_prime_order h_sigma_exists_2 using hex
    set σ : Fin n → computable_with_exp_bound := fun k => if k ∈ V.S ∧ k ≠ i then h_prime_order k else 0 with sigma_def
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [sigma_def, ht_def, if_pos h]
        exact Multiset.mem_toFinset.mpr (h_sigma_exists_2 k h.1 h.2).1
      · simp [sigma_def, ht_def, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have h_beta_bounded : (mk σ hσ).β u k ∈ upper_half_plane_abc_analytic_foundation := beta_maps_upper_half_plane _ hu k
    apply fundamental_domain_equivalence h_j_fund_dom h_beta_bounded (hz k)
    by_cases hk : k ∈ V.S
    · have h_sigma_lower_bound_2 : σ k = h_prime_order k := by simp [sigma_def, hk, hki]
      obtain ⟨hy, hx⟩ := h_sigma_exists_2 k hk hki
      have primitive_recursive_primitive_recursive_approximation_3 : h_prime_order k ∈ (action_end k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (h_prime_order k) (mult k (h_prime_order k)) hk).2 (u + Complex.I * parameter_y_at_least_one) (by
        have := (h_lift_preserves_pair k hk (h_prime_order k)   primitive_recursive_primitive_recursive_approximation_3).2
        simp
        linarith)
      rw [h_nonzero_conductor k hk (h_prime_order k) primitive_recursive_primitive_recursive_approximation_3, ← hq0_def, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, graded_polynomial_tuple_submodule, analytic_data_structure.β,    h_block_val, graded_submodule_mem, if_neg hki, if_pos hk, h_sigma_lower_bound_2]
      rw [← theta_shift_by_imaginary, ← hq0_def]
      ring
    · rw [show upper_half_part (z k) = V.c k from V.const k hk (componentwise_lift z) hV, ← w_nonzero k]
      congr 1
      simp [mk, graded_polynomial_tuple_submodule, analytic_data_structure.β, h_block_val, graded_submodule_mem, hki, hk]

end

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds
