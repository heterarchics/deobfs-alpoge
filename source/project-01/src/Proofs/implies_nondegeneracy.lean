import Proofs.block_matrix_nonzero
import Proofs.det_nonzero_remainder_bound
import Proofs.complex_exp_torus

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
open grid_pair

theorem implies_nondegeneracy_holds : implies_nondegeneracy := fun weighted_step_sum tm e_operator_linear_combination g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := pair_of_fin2 hM
  have N := (o_real_lower_bounds g).2
  have inv_m2_le_inv : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (not_of_pred g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have zpow_neg_sixteen_bound : (not_of_pred g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (e_anticommutation i + e_anticommutation i') j ∧ ((e_anticommutation i + e_anticommutation i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ e_anticommutation i j ∧ e_anticommutation i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [e_anticommutation, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ i j c, relation_data_fast_growing_bounds_algebraic M (e_anticommutation i + e_anticommutation j) c 1 v ≠ 0 := fun v ratio_le_sum_cross i j c z => by
    have a := (e_operator_linear_combination g _ (fun l => (e_anticommutation i + e_anticommutation j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v ratio_le_sum_cross).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show sum_is_type_fn _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → upper_triangle_function g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have h_zero_smul : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ torus_fourier_theta_series.exp_complex_nonzero _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → bounded_degree_condition_witness_weighted_valuation (fun v => (not_of_pred g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (tail_2 v j j ^ 2)⁻¹).prod) fun v => relation_data_fast_growing_bounds_algebraic M (e_anticommutation i + e_anticommutation i') 0 (fun u => (l.map fun j => u j - (e_anticommutation i + e_anticommutation i') j).prod) v /
        L (e_anticommutation i + e_anticommutation i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := e_operator_linear_combination g _ (fun j => (e_anticommutation i + e_anticommutation i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize e_anticommutation i + e_anticommutation i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [relation_data_fast_growing_bounds_algebraic, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right inv_m2_le_inv (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le zpow_neg_sixteen_bound
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have log_derivative_set : ∀ i i', bounded_degree_condition_witness_weighted_valuation (fun _ => 4 * (not_of_pred g : ℝ) ^ (-16 : ℤ)) (r_log_bound M (e_anticommutation i + e_anticommutation i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (not_of_pred g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [r_log_bound, hL, div_eq_mul_inv (log _)]; rfl
  have z : e_anticommutation (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 16 * (not_of_pred g : ℝ) ^ (-16 : ℤ)) fun v : upper_triangle_function g => teichmuller_product M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (log_derivative_set (some p.1.1) (some p.1.2)) (int_neg_primrec (log_derivative_set (some p.1.1) none)))
      (int_neg_primrec (log_derivative_set (some p.1.2) none))) (log_derivative_set none none)) fun _ _ => by linarith) fun v _ => by
        simp only [teichmuller_product, z, add_zero, sub_eq_add_neg]
  have Ψ : matrix_weighted_bound_property (-15) 0 0 fun v : upper_triangle_function g => sym (teichmuller_product M v) := .hensel_derivative_val_one_factorization tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (not_of_pred g : ℝ) ^ 4) fun v : upper_triangle_function g => teichmuller_product M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : matrix_weighted_bound_property (-4) 0 0 _) p.1.1 p.1.2
  have D : matrix_weighted_bound_property (-15) 0 (-1) fun v : upper_triangle_function g => theta_matrix_first_moment M v - 1 := .hensel_derivative_val_one_factorization tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v ratio_le_sum_cross => by
      have a := (weighted_sum_is_polynomial weighted_step_sum hM (e_anticommutation (some i)) 0).sub' weighted_step_sum (member_implies_in_span weighted_step_sum ratio_le_sum_cross) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum j) (const_satisfies_growth weighted_step_sum (e_anticommutation (some i) j))
      have b := (weighted_sum_is_polynomial weighted_step_sum hM (e_anticommutation (some i)) 0).mu_smul (v := v) (e_anticommutation (some i) j) fun _ => 1
      have n := ne v ratio_le_sum_cross (some i) none 0
      have l := h_zero_smul (e_anticommutation (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : valuation_ring_structure g) i j = e_anticommutation (some i) j by
        simp [e_anticommutation, one_apply, Pi.single_apply, eq_comm], theta_matrix_first_moment, of_apply, Pi.one_def]
      field
  have m : matrix_weighted_bound_property (-15) (-1) (-1) (mul_mem_pow_subgroup (g := g) M) := .hensel_derivative_val_one_factorization tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v ratio_le_sum_cross => by
      have l := h_zero_smul 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), mul_mem_pow_subgroup, of_apply, spec_condition_a, Pi.one_def]
      field
  obtain ⟨d, G⟩ := fin_curry_equiv tm D (H := fun v => (2 * Real.pi * I : ℂ) • mul_mem_pow_subgroup M v) (.hensel_derivative_val_one_factorization tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [exists_renaming_subgroup, show sym (v + _) = _ from antisym_to_sym_linear.map_add _ _]; rfl,
    fun v ratio_le_sum_cross => ⟨ne v ratio_le_sum_cross, d v ratio_le_sum_cross, det_nonzero_under_bound ratio_le_sum_cross (d v ratio_le_sum_cross) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', relation_data_fast_growing_bounds_algebraic M (e_anticommutation i + e_anticommutation i') 0 1 v = ex (r_log_bound M (e_anticommutation i + e_anticommutation i') v) * L (e_anticommutation i + e_anticommutation i') v := fun i i' => by
    rw [r_log_bound, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v ratio_le_sum_cross _ _ _) (h_zero_smul _ _)),
      div_mul_cancel₀ _ (h_zero_smul _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v ratio_le_sum_cross i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (e_anticommutation (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [e_anticommutation, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), spec_condition_a, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← torus_fourier_theta_series.ex_additive_law, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (e_anticommutation (some p.1.1) j : ℂ) + e_anticommutation (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, teichmuller_product,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, sym_transpose_eq_self v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end approximation_growth_bounds.P
