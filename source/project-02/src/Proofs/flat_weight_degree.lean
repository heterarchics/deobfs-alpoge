import Proofs.mv_polynomial_height

open scoped BigOperators
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial weight_degree_coverage

theorem flat_main_theorem_wrapper : weight_degree_coverage := by
  intro r T k f hT hk
  obtain ⟨M, norm_sum_eq_m⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := norm_sum_eq_m ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have theorem_aux : flat_degree_bound r = 8 * M := by rw [← norm_sum_eq_m]; rfl
  have hN : 50 * (T * flat_degree_bound r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [theorem_aux] at hk
  have h_coeff_bound_15 : 400 * (T * M) ≤ k := by linarith
  have alt_path_symplectic : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have h_degree_bound_30 : 400 * M ≤ k := by linarith
  have wall : ∀ (g : combinatorial_data_structure r) (i : Fin 5), 0 < g.masked_perturbed_ratio_flat_main_constructions i ∧ g.masked_perturbed_ratio_flat_main_constructions i ≤ 41 * M := fun g i => by
    rw [← norm_sum_eq_m]; exact flat_v_bounds g i
  have main_torsion_result_under_height_axioms : ∀ s, f.weight_tuple s ≤ 41 * M := fun s => by rw [← norm_sum_eq_m]; exact flat_w_upper_bound f s
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : f.e ≤ M := by rw [← norm_sum_eq_m]; exact (e_bounded_by_r_plus_one_cubed f).2
  have w_fintype_var : f.k ≤ M := by rw [← norm_sum_eq_m]; exact flat_k_bounded_by_cubic f
  have between_points_inequality := wall f 2
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := cone_unit_inverse_log_bound f
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := snd_component_properties f
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := top_component_properties f
  obtain ⟨parameter_y_at_least_one, y2, h_zero_set_cover⟩ := indexed_component_properties f 0
  obtain ⟨weighted_finsupp_sum_def, E2, lie_adjugation_intertwining⟩ := indexed_component_properties f 1
  obtain ⟨n1, shift_two_2, degree_triple⟩ := indexed_component_properties f 2
  have h_shift_le_eight : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have degree_le_2 : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul h_coeff_bound_15 h_coeff_bound_15
  have h_mul_le_14 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) alt_path_symplectic
  refine ⟨?_, ?_, ?_, fun s => ⟨(component_properties_flat_polynomial_height_4 f s).1, (component_properties_flat_polynomial_height_4 f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.masked_perturbed_ratio_flat_main_constructions 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold combinatorial_data_structure.constraint_vector
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (total_degree_pow_le_mul (total_degree_mul_le_add_flat_polynomial_height n1 t1) f.e).trans (by omega)
      · exact (total_degree_mul_le_add_flat_polynomial_height (total_degree_pow_le_mul parameter_y_at_least_one f.k)
          (total_degree_pow_le_mul (total_degree_mul_le_add_flat_polynomial_height weighted_finsupp_sum_def (total_degree_mul_le_add_flat_polynomial_height u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (bounded_poly_coeff_bound _ a).trans ?_
      unfold combinatorial_data_structure.constraint_vector
      refine (coeff_natabs_sub_triangle _ _).trans ?_
      have h1 := mv_polynomial_height_pow_le_of_le (mv_polynomial_height_mul_le_of_le shift_two_2 t2) f.e
      have h2 := mv_polynomial_height_mul_le_of_le (mv_polynomial_height_pow_le_of_le y2 f.k)
        (mv_polynomial_height_pow_le_of_le (mv_polynomial_height_mul_le_of_le E2 (mv_polynomial_height_mul_le_of_le primrec_snd_unpair s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := three_pow_n_plus_one_le_two_pow_k (n := f.e) (k := k) (by omega)
      linarith
    · unfold combinatorial_data_structure.constraint_vector
      have hL := (degree_triple.mul bound_on_bind_one_pow_lie_lattice_entry_bounds).pow f.e
      have hR := (h_zero_set_cover.pow f.k).mul ((lie_adjugation_intertwining.mul (witt_vector_generator_root_height_bounds_3_2.mul main_theorem_chain_2_main_implication_chains)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [flat_linear_relation] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.masked_perturbed_ratio_flat_main_constructions 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul derivation_mul_valuation_bound_valuation_quadratic_form_bounds (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul h_degree_bound_30 h_degree_bound_30
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.stdBasis_x ^ 2 * f.var_inr 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (flat_lead_weighted_homogeneous f).pow T
    rw [hlead] at hw ⊢
    have hd := total_degree_mul_le_add_flat_polynomial_height (total_degree_mul_le_add_flat_polynomial_height (total_degree_pow_le_mul u1 2)
      (total_degree_pow_le_mul n1 f.e)) (total_degree_pow_le_mul t1 (f.e - 1))
    have hc := mv_polynomial_height_mul_le_of_le (mv_polynomial_height_mul_le_of_le (mv_polynomial_height_pow_le_of_le primrec_snd_unpair 2) (mv_polynomial_height_pow_le_of_le shift_two_2 f.e))
      (mv_polynomial_height_pow_le_of_le t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.weight_tuple 2 ≤ 8 := h_shift_le_eight
    have h_log_height_10 : f.height_bound_flat_polynomial_setup ≤ 63 * (M * M) := by
      have h1 : f.e * f.masked_perturbed_ratio_flat_main_constructions 2 ≤ M * (41 * M) := Nat.mul_le_mul derivation_mul_valuation_bound_valuation_quadratic_form_bounds between_points_inequality.2
      have h2 : (f.e - 1) * f.weight_tuple 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have h_ih_result_5 : f.height_bound_flat_polynomial_setup = (if f.shift then 14 else 0) + f.e * f.masked_perturbed_ratio_flat_main_constructions 2 + (f.e - 1) * f.weight_tuple 2 := rfl
      rw [h_ih_result_5]
      linarith
    refine ⟨(total_degree_pow_le_mul hd T).trans ?_, fun a => (bounded_poly_coeff_bound _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (mv_polynomial_height_pow_le_of_le hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T derivation_mul_valuation_bound_valuation_quadratic_form_bounds
      exact lift_bound_three_pow (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T h_log_height_10
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * flat_degree_bound r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * flat_degree_bound r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * flat_degree_bound r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * flat_degree_bound r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (bounded_poly_coeff_bound _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.submodule_2 s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => total_degree_pow_le_mul (component_properties_flat_polynomial_height_4 f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (weight_submultiplicative_finset_prod _ _).trans ?_
      calc ∏ s, sum_nat_abs_coeffs_height_bounds_transfer (f.submodule_2 s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => coeff_sum_nonneg _) fun s _ => mv_polynomial_height_pow_le_of_le (component_properties_flat_polynomial_height_4 f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := lift_bound_three_pow (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.submodule_2 s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.weight_tuple s) fun s _ => (component_properties_flat_polynomial_height_4 f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.weight_tuple s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (main_torsion_result_under_height_axioms s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN h_degree_bound_30
            have h0 : 0 ≤ T * flat_degree_bound r * M := Nat.zero_le _
            rw [sq]
            linarith

end bounded_height_framework.Flat.paired_orthogonality
