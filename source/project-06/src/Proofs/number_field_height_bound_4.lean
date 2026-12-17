import Proofs.bounded_height_number_field
import Proofs.diophantine_height_bound

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system
open algebraic_number_theory_minkowski

theorem number_field_contradiction {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : auxiliary_polynomial_condition_def cd) (hS : main_reduction_existence cp)
    (hA : witt_vector_main_hypothesis) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * number_field_height_complexity F ≤ J → nonzero_element_reduction_property F (Fin 5) (Fin 2) 2 1 (coarse_degree_bound a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : lifted_good_data a N Λ G α β lam) (hΛ : Λ ≤ L) (complexification_tensor_lift : 1 ≤ L)
    (h_bound_34 : auxiliary_solution_data a N L G h m₀ z)
    (hh : 4 * ((coarse_degree_bound a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (h_height_error_eq : B * number_field_height_complexity F ≤ 2 * h) : False := by
  have quadratic_form_real_part_nonnegativity := plus_one_le_root_height_bounds_3 a N
  have h_sixteen_a_le_bound : 16 * a ≤ coarse_degree_bound a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold coarse_degree_bound
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ coarse_degree_bound a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold coarse_degree_bound
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨left_kernel_of_one_minus_eps, h_l_bound, h_alg_indep_basis, hca, hγ, h_main_3⟩ := real_parameter_inequalities_algebraic_number_theory_minkowski (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha h_sixteen_a_le_bound quadratic_form_real_part_nonnegativity hwk hB0 hD0 complexification_tensor_lift hh
  obtain ⟨J, matrix_j_def⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← matrix_j_def] at left_kernel_of_one_minus_eps h_alg_indep_basis h_main_3 hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) left_kernel_of_one_minus_eps.le
  have h_extra_5 : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ left_kernel_of_one_minus_eps.ne'
  have height_complexity_bound : B * number_field_height_complexity F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
    rw [matrix_j_def]
    nlinarith
  obtain ⟨E₁, h_approx_condition, h_e_bound, hd_remainder⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, h_prob_indep_bound, h_e2, h_last_10⟩ := hS a N F G L h m₀ z (hID.togood_polynomial_data.mono hΛ) h_bound_34
  have h_tower_var := hC J height_complexity_bound
  have hz : ∀ l, log_house (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc log_house (z l) ≤ wt a l * (h + L) := h_bound_34.size l
        _ = c * wt a l * J := by rw [← h_extra_5]; ring
    · have := mul_le_mul_of_nonneg_left (wt_le_a ha l) hc0
      linarith
  have hρ : ∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 (coarse_degree_bound a N) B J (density_x G m₀ i) ∧ MvPolynomial.eval z (density_x G m₀ i) = 0 :=
    fun i => ⟨⟨(h_bound_34.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((h_bound_34.rel i).2.1 m) hB0) h_alg_indep_basis⟩,
      (h_bound_34.rel i).2.2⟩
  have pos_log_bound : ∀ j < 1, (fun _ => bound_intermediate a N + 1) j ≤ coarse_degree_bound a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * bound_intermediate a N) j ∧ (fun _ => c * bound_intermediate a N) j + 1 / (coarse_degree_bound a N : ℝ) ≤
        ((fun _ => bound_intermediate a N + 1) j : ℕ) * (local_height_weight (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨quadratic_form_real_part_nonnegativity, h_bound_34.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact h_bound_34.norm
  have hMk : local_height_weight (E₁ * E₂) ≤ coarse_degree_bound a N * J := by
    have h1 := norm_le_sup_norm (E₁ * E₂)
    have h2 := bounded_height_framework.F.house_function_and_height_multiplicativity.height_mul_le_add_height_log_max_one_inequalities E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at h_main_3 h_e2
    linarith
  obtain ⟨p, hp, σ, hu, hkp, h_forall_b_y⟩ := h_tower_var z (density_x G m₀) (fun _ => 0) (fun _ => bound_intermediate a N + 1)
    (fun l => c * wt a l) (fun _ => c * bound_intermediate a N) (E₁ * E₂) hz hρ pos_log_bound (mul_ne_zero h_approx_condition h_prob_indep_bound) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have prod_ne_zero_2 := hd_remainder p σ hu.1 hkp
  obtain ⟨h_ring, height_zero_one_bound, hxz, hx0, hm0⟩ := h_last_10 p σ hu.2
  obtain ⟨Q, h_q_plus_one_bound, h_lies_over, h_comap_iff, h_q_ne_bot⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ h_ring prod_ne_zero_2 height_zero_one_bound hxz hx0 hm0 fun q => mv_poly_eval_commutes_with_ring_hom_algebraic_number_theory_minkowski σ m₀ z q (h_bound_34.rel q).2.2
  apply h_q_ne_bot
  apply h_forall_b_y Q
  simp only [coefficient_map_commutes] at h_comap_iff
  exact p_in_witt_vector_membership h_q_plus_one_bound (norm_set_scaling hc0 h_lies_over) h_comap_iff

theorem distance_sum_lower_bound {cm int_to_rat_coe cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : descent_step_property_algebraic_number_theory_minkowski cm) (hQ : Weierstrass_cyclotomic_data int_to_rat_coe)
    (hD : auxiliary_polynomial_condition_def cd) (hS : main_reduction_existence cp) (hA : witt_vector_main_hypothesis) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * number_field_height_complexity F ≤ J → nonzero_element_reduction_property F (Fin 5) (Fin 2) 2 1 (coarse_degree_bound a N) B J) {G : (analytic_growth_bounds F)[X]} {α β : F}
    {lam : analytic_growth_bounds F} (matrix_step_data : atlas_data_structure a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    diophantine_approximation_height_bounds.ht t ≤ combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N * (problem_complexity_measure G α β lam + number_field_height_complexity F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have hgk_component := lower_bound_five_root_height_bounds_3_2 a N
  have hBC : B + 1 ≤ combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N := by
    unfold algebraic_number_theory_minkowski.combined_degree_parameter
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (field_lower_bound (F := F))
  have h_is_unit_diff := nonneg_algebraic_number_theory_minkowski_7 G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = problem_complexity_measure G α β lam + height_bound_constant_def F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((int_to_rat_coe a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (coarse_degree_bound a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have preservation : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have cq_ne_zero : (0 : ℝ) ≤ int_to_rat_coe a N := Nat.cast_nonneg _
  have complexification_tensor_lift : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((int_to_rat_coe a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ coarse_degree_bound a N := by exact_mod_cast hgk_component
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ coarse_degree_bound a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have cm_mul_x_le_l : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have h_scaled_bound : (int_to_rat_coe a N : ℝ) * ((cm a N : ℝ) * X + height_bound_constant_def F) ≤ L := by
    rw [hL]
    have : height_bound_constant_def F ≤ X := by linarith
    nlinarith
  have hCX : (combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold algebraic_number_theory_minkowski.combined_degree_parameter
    push_cast
    ring
  have h_degree_height : (combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N : ℝ) * height_bound_constant_def F ≤ combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N * number_field_height_complexity F :=
    mul_le_mul_of_nonneg_left (height_bound_constant_leq_complexity F) (Nat.cast_nonneg _)
  have valuation_compat_3 : (0 : ℝ) ≤ combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have degree_nonneg : (0 : ℝ) ≤ combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N * problem_complexity_measure G α β lam := mul_nonneg valuation_compat_3 h_is_unit_diff
  have h_det_norm_lower_bound : 8 * P * L < diophantine_approximation_height_bounds.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have h_degree_lt_height : combined_degree_parameter cm int_to_rat_coe cd cp (fun _ => B) a N * number_field_height_complexity F < diophantine_approximation_height_bounds.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) matrix_step_data (by rw [hX]) s t hst with
    aeval_homogeneous_scaling_span_integrality_transcendence | ⟨G', α', β', h_poly_witness, s', t', hID, hres, hst', h_approx_bound_12, hinf⟩
  · linarith
  obtain ⟨m₀, z, h_bound_34⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) matrix_step_data.a1 matrix_step_data.N2 hID.togood_polynomial_data hres hst' hinf
  have mul_le_right_3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (height_bound_constant_leq_complexity F)))
  exact number_field_contradiction hD hS hA hC matrix_step_data.a1 matrix_step_data.N2 hID cm_mul_x_le_l complexification_tensor_lift (h_bound_34.mono h_scaled_bound)
    (by rw [← hP]; linarith) (by linarith)

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
