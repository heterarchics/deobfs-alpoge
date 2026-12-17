import Proofs.resultant_height_descent
import Proofs.archimedean_ideal_bound
import Proofs.derivative_root_height
import Proofs.mv_poly_coeff_house_bound
import Proofs.height_bound_poly_root
import Proofs.height_subadditivity_bounds
import Proofs.witt_vector_bounds_2

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Polynomial entropy_decomposition_determinant IsDedekindDomain
open D (eval_polynomial_at_pair)
open height_bound_monomial_system (log_house)
open algebraic_number_theory_minkowski (height_bound_constant_def local_height_weight nonzero_element_reduction_property field_lower_bound norm_le_sup_norm p_in_witt_vector_membership house_degree_nonneg)

theorem lower_bound_number_field_height_descent {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ coarse_degree_bound a N := by
  unfold coarse_degree_bound
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem height_shift_bound_number_field_height_descent {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht (t + j) + height_bound_constant_def F := by
  have h₁ := height_subadditivity_bounds.height_subadditive_addition (t + j) (-(j : F))
  have h₂ : diophantine_approximation_height_bounds.ht (-(j : F)) = diophantine_approximation_height_bounds.ht (j : F) := by unfold diophantine_approximation_height_bounds.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold height_bound_constant_def
  linarith [height_subadditivity_bounds.height_nat_le_n_height_bound_transcendence (F := F) j, house_degree_nonneg F]

theorem main_contradiction_number_field_height_descent (hE : witt_vector_main_hypothesis) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → nonzero_element_reduction_property F (Fin 5) (Fin 2) 2 1 (coarse_degree_bound a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {index_type_b_index_type_construction : (𝓞 F)[X][X]} {x y w u1 primrec_snd_unpair m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (one_le_lambda : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (h_shift_le_out : T ≤ h)
    (h_alg_indep_basis : (upper_degree_bound a N : ℝ) + 1 ≤ B ^ 2) (hb_cast_k : B ≤ (coarse_degree_bound a N : ℝ)) (h_divisibility_5 : 20 * μ ≤ B) (h_valuation_eq : (a : ℝ) ≤ μ)
    (sum_x_coords : log_house x ≤ h + Λ) (cross_term_matrix : log_house y ≤ a * (h + 3 * Λ))
    (swap_flag : 2 * N * log_house w ≤ h + Λ) (ad_invariant_top : log_house u1 ≤ h + Λ) (transfer_property_between_fields : log_house primrec_snd_unpair ≤ h + Λ)
    (height_lower_bound_2 : h - 1 ≤ local_height_weight x)
    (hρ : ∀ q, (density_x a N index_type_b_index_type_construction m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, log_house ((density_x a N index_type_b_index_type_construction m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, primrec_snd_unpair] (density_x a N index_type_b_index_type_construction m0 q) = 0)
    (hx0 : x ≠ 0) (omega1_relation : M ≠ 0) (sM : log_house M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), IsUnit (σ M) → N < p →
      good_function_structure_probabilistic_independence_bounds a N l p (index_type_b_index_type_construction.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, primrec_snd_unpair] i)) : False := by
  obtain ⟨k₁, -, -, -, -, h_coord_height, h_k1_bound, -⟩ := parameter_chain_inequalities ha hN le_rfl
  have k₄ := lower_bound_number_field_height_descent ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_val_bound_9 : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have obtain_component_2 : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have left_kernel_of_one_minus_eps : 0 < 10 * μ * h := by positivity
  have h_choose_6 : h ≤ 10 * μ * h := by linarith
  have h_mem_7 := fractional_bound_inequality one_le_lambda n₃ (Nat.cast_nonneg (upper_degree_bound a N)) h_alg_indep_basis le_rfl hμ1 (h_divisibility_5.trans hb_cast_k)
    ((one_mul _).trans_le height_lower_bound_2)
  rw [one_mul] at h_mem_7
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have g_nonzero_tau : 0 ≤ τ := by positivity
  have h_entropy_bound_8 : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ left_kernel_of_one_minus_eps.ne'
  have h_height_bound_8 : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← h_entropy_bound_8]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, h_entropy_bound_8, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc g_nonzero_tau).trans h_height_bound_8⟩
  have hMk : log_house M ≤ (coarse_degree_bound a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (coarse_degree_bound a N : ℝ) * (10 * μ * h) :=
      mul_le_mul hb_cast_k (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, h_mem_filter_snd, hkp, h_homogeneous_in_set⟩ := hC (10 * μ * h) (h_shift_le_out.trans h_choose_6) ![x, y, w, u1, primrec_snd_unpair] (density_x a N index_type_b_index_type_construction m0) (fun _ => 0)
    (fun _ => upper_degree_bound a N + 1) (fun i => τ * wt a N i) (fun _ => upper_degree_bound a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (log_house x) hμ1 (by linarith)
      · exact hsize a (log_house y) h_valuation_eq cross_term_matrix
      · refine hsize (1 / (2 * N)) (log_house w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (log_house u1) hμ1 (by linarith)
      · exact hsize 1 (log_house primrec_snd_unpair) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (h_coord_height.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans h_choose_6)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact h_mem_7⟩) omega1_relation ((norm_le_sup_norm M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, kernel_nonzero⟩ := hE a N l p hkp _ _ _ (hp p σ h_mem_filter_snd (lt_of_le_of_lt (h_k1_bound.trans k₄) hkp))
  simp only [commutation_map_ring_hom_holds a N _ _ σ index_type_b_index_type_construction m0] at h₃
  exact kernel_nonzero (h_homogeneous_in_set P (p_in_witt_vector_membership h₁ (mul_comm τ (upper_degree_bound a N : ℝ) ▸ D.norm_set_scaling g_nonzero_tau h₂) h₃))

theorem from_hypotheses_number_field_height_descent (hM : auxiliary_polynomial_system_height_bound_transcendence) (hE : witt_vector_main_hypothesis) : galois_prime_series_summability := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst boolean_component_weight
  obtain ⟨Y, hY⟩ : ∃ Y, Y = sum_of_coefficient_valuations G + Real.log (l + 1) + height_bound_constant_def F + average_log_norm_over_spectrum S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, b_le_approximation, h_polarization, h_l1_norm_height, hBN, h_alg_indep_basis, -, h_divisibility_5⟩ := auxiliary_quantity_lower_bounds ha hN le_rfl
  have hb_cast_k : lift_to_extended_index a N 1 ≤ (coarse_degree_bound a N : ℝ) := by unfold lift_to_extended_index; exact_mod_cast lower_bound_number_field_height_descent ha hN
  simp only [Nat.cast_one, mul_one] at b_le_approximation h_l1_norm_height
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_valuation_eq : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ sum_of_coefficient_valuations G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := field_lower_bound (F := F)
  have y₄ : 0 ≤ average_log_norm_over_spectrum S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨index_type_b_index_type_construction, j, s', h_approx_cond_2, d_is_integral, eval_bound_2, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, existence_special_eigenvector, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, primrec_snd_unpair, m0, hx, hx0, hw0, hm0, h_bezout, sum_x_coords, swap_flag, ad_invariant_top, transfer_property_between_fields, char_coeff_map_range, height_lower_bound_2⟩ :=
    rational_point_existence_number_field_height_descent (2 * N) F S (t + j) Y (by omega) hφ
      (fun v h_mem_set_2 => (Valuation.map_add _ _ _).trans (max_le (boolean_component_weight v h_mem_set_2) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := height_shift_bound_number_field_height_descent t hj
  have bounded_integral_power_and_root := fun Λ h₁ h₂ => root_of_derivative_height_bound resultant_coefficient_bound_holds_number_field_height_descent height_bound_polynomial_root_instance ha hN h_approx_cond_2 (Λ := Λ) h₁ h₂ d_is_integral.ne (t := t + j)
  have add_order_eq_n := fun Λ L h₁ => main_theorem_10 a N F index_type_b_index_type_construction s' (t + j) x w u1 primrec_snd_unpair m0 Λ L ha hN h_approx_cond_2 h₁ existence_special_eigenvector hx h_bezout
  have cone_satisfaction := fun z Λ L => good_reduction_at_v_number_field_height_descent a N 0 F index_type_b_index_type_construction m0 z Λ L h_approx_cond_2 d_is_integral eval_bound_2
  generalize diophantine_approximation_height_bounds.ht (t + j) = h at sum_x_coords swap_flag ad_invariant_top transfer_property_between_fields height_lower_bound_2 hsub bounded_integral_power_and_root
  generalize ((max a 1 : ℕ) : ℝ) = μ at h_divisibility_5 h_valuation_eq
  generalize lift_to_extended_index a N 1 = B at hlt hB0 b_le_approximation h_polarization h_l1_norm_height hBN h_alg_indep_basis hb_cast_k h_divisibility_5 homogeneous_poly_eval_bound_galois_valuation_analytic_structure cone_satisfaction add_order_eq_n bounded_integral_power_and_root
  have hB : 100 ≤ B := by linarith
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, h_iterate_g, h_iterate_le⟩ := real_parameter_inequalities_irreducibility_height_bounds hB h_r_bound_le_qy hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have h_shift_le_out : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have is_homogeneous_2 : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 b_le_approximation) (by linarith)).trans n₁
  have hbd' : bounded_by_m index_type_b_index_type_construction (B ^ 3 * Y) := fun i j =>
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h_y_lower_bound : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ h_iterate_g h_iterate_le is_homogeneous_2 hbd' h_y_lower_bound
  have one_le_lambda : 1 ≤ Λ := by linarith
  have hdisc : (poly_resultant (up index_type_b_index_type_construction) (derivative (up index_type_b_index_type_construction))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := bounded_integral_power_and_root Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right h_polarization (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at swap_flag
  have h_log_house_bound_16 : log_house x ≤ h + Λ := by linarith
  have h_log_house_bound_3 : 2 * N * log_house w ≤ h + Λ := by push_cast at is_homogeneous_2; linarith
  obtain ⟨y, cross_term_matrix, hρ⟩ := add_order_eq_n Λ (h + Λ) hbd' h_log_house_bound_16 h_log_house_bound_3 (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, omega1_relation, sM, hp⟩ := cone_satisfaction ![x, y, w, u1, primrec_snd_unpair] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) h_log_house_bound_16 h_log_house_bound_3 hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact main_contradiction_number_field_height_descent hE hC ha hN hB one_le_lambda n₃ n₄ h_shift_le_out h_alg_indep_basis hb_cast_k h_divisibility_5 h_valuation_eq h_log_house_bound_16 (by linarith) h_log_house_bound_3
    (by linarith) (by linarith) height_lower_bound_2
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 omega1_relation (by linarith) hp

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
