import Proofs.house_weight_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open flat_condition_d in
theorem flat_condition_d_holds : flat_condition_d := by
  intro _ h_4 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 norm_inv_two_i_complex_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  classical
  set L : ℝ := Real.log q with hessian_def
  have integral_valued_implies_bounded_denominator : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) integral_valued_implies_bounded_denominator
  have h_log_two_nonneg : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h_constants_bound : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have ik_le_jk_plus_lk : L ≤ i * L := by nlinarith
  have h_theta_bound_4 : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨h_deg_le_s, -, hM, hU, -⟩ := H.small
  obtain ⟨flat_section, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have h_bound_49 : H.U ≠ 0 := H.ne.2.1
  have is_homogeneous_2 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_k_le_cube : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have sq_le_cube : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_applied_3 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := is_homogeneous_2 f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h_cubic_bound : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have three_k_cubed_le_k_four : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_one_le_pow : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have residue_ring_hom : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_k_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_alg_map_nonzero : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have h_lam_le_k_sq : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast is_homogeneous_2 f
  have h_phi_eq_4 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set nat_equiv_unit_finsupp : ℕ := ⌈log_house H.U / L⌉₊ with nat_equiv_unit_def
  have h_log_house_bound_10 : log_house H.U ≤ nat_equiv_unit_finsupp * L := by
    have := Nat.le_ceil (log_house H.U / L)
    rwa [div_le_iff₀ hL] at this
  have unit_times_l_bound : (nat_equiv_unit_finsupp : ℝ) * L ≤ log_house H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (flat_condition_d.height_nonneg_number_field_approximation_and_witt_vectors_2 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with h_e0_def
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [h_e0_def]; push_cast; ring
  have h_siegel_exists : (0 : ℝ) ≤ c.θ := by linarith
  have spectrum_map_composition_2 : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left h_theta_bound_4 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have zmod_two_2 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right three_k_cubed_le_k_four h_siegel_exists; linarith
  have ext_2 : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_cubic_bound h_siegel_exists; linarith
  have coord_projection_conv : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right residue_ring_hom h_siegel_exists; linarith
  obtain ⟨m', one_le_exp_beta, h_norm_sq_2⟩ := h_4 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 h_bound_49) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with h_degree_bound_33
  have hS : log_house (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * approximation_constant F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := flat_condition_d.height_mul_le_add_height_bounds_and_polynomial_evaluation H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right h_phi_eq_4 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have h_house_bound_10 : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have log_house_bound_6 : ∀ f, log_house (β * H.y f) ≤ e0 * L := fun f => by have := h_norm_sq_2 f; linarith
  have h_finsupp_le_e0 : nat_equiv_unit_finsupp ≤ e0 := by
    have h : (nat_equiv_unit_finsupp : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨e_two_arg_function, B, h_result_21, h_poly_coeff_nonneg, hB⟩ := H.solve β
  have gauss_valuation_on_polynomials : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using gauss_valuation_on_polynomials
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with h_def_et
  have h_c_le_k_cubed : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (h_applied_3 f)]; push_cast; ring
  have h_ramification_tower : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [h_def_et]; push_cast [Nat.cast_sub h_c_le_k_cubed]; ring
  have h_lam_bound_3 : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_applied_3 f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have h_energy_bound : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_applied_3 f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 nat_equiv_unit_finsupp L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, e_two_arg_function]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![nat_equiv_unit_finsupp, i, e0 - nat_equiv_unit_finsupp, eT - nat_equiv_unit_finsupp]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - nat_equiv_unit_finsupp
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have embed_residue_class : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have index_pair_four_zero_successor : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have unit_divisor : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have vec_mul_matrix_col_expansion : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have h_y_eval : Y (.inr (.inl 3)) = e_two_arg_function := by rw [hY]; rfl
  have valuation_span_power_height_bound : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have q_one_identity_bound : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have case_b_with_r_or_x : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have int_mv_polynomial_eval : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have h_commutation_product_eq : e (.inr (.inl 0)) = nat_equiv_unit_finsupp := by rw [he]; rfl
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - nat_equiv_unit_finsupp := by rw [he]; rfl
  have h_inr_inl_eval : e (.inr (.inl 3)) = eT - nat_equiv_unit_finsupp := by rw [he]; rfl
  have eval_mv_poly_map : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have mv_polynomial_split_var_equiv : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - nat_equiv_unit_finsupp := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨embed_residue_class l, int_mv_polynomial_eval l⟩, index_pair_four_zero_successor, unit_divisor, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, fun f ψ => ⟨mv_polynomial_split_var_equiv f ψ, fun h => by rw [case_b_with_r_or_x, if_pos h]⟩, ?_, ?_⟩
  ·
    have coeff_mul_hull : c.θ ≤ i * L + L := by linarith only [norm_inv_two_i_complex_le_one]
    have h_unit_finsupp_le : nat_equiv_unit_finsupp ≤ eT := by rw [h_def_et]; exact h_finsupp_le_e0.trans (Nat.le_add_right _ _)
    have complexification_tensor_lift : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, h_log_two_nonneg]
    have cubic_lower_bound_2 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right h_one_le_pow hL.le
    have k_sq_mul_le : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right h_cubic_bound hL.le; linarith
    have h_three_kl_le : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left complexification_tensor_lift (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have h_nonneg_mul : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_mul_nonneg_2 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_nonneg_prod_8 : (0 : ℝ) ≤ nat_equiv_unit_finsupp * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_height_valuation : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have an_le_pdelta : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have p_bound : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_log_bound_4 : log_house (0 : 𝓞 F) = 0 := by unfold log_house; simp [house]
    have h_spec_flat : approximation_by_surjective_eval n (0 : 𝓞 F) := by simpa using flat_section 0
    have log_house_bound_16 : log_house H.U ≤ e0 * L := by linarith only [hU, zmod_two_2, coord_projection_conv, h_siegel_exists, h_house_bound_10]
    have h_theta_nonneg : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) h_siegel_exists
    have h_et_bound : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) h_nonneg_mul
      rw [h_ramification_tower, he0]; linarith only [h1, h_height_valuation, an_le_pdelta, hi1, zmod_two_2, coord_projection_conv, h_siegel_exists]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [embed_residue_class, int_mv_polynomial_eval]
      obtain ⟨-, hwk, hzf, h_eval_vanishes⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 h_nonneg_mul (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right h_k_le_k4 h_siegel_exists
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left coeff_mul_hull (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, coord_projection_conv, h_siegel_exists]
      · linarith only [h_eval_vanishes, h3, h4, h_three_kl_le, k_sq_mul_le, cubic_lower_bound_2, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [index_pair_four_zero_successor, h_commutation_product_eq]
        refine ⟨by rw [hU']; exact flat_section U', by linarith only [unit_times_l_bound, hU, ik_le_jk_plus_lk, hi1, zmod_two_2, coord_projection_conv, h_siegel_exists],
          by linarith only [h_log_house_bound_10, cubic_lower_bound_2, hL]⟩
      · rw [unit_divisor, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
        refine ⟨by rw [hM']; exact flat_section M', by linarith only [hi1, coord_projection_conv, h_siegel_exists], by linarith only [hM, coeff_mul_hull, cubic_lower_bound_2, hL]⟩
      · rw [vec_mul_matrix_col_expansion, em]
        have hN : log_house ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := weight_le_log_house_bound h2 h1
          rw [Real.log_pow, ← hessian_def] at this
          exact this
        have h_final_4 : log_house β ≤ e0 * L := by linarith
        have h_mem_nhds : log_house (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [h_degree_bound_33]; ring
          rw [this]
          exact weight_sub_additive h_mul_nonneg_2 h_final_4 hN
        have hm := height_mul_ineq (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - log_house H.U) H.place.1 h_bound_49 (by linarith only [log_house_bound_16, h_log_two_nonneg]) (by rw [sub_add_cancel]; exact h_mem_nhds)
        have preservation : ((e0 - nat_equiv_unit_finsupp : ℕ) : ℝ) = e0 - nat_equiv_unit_finsupp := Nat.cast_sub h_finsupp_le_e0
        refine ⟨by rw [mul_comm]; exact flat_section m', ?_, ?_⟩ <;> rw [preservation]
        · linarith only [he0, h_height_valuation, h_nonneg_prod_8, coord_projection_conv, h_siegel_exists]
        · linarith only [hm, unit_times_l_bound, h_constants_bound, hL2, cubic_lower_bound_2, hL]
      · rw [h_y_eval, h_inr_inl_eval]
        obtain ⟨h_witness_104, h_second_component_21⟩ := h_poly_coeff_nonneg
        have hsum : e_two_arg_function * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, h_result_21]; ring
        have corollary_Q : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg h_mul_nonneg_2 (mul_nonneg (by positivity) h_siegel_exists)
        have log_height_bound : ∀ f ∈ (Finset.univ : Finset Φ),
            log_house (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (h_lam_le_k_sq f) h_siegel_exists
          refine weight_sub_additive corollary_Q ?_ ?_
          · have t1 := flat_condition_d.height_mul_le_add_height_bounds_and_polynomial_evaluation H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := flat_condition_d.height_mul_le_add_height_bounds_and_polynomial_evaluation (β * H.y f) (aeval c.z (c.Λ f))
            have bound_on_bind_one_pow_lie_lattice_entry_bounds := log_house_bound_6 f
            linarith only [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, hl, hlt, hM]
          · have t1 := flat_condition_d.height_mul_le_add_height_bounds_and_polynomial_evaluation (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, log_house_bound_16]
        have h_height_sum_2 := height_sum_le_log_bound Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) corollary_Q) log_height_bound
        rw [← hsum, Finset.card_univ] at h_height_sum_2
        have log_smooth : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, h_phi_eq_4]
        have h_log_nonneg_22 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := height_mul_ineq (x := e_two_arg_function) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - log_house H.U)
          H.place.1 h_bound_49 (by linarith only [h_log_nonneg_22, h_log_two_nonneg, log_house_bound_16, h_theta_nonneg]) (by linarith only [h_height_sum_2])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left coeff_mul_hull (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) h_nonneg_mul
        have h_case : ((eT - nat_equiv_unit_finsupp : ℕ) : ℝ) = eT - nat_equiv_unit_finsupp := Nat.cast_sub h_unit_finsupp_le
        refine ⟨by rw [h_second_component_21]; exact flat_section _, ?_, ?_⟩ <;> rw [h_case]
        · linarith only [h_et_bound, h_nonneg_prod_8, coord_projection_conv, h_siegel_exists]
        · linarith only [hA, h_ramification_tower, unit_times_l_bound, hP1, hP2, log_smooth, hKL, h_constants_bound, hL2, h_three_kl_le, k_sq_mul_le, cubic_lower_bound_2, hL, h_log_two_nonneg]
    ·
      rw [valuation_span_power_height_bound, eval_mv_poly_map]
      obtain ⟨y'', h_destructured_2⟩ := hy' f
      have hGf := hG f
      have coeff_zero_ne : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_nonneg_mul
      have h_unipotent_radical_subgroup : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have h_eisenstein_data : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_nonneg_mul
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_nonneg_mul
        rw [hGf]; linarith only [an_le_pdelta, h_eisenstein_data, hli]
      refine ⟨by rw [h_destructured_2, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact flat_section _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_unipotent_radical_subgroup, h_height_valuation, he0, zmod_two_2, coord_projection_conv, h_siegel_exists]
      · have h_beta_first := log_house_bound_6 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_beta_first, coeff_zero_ne, cubic_lower_bound_2, hL]
    ·
      rw [q_one_identity_bound, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have h_degree_bound_12 := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_energy_bound f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have reduction_coordinate_height_dichotomy : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact flat_section _, ?_, ?_⟩
      · linarith only [h5, h_et_bound, coord_projection_conv, h_siegel_exists]
      · linarith only [h_degree_bound_12, reduction_coordinate_height_dichotomy, hU, h_house_bound_10, zmod_two_2, coord_projection_conv, h_siegel_exists, cubic_lower_bound_2, hL]
    ·
      rw [case_b_with_r_or_x, mv_polynomial_split_var_equiv]
      have exists_orthogonal_nilpotent_element : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (h_applied_3 f), Nat.sub_sub]; ring
      have valuation_compat_4 : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := h_lam_le_k_sq f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, h_alg_map_nonzero, hK2, h_cubic_bound]
      have spectrum_map_comp : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at exists_orthogonal_nilpotent_element ⊢; linarith only [t1, t2, exists_orthogonal_nilpotent_element]
      have bound_monotone_exponent : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul spectrum_map_comp hi1 h_nonneg_mul (by positivity)
      have mul_nonneg_result := mul_nonneg valuation_compat_4 h_nonneg_mul
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_mu_bound_2 : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have log_height_bound := H.term f ψ h
        obtain ⟨y'', h_destructured_2⟩ := hy' f
        have h_mult_ideal_power : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left h_mu_bound_2]
        rw [h_mult_ideal_power] at hcast valuation_compat_4 spectrum_map_comp bound_monotone_exponent mul_nonneg_result
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left coeff_mul_hull valuation_compat_4
          have t2 := mul_le_mul_of_nonneg_right spectrum_map_comp hL.le
          linarith only [t1, t2]
        refine ⟨by rw [h_destructured_2, mul_assoc]; exact flat_section _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [bound_monotone_exponent, zmod_two_2, ext_2, coord_projection_conv, h_siegel_exists]
        · linarith only [log_height_bound, hP, k_sq_mul_le, cubic_lower_bound_2, hL]
      · refine ⟨h_spec_flat, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [bound_monotone_exponent, zmod_two_2, ext_2, coord_projection_conv, h_siegel_exists]
        · rw [h_log_bound_4]; linarith only [mul_nonneg_result, cubic_lower_bound_2, hL]
    ·
      rw [vA, eA]
      have exists_orthogonal_nilpotent_element : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : nat_equiv_unit_finsupp ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (h_finsupp_le_e0.trans (h_energy_bound f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - nat_equiv_unit_finsupp : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - nat_equiv_unit_finsupp * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_energy_bound f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at exists_orthogonal_nilpotent_element ⊢; exact mul_le_mul exists_orthogonal_nilpotent_element hi1 h_nonneg_mul (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_nonneg_mul
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have reduction_coordinate_height_dichotomy : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_mu_bound_2 : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have h_divisibility_5 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : log_house (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + log_house H.U := by
          rw [h_divisibility_5]
          have t1 := flat_condition_d.height_mul_le_add_height_bounds_and_polynomial_evaluation (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have bound_on_bind_one_pow_lie_lattice_entry_bounds := hμ.2
          linarith only [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right h_mu_bound_2 h_siegel_exists
        have hA := height_mul_ineq H.place.1 h_bound_49 (add_nonneg h_siegel_exists (mul_nonneg (Nat.cast_nonneg _) h_siegel_exists)) hl
        refine ⟨flat_section _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_nonneg_prod_8, h_et_bound, zmod_two_2, ext_2, coord_projection_conv, h_siegel_exists]
        · linarith only [hA, reduction_coordinate_height_dichotomy, h4, unit_times_l_bound, hU, h_house_bound_10, hmt, zmod_two_2, ext_2, coord_projection_conv, h_siegel_exists, h_constants_bound, hL2, cubic_lower_bound_2, hL]
      · refine ⟨h_spec_flat, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_nonneg_prod_8, h_et_bound, zmod_two_2, ext_2, coord_projection_conv, h_siegel_exists]
        · rw [h_log_bound_4]; linarith only [reduction_coordinate_height_dichotomy, h4, unit_times_l_bound, hU, h_house_bound_10, zmod_two_2, coord_projection_conv, h_siegel_exists, cubic_lower_bound_2, hL]
  ·
    have zero_character_bounded_denominator : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have smul_zero_is_zero : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, embed_residue_class, int_mv_polynomial_eval]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => aeval_divide_homogeneous _ _ _ _ _ (c.lead f).1.2.2.1
    have h_unit_finsupp_le : nat_equiv_unit_finsupp ≤ eT := by rw [h_def_et]; exact h_finsupp_le_e0.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [flat_system_polynomials]
      rw [aeval_rename, smul_zero_is_zero, aeval_divide_homogeneous c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [flat_system_polynomials, map_sub, map_mul, map_sum, aeval_X, aeval_rename, smul_zero_is_zero, hΛ]
      simp only [unit_divisor, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, valuation_span_power_height_bound, eval_mv_poly_map, h_y_eval, h_inr_inl_eval, index_pair_four_zero_successor, h_commutation_product_eq, q_one_identity_bound, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := h_applied_3 f; omega
        rw [h_def_et, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [power_fraction_product_rule _ _ rfl, power_fraction_product_rule _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [power_fraction_product_rule _ _ (Nat.sub_add_cancel (h_lam_bound_3 f))]; push_cast; ring
      have bound_on_bind_one_pow_lie_lattice_entry_bounds : (e_two_arg_function : F) / (q : F) ^ (eT - nat_equiv_unit_finsupp) * ((H.U : F) / (q : F) ^ nat_equiv_unit_finsupp) = ((e_two_arg_function * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [power_fraction_product_rule _ _ (Nat.sub_add_cancel h_unit_finsupp_le)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - e_two_arg_function * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, h_result_21]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [flat_system_polynomials, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_mu_bound_2 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, smul_zero_is_zero,
          aeval_divide_homogeneous c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [vec_mul_matrix_col_expansion, em, index_pair_four_zero_successor, h_commutation_product_eq, case_b_with_r_or_x, mv_polynomial_split_var_equiv, valuation_span_power_height_bound, eval_mv_poly_map, if_pos h, min_eq_left h_mu_bound_2]
        have term_zfbmin : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [power_fraction_product_rule _ _ (Nat.sub_add_cancel h_finsupp_le_e0), power_fraction_product_rule _ _ term_zfbmin, pow_add]
        rw [h_degree_bound_33]
        field_simp
        push_cast
        ring
      · simp only [flat_system_polynomials, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [flat_system_polynomials, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_mu_bound_2 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, smul_zero_is_zero, aeval_divide_homogeneous c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [q_one_identity_bound, eB, vA, eA, if_pos h, index_pair_four_zero_successor, h_commutation_product_eq, min_eq_left h_mu_bound_2]
        have hle : nat_equiv_unit_finsupp ≤ eT - c.lam f * i + c.mu f ψ * i := (h_finsupp_le_e0.trans (h_energy_bound f)).trans (Nat.le_add_right _ _)
        rw [power_fraction_product_rule _ _ rfl, power_fraction_product_rule _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [flat_system_polynomials, if_neg h, map_zero]

end bounded_height_framework.Flat
