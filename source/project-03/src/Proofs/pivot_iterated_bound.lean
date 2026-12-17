module
public import Proofs.height_bound_characteristics
public import Proofs.pivot_divisor_existence
public import Proofs.matrix_inverse_size_bound
public import Proofs.infinite_place_valuation_bound
public import Proofs.cardinality_pivot_bounds
public import Proofs.exponential_hessian_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Γ : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ}

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.pivot_j_bound (hΓ : height_bound_auxiliary Γ) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (hb : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Unit} (hV : V.model_bounded b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((iterated_99_composition^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : good_function_structure_probabilistic_independence_bounds Γ := hΓ.1
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[7] Γ) := hG.iterate_f_omega_is_fast_growing 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.opaque_pivot_divisor_existence hG hs hb (fun _ : Unit => h) (Λ := h.pair_from_finset)
    (fun _ => rfl)
  obtain ⟨h_analytic_at_6, hdesc, hbase⟩ := hD ()
  obtain ⟨aeval_gen_zero, fiber_sign_card_bound, h_nonzero_conductor⟩ := hdesc.support_size_decreases hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.infinite_place_exp_bound_linear_recurrence_and_polynomial_bounds s c
  have h_phi_in_intermediate_field : ∀ l, h.spectrum_to_set l ∈ h.pair_from_finset := fun l => Or.inl ⟨l, rfl⟩
  have h_mem_iff_mul_eq_zero : ∀ v, h.place_to_set v ∈ h.pair_from_finset := fun v => Or.inr ⟨v, rfl⟩
  have h7 : iterated_99_composition^[7] Γ b ≤ (iterated_99_composition^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ iterated_99_composition^[k] Γ b → x ≤ (iterated_99_composition^[7] Γ)^[3] b :=
    fun hk hx => (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 hx hk).trans h7
  have hbb' : b ≤ (iterated_99_composition^[7] Γ)^[3] b := hH.le_iterate_self 3 b
  have entropy_subadditive : 8 * m ≤ (iterated_99_composition^[7] Γ)^[3] b := hH.dual_scalar_mul_le (show 8 ≤ (iterated_99_composition^[7] Γ)^[2] b from hH.iterate_bound_1000 (by norm_num)) (hH.weight_dominate 2 hmb)
  have h3 : iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) ≤ (iterated_99_composition^[7] Γ)^[4] b := hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (by norm_num) le_rfl
  have h5 : iterated_99_composition^[5] Γ b ≤ (iterated_99_composition^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 5) (i := 0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have h_approx_const_eq : iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) ≤ (iterated_99_composition^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have b_ge_three : ((iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((iterated_99_composition^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 h_approx_const_eq
  have iterated_comp_ineq : ((iterated_99_composition^[5] Γ b : ℕ) : ℝ) * (iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) : ℕ) ≤ ((iterated_99_composition^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.dual_scalar_mul_le h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).size_L_at_least_one
  have h_one_le_pow : (0 : ℝ) < iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.iterate_f_omega_is_fast_growing 3).lower_tail_sup _)
  have hSK : (V.X ()).size * (iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left b_ge_three hS).trans ((mul_comm _ _).le.trans hlt)
  have h_iterated_bound : (iterated_99_composition^[5] Γ b : ℕ) * (V.X ()).size * (iterated_99_composition^[3] Γ ((iterated_99_composition^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right iterated_comp_ineq hS).trans hlt
  have hlt' := cell_solution_data.height_bound_two_characteristics hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.lam_ge_1 ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (configuration_data.plus_two_bounded_by_l hG hb _))
    ((configuration_data.pivot_element_satisfies_bound hG hb h.pair_from_finset hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) h_analytic_at_6
    ⟨hbase.mono (hj (by norm_num) le_rfl), aeval_gen_zero.mono h7, fun _ _ => trivial_size_le_n _, fun _ _ => trivial_size_le_n _⟩
    (fun f z hz => (fiber_sign_card_bound f z hz).trans h7) (fun f => (h_nonzero_conductor f).trans h7)
    (fun v => ⟨_, h_mem_iff_mul_eq_zero v⟩) (fun w => ⟨_, h_phi_in_intermediate_field w.maximalIdeal⟩)
    ((geometric_setup_linear_recurrence_and_polynomial_bounds.degree_le_size _).trans ((le_div_iff₀ h_one_le_pow).2 hSK))
    (fun w z hz => by
      have := (hdesc.fiber_finite_v2 (h_phi_in_intermediate_field w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.infinite_place_valuation_bound_linear_recurrence_and_polynomial_bounds hG hb hc (h_mem_iff_mul_eq_zero v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ h_one_le_pow).2 h_iterated_bound)))
  have hU := h.u_pos_2
  have hq := h.q_pos
  rw [place_sum_log_formula hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.fiber_finite_v2 (h_phi_in_intermediate_field w.maximalIdeal)).2) (fun v => (hc' hdesc (h_mem_iff_mul_eq_zero v)).2)] at hlt'
  have nonvanishing_log_representation : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [nonvanishing_log_representation] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have h_iterated_bound_6 : (8 * m : ℝ) ≤ (iterated_99_composition^[7] Γ)^[3] b := by exact_mod_cast entropy_subadditive
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have h_det_product_inverse : V.J () / ((iterated_99_composition^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((iterated_99_composition^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.lam_ge_1 ()]) (by linarith) h_iterated_bound_6
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((iterated_99_composition^[7] Γ)^[3] b : ℕ) = B at hlt' h_det_product_inverse
  linarith only [hlt', h_det_product_inverse, mul_le_mul_of_nonneg_right hfr hlq, h.log_q_lower_bound]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
