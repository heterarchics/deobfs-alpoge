module
public import Proofs.height_bound_characteristics
public import Proofs.bounded_approx_seq
public import Proofs.positive_scaling_existence
public import Proofs.iterate_growth_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Γ : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {ψ φ : Type}

theorem global_covering_structure.extended_spectrum_data.pivot_j_bound [Finite ψ] [Finite φ] (hΓ : height_bound_auxiliary Γ) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds)
    (hb : s.model_bounded b) (hd : d ≤ b) {V : reduced_family_structure hT s d Unit} (hV : V.model_bounded b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : extended_structure_with_pivot s ψ φ} (hc : c.model_bounded b)
    (hp : c.power = s.four_sigma_squared) (hl : ∀ i, c.lines i = global_covering_structure.lift_index_set_to_sum (c.pivot_target_set i))
    (F : (V.C ()).extended_spectrum_data c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((iterated_99_composition^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := iterated_99_composition^[7] Γ with h_height_def_2
  have hG : good_function_structure_probabilistic_independence_bounds Γ := hΓ.1
  have hH : good_function_structure_probabilistic_independence_bounds H := hG.iterate_f_omega_is_fast_growing 7
  set b' := H^[5] b with h_b_prime_def
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.existence_of_bounded_approximation_sequence hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨h_analytic_at_6, h_matrix_def, hbase, h_lift_preserves_pair, h_remainder_22⟩ := ht ()
  have left_kernel_of_one_minus_eps := V.lam_ge_1 ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have h_bound_cj : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.support_size_decreases hB h_bound_cj
  obtain ⟨aeval_gen_zero, h_cardinality_bound_2, h_nonzero_conductor⟩ := h_matrix_def.support_size_decreases hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have reduction_coordinate_height_dichotomy : iterated_99_composition^[6] Γ b ≤ H b := hG.iterate_f_omega_monotone 6 1 b
  have bound_monotone_exponent : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have h_place_height_2 : b ≤ b' := hH.weight_dominate (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.genus_2
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.dual_scalar_mul_le (hH.dual_scalar_mul_le (hH.iterate_bound_1000 (i := 1) (by norm_num))
      (hH.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hH.dual_scalar_mul_le (hH.iterate_bound_1000 (i := 0) (by norm_num)) (hH.weight_dominate 2 hg)))) (hH.weight_dominate 4 hmb)
  have h_coe_eq_j : iterated_99_composition^[3] Γ b' ≤ H^[6] b := hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (l := 7) (by norm_num) le_rfl
  have hA : H b * iterated_99_composition^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.dual_scalar_mul_le (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) h_coe_eq_j) (by norm_num)
  have h_iterated_bound_4 : iterated_99_composition^[3] Γ b' ≤ H^[100] b := hH.up h_coe_eq_j (by norm_num)
  have hSB : s.height_bound_expression_linear_recurrence_and_polynomial_bounds ≤ (H b : ℕ) :=
    (graph_data_with_weight_condition.model_bounded.iterate_bound_by_40 hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← h_height_def_2] at aeval_gen_zero h_cardinality_bound_2 h_nonzero_conductor
  clear_value b' H
  by_contra hlt
  have h_det_norm_lower_bound : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).size_L_at_least_one
  have hpos : (0 : ℝ) < (iterated_99_composition^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.iterate_f_omega_is_fast_growing 3).lower_tail_sup b').trans_le' (Nat.zero_le _)
  have h_coeff_bounded_2 : ((H b : ℕ) : ℝ) * (iterated_99_composition^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have h_iterated_le_iterated : ((iterated_99_composition^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast h_iterated_bound_4
  have hD : (V.X ()).size ≤ V.J () / (iterated_99_composition^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (iterated_99_composition^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h_iterated_le_iterated (by linarith)
      _ ≤ V.J () := h_det_norm_lower_bound
  have h_second_component_15 : ((H b : ℕ) : ℝ) ≤ V.J () / (iterated_99_composition^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact h_coeff_bounded_2.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans h_det_norm_lower_bound)
  have h_formally_smooth := full_data_linear_recurrence_and_polynomial_bounds.height_bound_two_characteristics hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans h_place_height_2) left_kernel_of_one_minus_eps
    (hb.mono h_place_height_2) (hψ.trans h_place_height_2) (hφ.trans h_place_height_2) (hc.mono h_place_height_2) h_analytic_at_6
    ⟨hbase.mono (bound_monotone_exponent reduction_coordinate_height_dichotomy), aeval_gen_zero.mono (bound_monotone_exponent le_rfl), fun p => (h_lift_preserves_pair p).mono (bound_monotone_exponent reduction_coordinate_height_dichotomy),
      fun _ _ _ => trivial_size_le_n _, fun _ _ _ => trivial_size_le_n _⟩
    (by rintro (p | f) z hz
        · exact bound_monotone_exponent (reduction_coordinate_height_dichotomy.trans' (h_remainder_22 p z hz))
        · exact bound_monotone_exponent (h_cardinality_bound_2 f z hz))
    (fun f => bound_monotone_exponent (h_nonzero_conductor f))
    (fun v => .inr (F.phi_map v)) (fun w => F.spectrum_decomp w.maximalIdeal)
    ((V.X ()).degree_le_size.trans hD)
    (fun w z hz => by
      have := h_matrix_def.finite_place_bounded_by_one_absolute_value_bounds_4 F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (h_matrix_def.infinite_place_bounded F hl (V.reduced ()) v z hz).trans
      (hSB.trans (h_second_component_15.trans (by linarith [Real.add_one_le_exp (V.J () / (iterated_99_composition^[3] Γ b' : ℕ))]))))
  rw [h_matrix_def.regulator_log_identity F] at h_formally_smooth
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have h_equivariant : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have cl_plus_aj_bound := F.power_param
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := cl_plus_aj_bound.trans' (div_nonneg hB (by positivity))
  have h_det_product_inverse : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h_equivariant
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((cl_plus_aj_bound.trans (le_mul_of_one_le_left hL moller_column_decomposition)).trans_lt (h_formally_smooth.trans_le h_det_product_inverse))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
