module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_growth_bound
public import Proofs.iterate_bound_computability
public import Proofs.height_power_approximation
import all Proofs.height_power_approximation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}

private theorem reduced_family_structure.nonempty_local_solution_from_pivot (V : reduced_family_structure hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (h_c0_nonneg : 0 ≤ C₀) (hC₀ : V.lift_to_QD ≤ C₀) (h_ratio_bound_5 : 0 ≤ c')
    (h_matrix_identity_2 : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.ev_join_meet_defect * x) → s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q ≤ Real.exp (c' * x))
    (c_one_ne_zero : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial + (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) * (2 * V.ev_join_meet_defect + d) ≤ c₁)
    (o : Ω) (pivot : Fin (fiber_dim_formula s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩)
    (h_vanishing_graded : Real.exp (δ * V.J o) ≤ V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
  have left_kernel_of_one_minus_eps : 1 ≤ V.J o := V.lam_ge_1 o
  have witness_not_subset : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).size_L_at_least_one
  have is_homogeneous_3 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.sieve_lambda_positive o i)]
    have h1 := V.log_lam_le_T o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.lift_to_QD * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, integral_valued_implies_bounded_denominator, h_integral_valued, integral_valued_denominator, term_wifugv, last_cond⟩ :=
    hT.combined_exp_bound.1 4 (V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_vanishing_graded
  have h_coeff_bounded := last_cond C₀ h_c0_nonneg
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast integral_valued_implies_bounded_denominator
  norm_num at h_integral_valued integral_valued_denominator term_wifugv
  choose t height_of_finite_family_nonneg h_approx_bound_7 htv using fun i => exists_number_field_element_approximation (F := (V.X o).F) (V.sieve_lambda_positive o i)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ V.ev_join_meet_defect * ((discr (V.X o).F).natAbs : ℝ) ^ V.ev_join_meet_defect := by positivity
  have h_log_eq := log_le_of_le_exp h_log_height_nonneg_2 (by positivity) (V.discriminant_exp_bound_linear_recurrence_and_polynomial_bounds o)
  obtain ⟨U, h_bound_42, h_choose_2, pivot_bound⟩ := (V.C o).exists_uniform_pivot_bound (V.admissible o) hT (V.reduced o)
  choose h_witness_12 w_choose using pivot_bound
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_choose_2.trans ?_
    calc Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial + (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) *
          (Real.log (V.ev_join_meet_defect * ((discr (V.X o).F).natAbs : ℝ) ^ V.ev_join_meet_defect) + d * (V.X o).size)
        ≤ Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial * (V.X o).size + (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) *
          ((2 * V.ev_join_meet_defect + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_u_le_exp : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_bound_42)]
    exact hUc
  have h_infinite_place_exists : ∀ v : InfinitePlace (V.X o).F, ∃ T : configuration_data s, (V.C o).infinite_place_condition (V.f o) T
      (T.loc_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_val_pos : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).existence_of_element_with_bounded_valuation hT (V.reduced o) height_of_finite_family_nonneg (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.sieve_lambda_positive o _) ?_
    · rw [inv_pow, map_inv₀, h_val_pos, inv_mul_le_iff₀ (pow_pos zero_character_bounded_denominator _), mul_one]
      exact (is_homogeneous_3 i).trans h_coeff_bounded
    · rw [map_mul, h_val_pos, v.map_natCast]
      have hd := h_matrix_identity_2 _ _ h_log_height_nonneg_2 hs (V.discriminant_exp_bound_linear_recurrence_and_polynomial_bounds o)
      have hp := V.sieve_lambda_positive o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact exp_six_ge_256.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds (V.ev_join_meet_defect * ((discr (V.X o).F).natAbs : ℝ) ^ V.ev_join_meet_defect)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose unit_product_implies_val_condition h_val_condition using h_infinite_place_exists
  refine ⟨{
      q := q
      U := U
      t := t
      spectrum_to_set := h_witness_12
      place_to_set := unit_product_implies_val_condition
      q_pos := integral_valued_implies_bounded_denominator
      u_pos_2 := h_bound_42
      single_one_ne_zero := height_of_finite_family_nonneg
      log_denominator_bound := ?_
      log_numerator_bound_linear_recurrence_and_polynomial_bounds := ?_
      h_height_bound_30 := fun i => ?_
      log_q_lower_bound := ?_
      z24_over_m12D2k_bound := fun v a => ?_
      finite_place_cond := fun l => w_choose l _ _ _ _
      infinite_place_cond := h_val_condition }⟩
  · have z_sub_x_ne_zero : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩ := integral_valued_denominator
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul exp_six_ge_256 (is_homogeneous_3 _)
            (V.sieve_lambda_positive o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos zero_character_bounded_denominator 8) z_sub_x_ne_zero
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.log_lam_le_T o i
    have h3 : V.lift_to_QD * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_approx_bound_7 i
    nlinarith
  · linarith
  · have boolean_component_weight := (htv ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos zero_character_bounded_denominator _)]
    linarith [hmax a]

theorem reduced_family_structure.model_bounded.exists_nonempty_lam_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Ω} (hV : V.model_bounded b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ iterated_99_composition^[5] G b ∧ c ≤ iterated_99_composition^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.degree_param_map_ring_hom_group * s.β.d
  have hs0 : s.model_bounded (G^[0] b) := hs
  have hs1 : s.model_bounded (G^[1] b) := hs.mono (hG.le_iterate_self 1 b)
  have hn : n ≤ G^[4] b := hG.dual_scalar_mul_le (hG.up (hs0.model.degree_param_bound hG) (by norm_num)) (hG.weight_dominate 3 hs.branch.degree)
  have hL : 2 * V.ev_join_meet_defect ≤ G^[1] b := by
    rw [two_mul]
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.weight_dominate 0 hV.ev_join_meet_defect) (hG.weight_dominate 0 hV.ev_join_meet_defect)
  have b_norm_bound : 3 * b ≤ G^[5] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := 2) (by norm_num)) (hG.weight_dominate 4 le_rfl)
  have h_factorial_bound_2 : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (hG.factorial_le_iterate_succ_iterate_growth_coefficient hn) (by norm_num)) (hG.dual_scalar_mul_le (hG.up hn (by norm_num)) b_norm_bound)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.ev_join_meet_defect + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.ev_join_meet_defect : ℝ) ≤ b := by exact_mod_cast hV.ev_join_meet_defect
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.ev_join_meet_defect : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have z_sub_x_ne_zero : 8 * b * m ≤ G^[5] b :=
      hG.dual_scalar_mul_le (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := 1) (by norm_num)) (hG.weight_dominate 3 le_rfl)) (hG.weight_dominate 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 z_sub_x_ne_zero)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.weight_dominate 41 le_rfl) (hG.up h_factorial_bound_2 (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.iterate_bound_1000 (i := 41) (by norm_num))
  have h_level_relation_2 : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ iterated_99_composition^[5] G b := fun hi hx =>
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    h_level_relation_2 (by norm_num) (hG.ceil_lam_upper_bound hA), h_level_relation_2 (by norm_num) hc, fun o pivot hmax h_vanishing_graded => ?_⟩
  have h := V.nonempty_local_solution_from_pivot (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.lift_to_QD
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.exp_bound_via_iterate hG (c := 2 * V.ev_join_meet_defect) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax h_vanishing_graded
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
