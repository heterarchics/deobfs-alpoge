module
public import Proofs.pivot_valuation_bound
public import Proofs.exp_growth_valuation
import Proofs.conductor_discriminant_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem height_power_rule {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [ht_pow]
  · rw [zpow_negSucc, height_inv_eq_height_bound_algebraic_independence, ht_pow]
    simp [Int.natAbs_negSucc]

private theorem exists_power_of_two_approximation {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos linear_le_tower, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem exists_number_field_element_approximation {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, e2_intertwining, h_ratio_bound_2⟩ := exists_power_of_two_approximation hx
  have frame_derivative_formula : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(frame_derivative_formula v).symm ▸ he1, (frame_derivative_formula v).symm ▸ e2_intertwining⟩⟩
  rw [height_power_rule]
  refine le_trans ?_ h_ratio_bound_2
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast height_nat_le_n_height_bound_transcendence (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

theorem reduced_family_structure.discriminant_exp_bound_linear_recurrence_and_polynomial_bounds (V : reduced_family_structure hT s d Ω) (o : Ω) :
    V.lift_scale_factor * ((discr (V.X o).F).natAbs : ℝ) ^ V.lift_scale_factor ≤ Real.exp (2 * V.lift_scale_factor * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).size_L_at_least_one
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := conductor_lower_bound_discriminant _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have h_obtain_mid : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.lift_scale_factor : ℝ) ≤ Real.exp (V.lift_scale_factor * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.lift_scale_factor : (0 : ℝ) ≤ V.lift_scale_factor)]
  calc (V.lift_scale_factor : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.lift_scale_factor
      ≤ Real.exp (V.lift_scale_factor * (V.X o).size) * Real.exp (V.X o).size ^ V.lift_scale_factor :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le h_obtain_mid _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.lift_scale_factor * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem log_le_of_le_exp {Q a : ℝ} (h_log_height_nonneg_2 : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases h_log_height_nonneg_2.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem exp_six_ge_256 : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem reduced_family_structure.exists_nonempty_lam_bound (V : reduced_family_structure hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o) := by
  obtain ⟨C₀, h_c0_nonneg, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.lift_to_QD ≤ C₀ := ⟨max V.lift_to_QD 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', h_ratio_bound_7, h_matrix_identity_2⟩ := s.exp_bound_from_growth_bound (2 * V.lift_scale_factor)
  obtain ⟨c₁, c_one_ne_zero, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial + (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) * (2 * V.lift_scale_factor + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax h_vanishing_graded => ?_⟩
  have left_kernel_of_one_minus_eps : 1 ≤ V.J o := V.lam_ge_1 o
  have witness_not_subset : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).size_L_at_least_one
  have is_homogeneous_2 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.lam_pos_parameter_bounds_inequalities o i)]
    have h1 := V.log_lam_le_T o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.lift_to_QD * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, integral_valued_implies_bounded_denominator, h_integral_valued, integral_valued_denominator, term_zrjszb, last_cond⟩ :=
    hT.combined_exp_bound.1 4 (V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_vanishing_graded
  have h_coeff_bounded := last_cond C₀ h_c0_nonneg
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast integral_valued_implies_bounded_denominator
  norm_num at h_integral_valued integral_valued_denominator term_zrjszb
  choose t height_of_finite_family_nonneg h_approx_bound_8 htv using fun i => exists_number_field_element_approximation (F := (V.X o).F) (V.lam_pos_parameter_bounds_inequalities o i)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ V.lift_scale_factor * ((discr (V.X o).F).natAbs : ℝ) ^ V.lift_scale_factor := by positivity
  have h_log_eq := log_le_of_le_exp h_log_height_nonneg_2 (by positivity) (V.discriminant_exp_bound_linear_recurrence_and_polynomial_bounds o)
  obtain ⟨U, h_bound_49, h_choose_3, pivot_bound⟩ := (V.C o).exists_uniform_pivot_bound (V.admissible o) hT (V.reduced o)
  choose h_witness_19 w_choose using pivot_bound
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_choose_3.trans ?_
    calc Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial + (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) *
          (Real.log (V.lift_scale_factor * ((discr (V.X o).F).natAbs : ℝ) ^ V.lift_scale_factor) + d * (V.X o).size)
        ≤ Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial * (V.X o).size + (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) *
          ((2 * V.lift_scale_factor + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_u_le_exp : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_bound_49)]
    exact hUc
  have h_infinite_place_exists : ∀ v : InfinitePlace (V.X o).F, ∃ T : configuration_data s, (V.C o).infinite_place_condition (V.f o) T
      (T.loc_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_val_pos : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).existence_of_element_with_bounded_valuation hT (V.reduced o) height_of_finite_family_nonneg (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.lam_pos_parameter_bounds_inequalities o _) ?_
    · rw [inv_pow, map_inv₀, h_val_pos, inv_mul_le_iff₀ (pow_pos zero_character_bounded_denominator _), mul_one]
      exact (is_homogeneous_2 i).trans h_coeff_bounded
    · rw [map_mul, h_val_pos, v.map_natCast]
      have hd := h_matrix_identity_2 _ _ h_log_height_nonneg_2 hs (V.discriminant_exp_bound_linear_recurrence_and_polynomial_bounds o)
      have hp := V.lam_pos_parameter_bounds_inequalities o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact exp_six_ge_256.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.diophantine_bound_lattice_transfer (V.lift_scale_factor * ((discr (V.X o).F).natAbs : ℝ) ^ V.lift_scale_factor)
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
      spectrum_to_set := h_witness_19
      place_to_set := unit_product_implies_val_condition
      q_pos := integral_valued_implies_bounded_denominator
      u_pos_2 := h_bound_49
      single_one_ne_zero := height_of_finite_family_nonneg
      log_denominator_bound := ?_
      log_numerator_bound_linear_recurrence_and_polynomial_bounds := ?_
      h_height_bound_31 := fun i => ?_
      log_q_lower_bound := ?_
      z24_over_m12D2k_bound := fun v a => ?_
      finite_place_cond := fun l => w_choose l _ _ _ _
      infinite_place_cond := h_val_condition }⟩
  · have z_sub_x_ne_zero : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩ := integral_valued_denominator
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul exp_six_ge_256 (is_homogeneous_2 _)
            (V.lam_pos_parameter_bounds_inequalities o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos zero_character_bounded_denominator 8) z_sub_x_ne_zero
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.log_lam_le_T o i
    have h3 : V.lift_to_QD * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_approx_bound_8 i
    nlinarith
  · linarith
  · have frame_derivative_formula := (htv ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos zero_character_bounded_denominator _)]
    linarith [hmax a]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
