module
public import Proofs.galois_sieve_inequality_2
public import Proofs.sieve_weight_transfer
public import Proofs.projection_module_properties
public import Proofs.bump_function_approximation
public import Proofs.additive_combinatorics_sieve_11

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.monotone_bounds_field_galois_approximation_3 {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rational_in_zmultiples_implies_zero, hfe.trans he, hf⟩

set_option maxHeartbeats 800000 in
theorem main_galois_existence (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_field_major_prop L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure η l a : ℝ) (Y b q : ℕ) [NeZero b] [NeZero q],
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 100 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → Real.log G ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ AuxiliaryDataStructure → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.bounded_support_step (a ^ c) (Real.exp AuxiliaryDataStructure) → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure →
    w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * AuxiliaryDataStructure ^ c) (AuxiliaryDataStructure ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := sieve_weight_transfer L (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := main_inevitable_flavours L (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω β S G AuxiliaryDataStructure η l a Y b q _ _ hreg supported_by_k_3 hL h_finrank_le_s gamma_reduced_eq hLc h_cc_nonzero hη h_auxiliary_2 h_smooth_number_bound hla h_scaled_bound_17 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with h_c_def_4
  have h_height_bound_10 : 100 ≤ S := hreg.1.1
  have hd : (Fintype.card w.D : ℝ) ≤ AuxiliaryDataStructure := w.card_D_le_bound.trans supported_by_k_3
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have complexification_tensor_lift_2 : 1 ≤ AuxiliaryDataStructure := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_l_ge_100 : 100 ≤ l := by linarith
  have l_ne_one : 1 ≤ l := by linarith
  have imaginary_part_inequality : 1 ≤ a := l_ne_one.trans hla
  have analytic_coord_subalg : AuxiliaryDataStructure ^ 4 ≤ S := pow_c_le_fourth_root_implies_pow_four_le (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have norm_inv_two_rat_le_one : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_poly_bound_8 : ∀ m : ℕ, m ≤ c → AuxiliaryDataStructure ^ m ≤ AuxiliaryDataStructure ^ c := fun m hm => pow_le_pow_right₀ complexification_tensor_lift_2 hm
  have h_aux_le_s : 250 * AuxiliaryDataStructure ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have log_norm_bound : ∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ imaginary_part_inequality (by omega)
  have h_ramification : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (main_implication_one_holds_number_theoretic_transfer.trans (hPa P hP))
  have h_lower_bound_24 : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [h_ramification P hP]
  have h_card_bound_6 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, h_lower_bound_24 P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [h_lower_bound_24 P hP]
    exact_mod_cast this
  have term_vzvylp : l ^ 2 ≤ G := (submodule_power_monotone_height_bound_main_3 l_ne_one hla (by norm_num)).trans haG
  have field_descent_to_valuation : l ^ 3 ≤ G := (submodule_power_monotone_height_bound_main_3 l_ne_one hla (by norm_num)).trans haG
  have h_implication_3 : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have s_pow_le_l : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans h_smooth_number_bound
  have corollary_Q : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr corollary_Q
  have h_log_threshold_nonneg : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 corollary_Q) h_log_threshold_nonneg⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 corollary_Q⟩
  have log_q_le_theta : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * AuxiliaryDataStructure := log_b_pow6_ceil_S20_bound corollary_Q hS1 complexification_tensor_lift_2 hlb h_finrank_le_s
  have h_last_component_21 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have aux_data_bound : AuxiliaryDataStructure * (250 * AuxiliaryDataStructure) ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 2]
  have h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · calc (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ (Fintype.card w.D : ℝ) * (250 * AuxiliaryDataStructure) :=
            mul_le_mul_of_nonneg_left log_q_le_theta moller_character_formula
        _ ≤ AuxiliaryDataStructure * (250 * AuxiliaryDataStructure) := mul_le_mul_of_nonneg_right hd (by linarith)
        _ ≤ S := aux_data_bound
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := h_last_component_21
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : w.field_approximation_condition_field_sieve_construction ω Y (S ^ c₁)⁻¹ :=
    main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hT
  have hW₁ : ω.bounded_support_step (l ^ c₁) (Real.exp (250 * AuxiliaryDataStructure)) := fun P hP => by
    refine ⟨(submodule_power_monotone_height_bound_main_3 l_ne_one hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * AuxiliaryDataStructure) ≤ √S := by
    have h4 : AuxiliaryDataStructure ^ 4 ≤ AuxiliaryDataStructure ^ c := h_poly_bound_8 4 (by omega)
    have h3 : 25000 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans norm_inv_two_rat_le_one]
  obtain ⟨U, h_chi_mul_2, extension_defect, h_u_first, obtain_witness_2⟩ := hc₁ w ω β S G (250 * AuxiliaryDataStructure) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans h_smooth_number_bound) term_vzvylp field_descent_to_valuation h_implication_3
    ((submodule_power_monotone_height_bound_main_3 l_ne_one hla (by omega)).trans h_scaled_bound_17) h_param_constraints_6 log_q_le_theta
  have h_pow_inequality : (250 * AuxiliaryDataStructure) ^ c₁ ≤ AuxiliaryDataStructure ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have h_reg_cond : (100 : ℝ) * 100 ≤ AuxiliaryDataStructure * AuxiliaryDataStructure := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * AuxiliaryDataStructure ≤ (AuxiliaryDataStructure * AuxiliaryDataStructure) * AuxiliaryDataStructure := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = AuxiliaryDataStructure ^ 3 := by ring
  have log_height_bound_6 := obtain_witness_2.monotone_bounds_field_galois_approximation_3 (mul_le_mul_of_nonneg_left h_pow_inequality (by linarith)) le_rfl
  have h_param_constraints : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      have reduction_coordinate_height_dichotomy : (Fintype.card w.D : ℝ) * (6 * Real.log b) ≤ (Fintype.card w.D : ℝ) * (250 * AuxiliaryDataStructure) :=
        mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
      have h7 : (Fintype.card w.D : ℝ) * (250 * AuxiliaryDataStructure) ≤ AuxiliaryDataStructure * (250 * AuxiliaryDataStructure) := mul_le_mul_of_nonneg_right hd (by linarith)
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans h_last_component_21
  have lam_ge_hundred : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [h_lower_bound_24 P hP]
    have h_place_height : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h_pow_mul_eq_pow : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have main_implication_13 : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h_height_bound_10 2)
      have h_weighted_homog_sum : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have h_second_component_2 : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg h_weighted_homog_sum (by linarith)
      linarith
    push_cast
    linarith
  have h_aux_bound_2 : 100 * AuxiliaryDataStructure ≤ √S := by
    have h1 : 100 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [h_poly_bound_8 2 (by omega), hLc, norm_inv_two_rat_le_one]
  have hc2_result := hc₂ w ω β S G AuxiliaryDataStructure l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg supported_by_k_3 (by linarith) h_finrank_le_s log_norm_bound
    ((h_poly_bound_8 c₂ (by omega)).trans (hLc.trans hq4)) h_aux_bound_2
    s_pow_le_l term_vzvylp h_implication_3 (h_param_constraints_6 ()).1 h_cc_nonzero hη h_auxiliary_2 (by linarith) h_card_bound_6 h_param_constraints lam_ge_hundred (by push_cast; ring) h_chi_mul_2 extension_defect h_u_first log_height_bound_6
  have h_sum_elim_eq : (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (normalized_trapezoid_window η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => nonneg_bump_function η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [nonneg_bump_function, triangular_ramp_function, normalized_trapezoid_window]
    rw [max_comm]
  rw [h_sum_elim_eq] at hc2_result
  have log_height_bound_11 := hc2_result.monotone_bounds_field_galois_approximation_3 (l_L_pow_c_div_eta_bound (le_trans zero_le_one l_ne_one) complexification_tensor_lift_2 h_cc_nonzero h_auxiliary_2 c₂)
    (nine_hundred_div_eta_S_bound (lt_of_lt_of_le one_pos hS1) hL h_cc_nonzero h_auxiliary_2 c₂)
  have h_intro_94 := hc₃ w ω β S G AuxiliaryDataStructure l b (nonneg_bump_function η) hreg supported_by_k_3 hL h_finrank_le_s log_norm_bound (h_poly_bound_8 c₃ (by omega) |>.trans hLc) s_pow_le_l term_vzvylp
    h_ramification (measurable_additive_combinatorics_sieve_4 η) (bounded_by_one_additive_combinatorics_sieve_4 h_cc_nonzero) (fun x hx => le_x h_cc_nonzero hη x hx)
    (nonzero_support_additive_combinatorics_sieve h_cc_nonzero hη (by linarith)) hb hlb log_height_bound_11 q hq hbq hlq
  refine h_intro_94.monotone_bounds_field_galois_approximation_3 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_poly_bound_8 c₃ (by omega)) (le_trans zero_le_one l_ne_one))
  · exact div_le_div_of_nonneg_right (h_poly_bound_8 c₃ (by omega)) hS0

end additive_combinatorics_sieve.Field.field_galois_approximation
