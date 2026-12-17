module

public import Proofs.entropy_smoothness_bounds
public import Proofs.move_group_energy_bounds
public import Proofs.coprime_matrix_submodule
public import Proofs.subadditivity_large_constant
public import Proofs.bilinear_height_inequality

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem smoothed_bound_from_degree {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : step_function_is_staircase y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have s2_computable : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left s2_computable (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem main_upper_bound {B : ℕ} [NeZero B] {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : geometric_data A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u_alpha (rescaled_eta (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, partition_degree_bounds.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (successor_x : A.finite_step_range_condition y) (h_shifted_arg_fin : ∀ N : ℕ, 0 < N → step_function_is_staircase y (N : ℝ)⁻¹ R)
    (h_val_ideal : norm_from_origin y.is_rat_of ≤ R) :
    -d.corrected_integral_def ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_from_origin y.is_rat_of +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨h_norm_sq, h_power_prop, one_le_exp_beta, h_card_le_iterate, h_nonneg_5⟩ := power_three_quarter_properties hB1
  have ha0 : 0 ≤ a := le_trans (partition_degree_bounds.size_nonneg_energy_approximation_bounds ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin y.is_rat_of := dist_nonneg
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_log_two_nonneg : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have linear_le_tower : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans linear_le_tower h_log_two_nonneg
  have h_j_bound_2 : -d.corrected_integral_def ν y ≤ B * a * norm_from_origin y.is_rat_of := by
    have := partition_degree_bounds.distance_from_partial_construction_bound d ν c size_le Finset.univ successor_x
    rwa [partition_degree_bounds.univ_eq_nu] at this
  have analytic_approx : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_from_origin y.is_rat_of := by positivity
  have valuation_compat_3 : (0 : ℝ) ≤ C := by linarith
  by_cases p_j_eq_two_false : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * norm_from_origin y.is_rat_of ≤ B * R := by
      rcases p_j_eq_two_false with h | h
      · have : a * norm_from_origin y.is_rat_of ≤ 1 * R := mul_le_mul h h_val_ideal quadratic_form_real_part_nonnegativity (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : norm_from_origin y.is_rat_of ≤ 0 := by rw [h] at h_val_ideal; simpa using h_val_ideal
        have : norm_from_origin y.is_rat_of = 0 := le_antisymm this quadratic_form_real_part_nonnegativity
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right h_nonneg_5 r_nonneg
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) valuation_compat_3
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at p_j_eq_two_false
    obtain ⟨imaginary_part_inequality, r_exists_2⟩ := p_j_eq_two_false
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr r_exists_2
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with h_degree_bound_27
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with card_def_x
    have h_exp_le_ceil : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with h_det_eq_6
    have hδ : 0 < δ := inv_pos.mpr hN'
    have h_mul_nonneg_2 : ((R * N : ℕ) : ℝ) * δ = R := by rw [h_det_eq_6]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero r_exists_2 hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := norm_from_origin y.is_rat_of + 1 / a with def_rho_eq
    have h_kernel_cond : 0 < ϱ := by positivity
    have product_ge_one : 1 ≤ a * ϱ := by
      rw [def_rho_eq, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le quadratic_form_real_part_nonnegativity
      linarith
    set Λ := 2 * β * a / ϱ with h_lambda_def
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with set_eps
    have h_log_neg : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ partition_degree_bounds.Parameters A δ (((R * N : ℕ) : ℝ) * δ) := ⟨successor_x, by rw [h_mul_nonneg_2]; exact h_shifted_arg_fin N hN⟩
    obtain ⟨t, ht, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := partition_degree_bounds.inverse_error_bounded d ν c hI fixed size_le (for_large_constant d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have h_weierstrass_eq : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [h_norm_sq, h_power_prop]
    have hch := algebraic_inequality_beta_bound one_le_exp_beta h_weierstrass_eq (Nat.cast_nonneg B) ha h_kernel_cond hε.le rfl ht
    have shifted_norm_bound : norm_from_origin y.is_rat_of ^ 2 ≤ ϱ ^ 2 := by
      have : norm_from_origin y.is_rat_of ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [def_rho_eq]; linarith
      exact pow_le_pow_left₀ quadratic_form_real_part_nonnegativity this 2
    have h_scaled_norm_sq : Λ / 2 * norm_from_origin y.is_rat_of ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left shifted_norm_bound (by positivity)
    have epsilon_minus_one_mem : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [h_det_eq_6, div_inv_eq_mul]
      have hm := log_ceil_bound_bilinear_height_log_bound hR1 hB1 imaginary_part_inequality.le
      have h_lambda_delta : Λ * δ ≤ 1 := by
        rw [h_lambda_def, h_det_eq_6, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right h_card_le_iterate ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left product_ge_one (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right h_exp_le_ceil h_kernel_cond.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [set_eps, h_mul_nonneg_2, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left h_lambda_delta (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.corrected_integral_def ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have le_2 : 3 * β * a * ϱ = 3 * β * a * norm_from_origin y.is_rat_of + 3 * β := by
      rw [def_rho_eq]; field_simp
    have beta_norm_bound : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left one_le_exp_beta (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have eval_rename_sum_inr_eq_aeval_map : β ^ 2 = β * β := sq β
      linarith [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    have beta_ne_zero : 0 ≤ β ^ 2 := sq_nonneg β
    have h_sub_ne_zero : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left epsilon_minus_one_mem (by positivity)
    have hfin : -d.corrected_integral_def ν y ≤ 3 * β * a * norm_from_origin y.is_rat_of + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [h_norm_sq] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * norm_from_origin y.is_rat_of ≤ 5 * β * a * norm_from_origin y.is_rat_of := by
      have : 0 ≤ β * a * norm_from_origin y.is_rat_of := by positivity
      linarith
    have reduction_coordinate_height_dichotomy : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem main_result_bilinear_height_log_bound {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.partitioned_height_bound C := by
  intro B I g ν c a hI hfix hsize y R successor_x hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have numerator_block_neg : ∀ ℓ ∈ (partition_degree_bounds.move ν g⁻¹).supp, ∀ h ∈ stab_u_alpha (rescaled_eta (I (c ℓ))),
      h • (partition_degree_bounds.move ν g⁻¹).n ℓ = (partition_degree_bounds.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, partition_degree_bounds.size (partition_degree_bounds.move ν g⁻¹) c i ≤ a := fun i => by
    rw [partition_degree_bounds.move_preserves_size]; exact hsize i
  have key := main_upper_bound d hI (partition_degree_bounds.move ν g⁻¹) c numerator_block_neg hsize' hC
    (y := A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g⁻¹ y) (successor_x.cyclic_permutation g⁻¹)
    (fun N hN => partition_degree_bounds.diophantine_approx_preserved_under_action g⁻¹ (smoothed_bound_from_degree hN hy))
    (by rw [partition_degree_bounds.invariant_under_action_energy_approximation_bounds]; exact euclidean_step_telescoping_bounds.le_R hy)
  rw [partition_degree_bounds.distance_invariant_under_move_energy_approximation_bounds_3 d ν g⁻¹ successor_x, partition_degree_bounds.invariant_under_action_energy_approximation_bounds] at key
  exact key

end additive_combinatorics_sieve.entropy_admissibility
