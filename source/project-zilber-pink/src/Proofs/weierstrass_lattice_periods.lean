import Mathlib
import Proofs.weierstrass_function_bounds
import Proofs.weierstrass_p_derivatives
import Proofs.elliptic_height_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_derivatives_and_lattice

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A

noncomputable section

theorem period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem period_pair_omega2_nonzero_weierstrass_derivatives_and_lattice (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section main_structure_unitary_approximation_setup

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem lambda_basis_decomposition (i : Fin 4) : Λ.half_periods i = Λ.L2.ω₁ * Λ.w_of_EE_identity i + Λ.L2.ω₂ * Λ.w_of_WEx_identity i := by
  fin_cases i <;> simp [lattice_relation_data.half_periods, lattice_relation_data.w_of_EE_identity, lattice_relation_data.w_of_WEx_identity, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility, Λ.omega1_relation, Λ.hM1] <;> ring

theorem lambda_basis_nonzero (i : Fin 4) : Λ.half_periods i ≠ 0 := by
  fin_cases i <;> simp [lattice_relation_data.half_periods, period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice, period_pair_omega2_nonzero_weierstrass_derivatives_and_lattice]

theorem lambda_N_nonzero : Λ.N ≠ 0 := by
  intro hN
  have differentiability_of_matrix_determinant : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at differentiability_of_matrix_determinant
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.omega1_relation
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [differentiability_of_matrix_determinant]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [differentiability_of_matrix_determinant]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨eval_sum_result, h_val_bound_10⟩ := hind _ _ hA
  obtain ⟨hd_one_one, height_zero_one_bound_2⟩ := hind _ _ hB
  have h_zero_4 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp h_val_bound_10
  have h_sigma_prop_4 : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp height_zero_one_bound_2
  apply period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L1
  rw [e0, h_zero_4, h_sigma_prop_4]
  simp

theorem lattice_point_shift_identity (ℓ : ℕ) (hη : (inv_sq Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.half_periods i * epsilon_M Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (inv_sq Λ ℓ : ℂ)) =
      Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i := by
  simp only [epsilon_M, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have boolean_component_weight := lambda_basis_nonzero Λ i
  have h1 := period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L2
  have e := lambda_basis_decomposition Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.half_periods i = p := ⟨_, rfl⟩
  rw [hp] at boolean_component_weight e ⊢
  subst e
  field_simp
  ring

theorem inverse_imag_nonzero_upper_halfplane {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem imag_nonzero (i : Fin 4) : (period_ratio_vector Λ i).im ≠ 0 := by
  have h1 := Λ.decomposition_height_bound_from_opaque_hypotheses.1
  have h2 := Λ.exists_gamma_with_bounded_degree.1
  fin_cases i
  · simpa [period_ratio_vector] using h1.ne'
  · have := inverse_imag_nonzero_upper_halfplane h1
    rw [inv_div] at this
    simpa [period_ratio_vector] using this
  · simpa [period_ratio_vector] using h2.ne'
  · have := inverse_imag_nonzero_upper_halfplane h2
    rw [inv_div] at this
    simpa [period_ratio_vector] using this

theorem lattice_membership_integer_combination (i : Fin 4) (ζ : ℂ) (h : Λ.half_periods i * ζ ∈ (Λ.fromBlocks_2 i).lattice) :
    ∃ m k : ℤ, ζ = m + k * period_ratio_vector Λ i := by
  have a1 := period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L1
  have a2 := period_pair_omega2_nonzero_weierstrass_derivatives_and_lattice Λ.L1
  have bound_iterated := period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L2
  have k_leq_R_bound := period_pair_omega2_nonzero_weierstrass_derivatives_and_lattice Λ.L2
  fin_cases i
  · simp only [lattice_relation_data.half_periods, lattice_relation_data.fromBlocks_2] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [period_ratio_vector]
    field_simp
    linear_combination -hmn
  · simp only [lattice_relation_data.half_periods, lattice_relation_data.fromBlocks_2] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [period_ratio_vector]
    field_simp
    linear_combination -hmn
  · simp only [lattice_relation_data.half_periods, lattice_relation_data.fromBlocks_2] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [period_ratio_vector]
    field_simp
    linear_combination -hmn
  · simp only [lattice_relation_data.half_periods, lattice_relation_data.fromBlocks_2] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [period_ratio_vector]
    field_simp
    linear_combination -hmn

theorem bounded_lattice_point_vanishes (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (h_j_bound_2 : |ζ.im| ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ + 2)
    (h : Λ.half_periods i * ζ ∈ (Λ.fromBlocks_2 i).lattice) : finite_sin_product Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := lattice_membership_integer_combination Λ i ζ h
  have hτ := imag_nonzero Λ i
  have hasFDeriv_im_of_hasDerivAt : ((m : ℂ) + (k : ℂ) * period_ratio_vector Λ i).im = (k : ℝ) * (period_ratio_vector Λ i).im := by simp
  rw [hasFDeriv_im_of_hasDerivAt, abs_mul] at h_j_bound_2
  have hk : (k.natAbs : ℝ) ≤ (elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ + 2) / |(period_ratio_vector Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using h_j_bound_2
  have transfer_prop_a : k.natAbs ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.A.power_bound_property Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * period_ratio_vector Λ i - (k : ℂ) * period_ratio_vector Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end main_structure_unitary_approximation_setup

section Num

theorem x_le_exp_x_over_40 {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem pow_le_exp_mul {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (x_le_exp_x_over_40 hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem as_real_formula_weierstrass_derivatives_and_lattice_2 (ℓ : ℕ) : ((auxiliary_data_weight_decomposition_proximity ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [auxiliary_data_weight_decomposition_proximity, schmidt_subspace_conditions]; push_cast; ring

theorem as_real_formula_weierstrass_derivatives_and_lattice_3 (ℓ : ℕ) : ((schmidt_subspace_conditions ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [schmidt_subspace_conditions]; push_cast; ring

theorem poly_le_exp_large_L {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have t_pow_bound_2 := pow_le_exp_mul (x := L) (by linarith) 30
  have complexification_tensor_lift_2 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast t_pow_bound_2
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem main_exponential_inequality {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (h_n_nonneg : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := pow_le_exp_mul (x := L) (by linarith) 32
  have complexification_tensor_lift_2 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ complexification_tensor_lift_2 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ complexification_tensor_lift_2
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have h_poly_coeff_nonneg : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem factorial_exp_decay_upper_bound (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < auxiliary_data_weight_decomposition_proximity ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ) + 160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ) /
        Real.exp (-(t_pow_r_eq ℓ + ℓ)) ^ k ≤ Real.exp (-(t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := as_real_formula_weierstrass_derivatives_and_lattice_2 ℓ
  have hD := as_real_formula_weierstrass_derivatives_and_lattice_3 ℓ
  have h_one_le_t_pow_2 : ((auxiliary_data_weight_decomposition_proximity ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact poly_le_exp_large_L hL
  have h_length_bound_4 : (k : ℝ) ≤ auxiliary_data_weight_decomposition_proximity ℓ := by exact_mod_cast hk.le
  have transition_matrix_existence : (0 : ℝ) ≤ k := by positivity
  have h_log_factorial_bound : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ transition_matrix_existence (h_length_bound_4.trans h_one_le_t_pow_2) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(t_pow_r_eq ℓ + ℓ)) ^ k = Real.exp (-(k * (t_pow_r_eq ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ) + 160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ) + 160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ) *
        Real.exp (k * (t_pow_r_eq ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ) + 160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ) *
        Real.exp (k * (t_pow_r_eq ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (t_pow_r_eq ℓ + 2 * ℓ) - 14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ +
          160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ t_pow_r_eq ℓ + 2 * ℓ := by unfold t_pow_r_eq; positivity
        have h1 : (k : ℝ) * (t_pow_r_eq ℓ + 2 * ℓ) ≤ auxiliary_data_weight_decomposition_proximity ℓ * (t_pow_r_eq ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right h_length_bound_4 hρ
        simp only [t_pow_r_eq, elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have complexification_tensor_lift_2 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ complexification_tensor_lift_2 (by norm_num)
        have hundred_q_pow_le : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem cell_dimension_bound {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (lambda_N_nonzero Λ)
  have nonvanishing_log_representation : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ weighted_sum_sieve_parameters_and_approximation l1 := elliptic_torsion_conjecture.weierstrass_period_bounds.height_field_extension.abs_log_height_nonneg l1
  have moller_column_decomposition : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : h_nonzero l1 Λ.N = 3 * weighted_sum_sieve_parameters_and_approximation l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have imaginary_part_lower : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have reduction_coordinate_height_dichotomy : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact imaginary_part_lower
  linarith

end Main

section Proof

theorem inverse_norm_uniform_bound {l : ℂ} (Λ : lattice_relation_data l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.half_periods i‖⁻¹ ≤ E := by
  have r1 := Λ.decomposition_height_bound_from_opaque_hypotheses.2.2
  have r2 := Λ.exists_gamma_with_bounded_degree.2.2
  have a1 := period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L1
  have bound_iterated := period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L2
  have q_bracket_bound : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have pm_identity : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 bound_iterated)] at r2; linarith
  fin_cases i
  · simpa [lattice_relation_data.half_periods] using h1
  · simp only [lattice_relation_data.half_periods]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) q_bracket_bound).trans h1
  · simpa [lattice_relation_data.half_periods] using h2
  · simp only [lattice_relation_data.half_periods]
    simpa using (inv_anti₀ (norm_pos_iff.2 bound_iterated) pm_identity).trans h2

theorem linear_combination_norm_bound_weierstrass_derivatives_and_lattice {l : ℂ} (Λ : lattice_relation_data l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [lattice_relation_data.w_of_EE_identity, lattice_relation_data.w_of_WEx_identity, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [lattice_relation_data.w_of_EE_identity, lattice_relation_data.w_of_WEx_identity, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility] using key _ _ (hB 1 0) (hB 1 1)
  · simp [lattice_relation_data.w_of_EE_identity, lattice_relation_data.w_of_WEx_identity, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility]; nlinarith
  · simp [lattice_relation_data.w_of_EE_identity, lattice_relation_data.w_of_WEx_identity, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility]; nlinarith

theorem exp_polynomial_decay_inequality (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have nonvanishing_log_representation : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ := by unfold elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem opaque_composite_theorem_weierstrass_derivatives_and_lattice (h2_applied : omega_exponential_bound) (h2f : period_ratio_bound_weierstrass_function_properties) (h2g : matrix_entry_bound_weierstrass_function_properties) (term_ryqoma : prop_lower_bound) (h_prop_factorization : prop_factorization) : disk_bound_implies_coefficient_small := by
  intro l Λ ℓ K1 _ _ ι l1 r H F total_coeff_degree h_j_bound_2 a ha k hk
  have h_lower_bound_l := H.h_lower_bound_l
  have h_one_le_l : 1 ≤ ℓ := le_trans (by norm_num) h_lower_bound_l
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast h_lower_bound_l
  have nonneg_l : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, e2_intertwining⟩ := h2_applied l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have h_factorial_bound := cell_dimension_bound Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (lambda_N_nonzero Λ)
  have h_23 : (a : ℝ) ≤ auxiliary_data_weight_decomposition_proximity ℓ := by exact_mod_cast ha
  have hT := as_real_formula_weierstrass_derivatives_and_lattice_2 ℓ
  have valuation_subring_integral : (0 : ℝ) ≤ auxiliary_data_weight_decomposition_proximity ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have etale_lifting_3 : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + auxiliary_data_weight_decomposition_proximity ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, r_def⟩ : ∃ R : ℝ, R = Real.exp (-(t_pow_r_eq ℓ + ℓ)) := ⟨_, rfl⟩
  have r_nonneg : 0 < R := by rw [r_def]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have h_e_eq_zero : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 e2_intertwining
  obtain ⟨positive_valuation_set, log_approx_bound_2⟩ : ∃ positive_valuation_set : ℝ, positive_valuation_set = 2 * Λ.N * ℓ * (1 + auxiliary_data_weight_decomposition_proximity ℓ + ℓ) * E := ⟨_, rfl⟩
  have exp_dominates_product : 4 * ℓ * positive_valuation_set ≤ Real.exp ℓ := by
    rw [log_approx_bound_2, hT, hE]; exact main_exponential_inequality hℓ h_factorial_bound (by linarith)
  have energy_eq : E ≤ positive_valuation_set := by rw [log_approx_bound_2]; exact le_mul_of_one_le_left h_e_eq_zero.le etale_lifting_3
  have h_threshold_count_nonneg : 0 < threshold_count ℓ := Real.exp_pos _
  have hrr1 : threshold_count ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold t_pow_r_eq; nlinarith)
  have h_inv_bound_3 : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * positive_valuation_set ≤ 1 / (4 * ℓ) * threshold_count ℓ := by
    have hR' : R = threshold_count ℓ * Real.exp (-ℓ) := by
      rw [r_def, threshold_count, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * positive_valuation_set ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * positive_valuation_set * (4 * ℓ) = (4 * ℓ * positive_valuation_set) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ exp_dominates_product (Real.exp_pos _).le
    rw [hR']
    calc threshold_count ℓ * Real.exp (-ℓ) * positive_valuation_set = threshold_count ℓ * (Real.exp (-ℓ) * positive_valuation_set) := by ring
      _ ≤ threshold_count ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * threshold_count ℓ := by ring
  have h_bound_threshold : R * positive_valuation_set ≤ threshold_count ℓ := hRK.trans (mul_le_of_le_one_left h_threshold_count_nonneg.le h_inv_bound_3)
  have h_r_times_bound : R * positive_valuation_set ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨natural_params_struct, cf_result⟩ : ∃ natural_params_struct : ℝ,
      natural_params_struct = Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ) + 160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ) :=
    ⟨_, rfl⟩
  have h_cc_nonzero : 0 < inv_sq Λ ℓ := by
    unfold inv_sq
    have := norm_pos_iff.2 (period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L2)
    positivity
  have hη : (inv_sq Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast h_cc_nonzero.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ safe_set Λ (fun i => Λ.half_periods i / 2) (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) ∧
      ‖MvPolynomial.eval (Λ.min_gap_nnreal fun i => Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i)
        (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ natural_params_struct := by
    intro w hw
    have h_frobenius_defect_eq := lattice_point_shift_identity Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (inv_sq Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at h_frobenius_defect_eq
    have hzt : ∀ i, ‖epsilon_M Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have tendsto_v := lambda_basis_nonzero Λ i
      have hsub : epsilon_M Λ ℓ i t s - 1 / 2 = w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i / Λ.half_periods i := by
        have := h_frobenius_defect_eq i
        rw [eq_div_iff tendsto_v]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := linear_combination_norm_bound_weierstrass_derivatives_and_lattice Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := inverse_norm_uniform_bound Λ E he1 e2_intertwining i
      calc ‖w‖ * ‖(Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i‖ * ‖Λ.half_periods i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) r_nonneg.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * positive_valuation_set := by
          have h3 : 1 + (a : ℝ) ≤ 1 + auxiliary_data_weight_decomposition_proximity ℓ + ℓ := by linarith
          rw [log_approx_bound_2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_e_eq_zero.le) r_nonneg.le
        _ ≤ 1 / (4 * ℓ) := h_r_times_bound
    have product_valuation_bound_relation_valuation_construction : ‖t‖ ≤ threshold_count ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw e2_intertwining (by positivity) r_nonneg.le
        _ ≤ R * positive_valuation_set := by gcongr
        _ ≤ threshold_count ℓ := h_bound_threshold
    have quadratic_form_bound_by_rank : ‖s‖ ≤ threshold_count ℓ := by
      have norm_eq_4 : ‖(inv_sq Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_cc_nonzero.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ auxiliary_data_weight_decomposition_proximity ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ auxiliary_data_weight_decomposition_proximity ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (period_pair_omega1_nonzero_weierstrass_derivatives_and_lattice Λ.L2)
      have log_abs_ideal_bound : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, norm_eq_4]; field_simp
        _ ≤ R * (auxiliary_data_weight_decomposition_proximity ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (auxiliary_data_weight_decomposition_proximity ℓ + ℓ) * E) := by ring
        _ ≤ R * positive_valuation_set := by
          have h3 : (auxiliary_data_weight_decomposition_proximity ℓ : ℝ) + ℓ ≤ 1 + auxiliary_data_weight_decomposition_proximity ℓ + ℓ := by linarith
          rw [log_approx_bound_2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_e_eq_zero.le) r_nonneg.le
        _ ≤ threshold_count ℓ := h_bound_threshold
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ)) ≤
        ‖finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s)‖ :=
      fun i => (exp_polynomial_decay_inequality ℓ h_one_le_l).trans (term_ryqoma l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.half_periods i * epsilon_M Λ ℓ i t s ∉ (Λ.fromBlocks_2 i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ + 2 := by
        have : 0 ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ := by unfold elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2; positivity
        linarith
      have hasFDeriv_im_of_hasDerivAt : |(epsilon_M Λ ℓ i t s).im| ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ + 2 := by
        have e1 : (epsilon_M Λ ℓ i t s - 1 / 2).im = (epsilon_M Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (epsilon_M Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := bounded_lattice_point_vanishes Λ ℓ i _ hasFDeriv_im_of_hasDerivAt hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [safe_set, Set.mem_ofPred_eq]
      intro i
      rw [← h_frobenius_defect_eq i]
      exact hoff i
    · have heq := h_prop_factorization l Λ ℓ F t s total_coeff_degree hoff
      have hG : MvPolynomial.eval (Λ.min_gap_nnreal fun i => Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i)
            (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.min_gap_nnreal fun i => Λ.half_periods i * epsilon_M Λ ℓ i t s)
            (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i) =
            fun i => Λ.half_periods i * epsilon_M Λ ℓ i t s := funext fun i => (h_frobenius_defect_eq i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ)) ≤
          ‖∏ i, finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (2 * schmidt_subspace_conditions ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ)) ^ (2 * schmidt_subspace_conditions ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s)‖ ^ (2 * schmidt_subspace_conditions ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have h_z_eval := h_j_bound_2 t s product_valuation_bound_relation_valuation_construction quadratic_form_bound_by_rank
      rw [heq, norm_mul] at h_z_eval
      have hq_inv := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ)) /
              ‖∏ i, finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (2 * schmidt_subspace_conditions ℓ)‖ := by
            rw [le_div_iff₀ hq_inv]; linarith
        _ ≤ Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * elliptic_torsion_conjecture.weierstrass_period_bounds.A.x0_2 ℓ * schmidt_subspace_conditions ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = natural_params_struct := by rw [cf_result, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ safe_set Λ (fun i => Λ.half_periods i / 2) (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.min_gap_nnreal fun i => Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i)
      (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) r_nonneg.ne']
    exact (differentiableOn_directional_eval Λ (fun i => Λ.half_periods i / 2) (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.min_gap_nnreal fun i => Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i)
      (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ natural_params_struct :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have cauchy_seq_f_zero := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k r_nonneg hdc hC
  have h_length_bound_2 : indicator_nnreal_module_map_teichmuller Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.min_gap_nnreal fun i => Λ.half_periods i / 2 + w * (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) i)
      (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [derivation_iterate_eq_endomorphism_power Λ (fun i => Λ.half_periods i / 2) (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity) _ k 0
      (hsub (Metric.mem_closedBall_self r_nonneg.le))]
    simp [indicator_nnreal_module_map_teichmuller, lattice_relation_data.zeta_eval_pair]
  rw [h_length_bound_2]
  refine cauchy_seq_f_zero.trans ?_
  rw [cf_result, r_def]
  exact factorial_exp_decay_upper_bound ℓ k h_lower_bound_l hk

end Proof

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_derivatives_and_lattice
