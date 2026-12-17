import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.sl2_matrix_divisibility

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.elliptic_curve_lattice_period

noncomputable section

theorem primitive_quadratic_integer_coefficients (τ : ℂ) (a0 index_three c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (index_three : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, bound_iterated, c1, k, hk, rfl, rfl, rfl, hp⟩ := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.primitive_factorization_exists (b := index_three) (c := c0) ha0
  have integral_valued_implies_bounded_denominator : (a1 : ℂ) * τ ^ 2 + (bound_iterated : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (bound_iterated : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have imaginary_part_inequality : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne imaginary_part_inequality with h | h
  · refine ⟨-a1, -bound_iterated, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -integral_valued_implies_bounded_denominator
  · exact ⟨a1, bound_iterated, c1, h, hp, integral_valued_implies_bounded_denominator⟩

theorem binomial_product_monotone_in_upper_index {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    elliptic_torsion_conjecture.power_bound_property A B m ≤ elliptic_torsion_conjecture.power_bound_property A B n := by
  unfold elliptic_torsion_conjecture.power_bound_property
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have h_nonneg_1024_a : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp h_nonneg_1024_a

theorem polynomial_bound_via_torsion_and_matrix_log_ratio {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (6 * d') : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse + C) ^ 4 ≤ span_of_pair A B d C := by
  unfold span_of_pair
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (elliptic_torsion_conjecture.power_bound_property A B (6 * d') : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) := by
    exact_mod_cast binomial_product_monotone_in_upper_index hA B (by omega)
  have h3 : (elliptic_torsion_conjecture.power_bound_property A B (6 * d') : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse ≤ (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B (6 * d') : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse ≤
      72 * (d : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (6 * d') : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse + C ≤
      8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem quadratic_period_zeta_polynomial_dependence (hr : quadratic_period_field_extension) (hh : quadratic_discriminant_bound_cm_elliptic_curves_and_torsion_bounds) : form_preservation_diophantine := by
  obtain ⟨C, valuation_compat_2, hC⟩ := hh
  refine ⟨C, valuation_compat_2, ?_⟩
  intro A B hA hU F hF x hx preservation
  obtain ⟨τ, a0, index_three, c0, ha0, zero_character_bounded_denominator, rfl⟩ := preservation
  obtain ⟨a, b, c, ha, hp, hq⟩ := primitive_quadratic_integer_coefficients (τ : ℂ) a0 index_three c0 ha0 zero_character_bounded_denominator
  have hτ : (τ : ℂ) ∈ bounded_coefficient_condition_bounded_growth_radical := τ.im_pos
  have h_remaining_4 : upper_half_part (τ : ℂ) ∈ F := by rw [j_invariant_coeq]; exact hx
  obtain ⟨F', h_witness_57, h_coeff_degree_2, total_coeff_degree, hj, r, h_linear_comb_def, norm_inv_two_real_le_one⟩ := hr F hF τ a b c hτ ha hp hq h_remaining_4
  have a_tau_in_set : (a : ℂ) * τ ∈ bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_linear_comb_def, by rw [norm_inv_two_real_le_one, hD]⟩
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hC A B hA hU F' h_coeff_degree_2 ((a : ℂ) * τ) b (a * c) a_tau_in_set hq' hj hsq
  rw [hD] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := abc_analytic_foundation.J.j_extended_combined_conditions_holds.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := abc_analytic_foundation.J.j_extended_combined_conditions_holds.2.1.1 (abc_analytic_foundation.J.quadratic_root_matrix a b c κ) τ τ hτ hM
  rw [abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.unit_determinant_one hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [j_invariant_coeq] at hrel
  set g := (abc_analytic_foundation.J.quadratic_root_matrix a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_g_le_n : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_g_le_n]
  have log_ratio_bound_snd : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans log_ratio_bound_snd (le_trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure (polynomial_bound_via_torsion_and_matrix_log_ratio (by linarith) B total_coeff_degree valuation_compat_2))

end

end abc_analytic_foundation.G.elliptic_curve_lattice_period

namespace abc_analytic_foundation.G

theorem quadratic_period_zeta_polynomial_dependence_duplicate (hr : quadratic_period_field_extension) (hh : quadratic_discriminant_bound_cm_elliptic_curves_and_torsion_bounds) : form_preservation_diophantine := elliptic_curve_lattice_period.quadratic_period_zeta_polynomial_dependence hr hh

end abc_analytic_foundation.G
