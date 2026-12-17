module
public import Proofs.diophantine_complexity_bounds_4
public import Proofs.diophantine_approx_bounds_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem multivariate_polynomial_degree_bound_diophantine_approximation_bounds_3 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : height_bound_framework d F) : 1 ≤ continuity_law_structure F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem main_theorem_15 : constant_upgrade_prop := by
  intro n d C κ β _ hPos F hF x y hxy kernel_nonzero h_height_error_eq
  obtain ⟨G, u, v, hG, gamma_reduced_eq, hu, huv, boolean_component_weight, hcop, homogeneous_form_eval_diophantine_approximation_main_2⟩ := coprime_factorization_with_measure_bound hF hxy
  obtain ⟨j, hj1, h_j_def, hj⟩ := exists_nonvanishing_neg_point hG
  have hF' : height_bound_framework d (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) := unimodular_substitution_preserves_degree_bound (Or.inr (by ring)) hG
  have eval_sum_result : eval_two_var (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [matrix_substitution_eval_commutes]
    simpa using hj
  have hxv : |x| ≤ v := boolean_component_weight ▸ le_max_left _ _
  have hyv : |y| ≤ v := boolean_component_weight ▸ le_max_right _ _
  have cons_le_sum_pairs : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have h_ch : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have h_j_le_d_plus_one : (j : ℤ) ≤ d + 1 := by exact_mod_cast h_j_def
  have moller_character_formula : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have h_is_coprime_3 : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have complex_sign_to_zmod2 : eval_two_var (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = eval_two_var F x y := by
    rw [matrix_substitution_eval_commutes, ← homogeneous_form_eval_diophantine_approximation_main_2]
    congr 1 <;> ring
  have h_val_bound_13 : 1 ≤ continuity_law_structure F := multivariate_polynomial_degree_bound_diophantine_approximation_bounds_3 hF
  have h_continuity_positive : 0 < continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (multivariate_polynomial_degree_bound_diophantine_approximation_bounds_3 hF')
  have h_sum_nonneg_3 : 0 ≤ continuity_law_structure G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_valuation_comap : continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * continuity_law_structure F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have ideal_ne_bot : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast ideal_ne_bot
    calc continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * continuity_law_structure G := norm_substitution_homogeneous_bound _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * continuity_law_structure F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) gamma_reduced_eq h_sum_nonneg_3 (by positivity)
  have h_max_abs_eq_v : max_abs_int_pair x y = (v : ℝ) := by
    simp only [max_abs_int_pair, boolean_component_weight, Int.cast_max, Int.cast_abs]
  have h_approx_cond_2 : ((aux_c_d C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold aux_c_d
    push_cast
    ring
  rw [h_approx_cond_2, h_max_abs_eq_v] at h_height_error_eq
  rw [h_max_abs_eq_v]
  have h_partial_choice : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have exists_orthogonal_nilpotent_element : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_partial_choice
  have hC : (C : ℝ) * (1 + Real.log (continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [exists_orthogonal_nilpotent_element]
    exact log_bound_transfer h_val_bound_13 h_continuity_positive h_valuation_comap h_height_error_eq
  have key := hPos (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) hF' eval_sum_result v (u + j * v) cons_le_sum_pairs (by linarith) h_is_coprime_3
    (by nlinarith) hw' (by rw [complex_sign_to_zmod2]; exact kernel_nonzero) hC
  rw [exists_orthogonal_nilpotent_element, complex_sign_to_zmod2] at key
  exact key

end bounded_height_framework.diophantine_approximation_bounds_2
