module
public import Proofs.linear_poly_substitution
public import Proofs.dehomogenize_homogeneous

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

private theorem nonzero_under_condition_d {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : height_bound_framework d F) : F ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem norm_nonneg_diophantine_approximation_bounds_3 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ continuity_law_structure Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem measure_at_least_one_for_nonzero {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ continuity_law_structure Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

private theorem sign_decomposition_of_abs (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem coprime_factorization_with_measure_bound {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : height_bound_framework d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), height_bound_framework d G ∧ continuity_law_structure G ≤ continuity_law_structure F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ eval_two_var G u v = eval_two_var F x y := by
  obtain ⟨s, hs, hsx⟩ := sign_decomposition_of_abs x
  obtain ⟨r, hr, hhy_2⟩ := sign_decomposition_of_abs y
  have det_bound_divisibility : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨linear_substitution_diophantine_approximation_bounds_3 s 0 0 r F, |x|, |y|, unimodular_substitution_preserves_degree_bound ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * hhy_2⟩, ?_⟩
    · rcases det_bound_divisibility with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using norm_substitution_homogeneous_bound s 0 0 r hF.1
    · rw [matrix_substitution_eval_commutes]
      simp only [zero_mul, add_zero, zero_add, hsx, hhy_2]
  · refine ⟨linear_substitution_diophantine_approximation_bounds_3 0 s r 0 F, |y|, |x|, unimodular_substitution_preserves_degree_bound ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * hhy_2⟩, ?_⟩
    · rcases det_bound_divisibility with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using norm_substitution_homogeneous_bound 0 s r 0 hF.1
    · rw [matrix_substitution_eval_commutes]
      simp only [zero_mul, add_zero, zero_add, hsx, hhy_2]

theorem log_bound_transfer {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) + 2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤ H := by
  have nonvanishing_log_representation : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg moller_character_formula
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have h_log_height_nonneg_4 : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX valuation_compat_3
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem holds_diophantine_approximation_bounds_3 : bound_propagation_diophantine_approximation_bounds_3 := by
  intro d C κ _ hPos F hF
  unfold height_inequality_condition
  intro x y hxy kernel_nonzero h_height_error_eq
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
  have h_val_bound_13 : 1 ≤ continuity_law_structure F := measure_at_least_one_for_nonzero (nonzero_under_condition_d hF)
  have h_continuity_positive : 0 < continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (measure_at_least_one_for_nonzero (nonzero_under_condition_d hF'))
  have h_valuation_comap : continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * continuity_law_structure F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have ideal_ne_bot : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast ideal_ne_bot
    calc continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * continuity_law_structure G := norm_substitution_homogeneous_bound _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * continuity_law_structure F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) gamma_reduced_eq (norm_nonneg_diophantine_approximation_bounds_3 G) (by positivity)
  have h_max_abs_eq_v : max_abs_int_pair x y = (v : ℝ) := by
    simp only [max_abs_int_pair, boolean_component_weight, Int.cast_max, Int.cast_abs]
  have h_approx_cond_2 : ((aux_c_d C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold aux_c_d
    push_cast
    ring
  rw [h_approx_cond_2, h_max_abs_eq_v] at h_height_error_eq
  have h_partial_choice : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have exists_orthogonal_nilpotent_element : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_partial_choice
  have hC : (C : ℝ) * (1 + Real.log (continuity_law_structure (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [exists_orthogonal_nilpotent_element]
    exact log_bound_transfer h_val_bound_13 h_continuity_positive h_valuation_comap h_height_error_eq
  have hpos := hPos (linear_substitution_diophantine_approximation_bounds_3 (-(j : ℤ)) 1 1 0 G) hF' eval_sum_result
  unfold log_bound_property_diophantine_approximation_bounds_3 at hpos
  have key := hpos v (u + j * v) cons_le_sum_pairs (by linarith) h_is_coprime_3 (by nlinarith) hw' (by rw [complex_sign_to_zmod2]; exact kernel_nonzero)
    hC
  simp only [exists_orthogonal_nilpotent_element, complex_sign_to_zmod2] at key
  rw [sub_zero, h_max_abs_eq_v]
  exact key

end bounded_height_framework.diophantine_approximation_bounds_2
