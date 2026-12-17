module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace weight_slices_and_power_inequalities

theorem weight_determines_finsupp_vanishing_power_sums {lam : ℚ} {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m') (h0 : m 0 = m' 0) :
    m = m' := by
  have h1 : (m 1 : ℚ) = m' 1 := by
    simp only [wt, h0] at h
    linarith
  have h_coeff_eq_5 : m 1 = m' 1 := by exact_mod_cast h1
  ext i
  fin_cases i
  · exact h0
  · exact h_coeff_eq_5

theorem coeff_of_weight_slice {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hw : wt lam m = μ) : (of_option f lam μ).coeff (m 0) = f.coeff m := by
  rw [of_option, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro b hb main_result_assembled_ultrametric_germ_davenport
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    rw [Finset.mem_filter] at hb
    exfalso
    exact main_result_assembled_ultrametric_germ_davenport (weight_determines_finsupp_vanishing_power_sums (hb.2.trans hw.symm) h)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) h

theorem slice_coeff_nonzero_exists_monomial {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {n : ℕ}
    (h : (of_option f lam μ).coeff n ≠ 0) : ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = n := by
  rw [of_option, Polynomial.finsetSum_coeff] at h
  obtain ⟨m, hm, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hn
  rw [Polynomial.coeff_monomial] at kernel_nonzero
  exact kernel_nonzero (by simp [hn])

theorem slice_nat_trailing_degree_minimality {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} (h : good_configuration_coupling_entropy_bounds f lam μ) :
    ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = (of_option f lam μ).natTrailingDegree ∧
      ∀ m' ∈ f.support, wt lam m' = μ → m 0 ≤ m' 0 := by
  obtain ⟨m₀, hm₀, hw₀⟩ := h.2
  have hE : of_option f lam μ ≠ 0 := by
    intro hE
    have h0 := coeff_of_weight_slice hm₀ hw₀
    rw [hE, Polynomial.coeff_zero] at h0
    exact (mem_support_iff.1 hm₀) h0.symm
  have hc : (of_option f lam μ).coeff (of_option f lam μ).natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hE
  obtain ⟨m, hm, hw, ht⟩ := slice_coeff_nonzero_exists_monomial hc
  refine ⟨m, hm, hw, ht, fun m' hm' hw' => ?_⟩
  rw [ht]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [coeff_of_weight_slice hm' hw']
  exact mem_support_iff.1 hm'

theorem eval_eq_aeval_two_vars (f : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) =
      ∑ m ∈ f.support, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := by
  rw [ev, eval_eq']
  push_cast
  simp [Fin.prod_univ_two]

theorem le_mono_right {u v κ : ℝ} {lam : ℚ} {i j t s : ℕ} (hu : 0 < u) (boolean_component_weight : 1 ≤ v) (h_nonneg_expression : 0 ≤ κ)
    (h_kappa_ge_one : κ ≤ 1) (h_u_in_kappa : u ≤ κ * v ^ (lam : ℝ)) (is_match_at : t < i)
    (hw : (i : ℚ) * lam + j ≤ t * lam + s) : u ^ i * v ^ j ≤ κ * (u ^ t * v ^ s) := by
  have cons_le_sum_pairs : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = t + (n + 1) := ⟨i - t - 1, by omega⟩
  have h1 : u ^ (n + 1) ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le h_u_in_kappa _
  have h2 : κ ^ (n + 1) ≤ κ := pow_le_of_le_one h_nonneg_expression h_kappa_ge_one (by omega)
  have h3 : (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j ≤ v ^ s := by
    rw [← Real.rpow_mul_natCast cons_le_sum_pairs.le, ← Real.rpow_natCast v j, ← Real.rpow_add cons_le_sum_pairs,
      ← Real.rpow_natCast v s]
    apply Real.rpow_le_rpow_of_exponent_le boolean_component_weight
    have h4 : lam * ((n + 1 : ℕ) : ℚ) + j ≤ s := by
      push_cast at hw ⊢
      linarith
    exact_mod_cast h4
  have h_j_bound : 0 ≤ v ^ j := pow_nonneg cons_le_sum_pairs.le _
  have v_eval_ratio_eq : 0 ≤ (v ^ (lam : ℝ)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg cons_le_sum_pairs.le _) _
  have h5 : u ^ (n + 1) * v ^ j ≤ κ * v ^ s :=
    calc u ^ (n + 1) * v ^ j ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j :=
          mul_le_mul_of_nonneg_right h1 h_j_bound
      _ = κ ^ (n + 1) * ((v ^ (lam : ℝ)) ^ (n + 1) * v ^ j) := by ring
      _ ≤ κ ^ (n + 1) * v ^ s := mul_le_mul_of_nonneg_left h3 (pow_nonneg h_nonneg_expression _)
      _ ≤ κ * v ^ s := mul_le_mul_of_nonneg_right h2 (pow_nonneg cons_le_sum_pairs.le _)
  calc u ^ (t + (n + 1)) * v ^ j = u ^ t * (u ^ (n + 1) * v ^ j) := by ring
    _ ≤ u ^ t * (κ * v ^ s) := mul_le_mul_of_nonneg_left h5 (pow_nonneg hu.le _)
    _ = κ * (u ^ t * v ^ s) := by ring

theorem power_inequality_exponent_growth {u v δ : ℝ} {t j s : ℕ} (hu : 0 ≤ u) (boolean_component_weight : 1 ≤ v) (hδ : 0 ≤ δ)
    (h_delta_v_le : 1 ≤ δ * v) (hjs : j < s) : u ^ t * v ^ j ≤ δ * (u ^ t * v ^ s) := by
  have h_j_bound : 0 ≤ v ^ j := pow_nonneg (by linarith) _
  have h1 : v ^ j ≤ δ * v ^ s :=
    calc v ^ j ≤ (δ * v) * v ^ j := le_mul_of_one_le_left h_j_bound h_delta_v_le
      _ = δ * v ^ (j + 1) := by ring
      _ ≤ δ * v ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ boolean_component_weight hjs) hδ
  calc u ^ t * v ^ j ≤ u ^ t * (δ * v ^ s) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
    _ = δ * (u ^ t * v ^ s) := by ring

theorem le_mono_left {u v A : ℝ} {h_poly_witness : ℚ} {i j t s : ℕ} (hu : 0 < u) (boolean_component_weight : 1 ≤ v) (hA : 1 ≤ A)
    (h_u_leq_abs_a : A * v ^ (h_poly_witness : ℝ) ≤ u) (is_match_at : i < t) (hj : (j : ℚ) ≤ s + h_poly_witness * (t - i)) :
    A * (u ^ i * v ^ j) ≤ u ^ t * v ^ s := by
  have cons_le_sum_pairs : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = i + (n + 1) := ⟨t - i - 1, by omega⟩
  have hw : 0 ≤ v ^ (h_poly_witness : ℝ) := Real.rpow_nonneg cons_le_sum_pairs.le _
  have h1 : A * (v ^ (h_poly_witness : ℝ)) ^ (n + 1) ≤ u ^ (n + 1) :=
    calc A * (v ^ (h_poly_witness : ℝ)) ^ (n + 1) ≤ A ^ (n + 1) * (v ^ (h_poly_witness : ℝ)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (pow_nonneg hw _)
      _ = (A * v ^ (h_poly_witness : ℝ)) ^ (n + 1) := by ring
      _ ≤ u ^ (n + 1) := pow_le_pow_left₀ (mul_nonneg (by linarith) hw) h_u_leq_abs_a _
  have h2 : v ^ j ≤ v ^ s * (v ^ (h_poly_witness : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast cons_le_sum_pairs.le, ← Real.rpow_natCast v j, ← Real.rpow_natCast v s,
      ← Real.rpow_add cons_le_sum_pairs]
    apply Real.rpow_le_rpow_of_exponent_le boolean_component_weight
    have h3 : (j : ℚ) ≤ s + h_poly_witness * ((n + 1 : ℕ) : ℚ) := by
      push_cast at hj ⊢
      linarith
    exact_mod_cast h3
  have hui : 0 ≤ u ^ i := pow_nonneg hu.le _
  have hvs : 0 ≤ v ^ s := pow_nonneg cons_le_sum_pairs.le _
  calc A * (u ^ i * v ^ j) ≤ A * (u ^ i * (v ^ s * (v ^ (h_poly_witness : ℝ)) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hui) (by linarith)
    _ = u ^ i * v ^ s * (A * (v ^ (h_poly_witness : ℝ)) ^ (n + 1)) := by ring
    _ ≤ u ^ i * v ^ s * u ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hui hvs)
    _ = u ^ (i + (n + 1)) * v ^ s := by ring

def newton_polygon_region (lam h_poly_witness : ℚ) (κ A c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ) ∧
    A * (z.2 : ℝ) ^ (h_poly_witness : ℝ) ≤ z.1}

theorem convergence_from_dominant_monomial {f : lie_adjoint_and_bilinear_forms} {lam h_poly_witness : ℚ} {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (htop : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀)
    (hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_poly_witness * (m₀ 0 - m 0)) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∀ A c : ℝ, C ≤ A → C ≤ c → is_bounded_below f (newton_polygon_region lam h_poly_witness κ A c) := by
  have hc₀ : f.coeff m₀ ≠ 0 := mem_support_iff.1 hm₀
  set a : ℝ := |(f.coeff m₀ : ℝ)| with a_norm_sq
  have ha : 0 < a := abs_pos.2 (by exact_mod_cast hc₀)
  set M : ℝ := ∑ m ∈ f.support, |(f.coeff m : ℝ)| with h_def_6
  have haM : a ≤ M :=
    Finset.single_le_sum (f := fun m => |(f.coeff m : ℝ)|) (fun m _ => abs_nonneg _) hm₀
  have hM : 0 < M := ha.trans_le haM
  set δ : ℝ := a / (2 * M) with h_delta_def
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_delta_def, div_le_one (by positivity)]
    linarith
  have h_m_sq_delta_le : δ * M = a / 2 := by
    rw [h_delta_def]
    field_simp
  refine ⟨δ, δ⁻¹, hδ, (one_le_inv₀ hδ).2 hδ1, fun A c hA hc => ?_⟩
  refine ⟨|f.coeff m₀| / 2, by positivity, fun z hz m hm => ?_⟩
  obtain ⟨coordinate_satisfies_H, h_invertible_ext, coeff_complex_height_bound, h_z_in_analytic⟩ := hz
  have spectrum_map_comp : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hv1 : 1 ≤ (z.2 : ℝ) := by linarith
  have cons_le_sum_pairs : 0 < (z.2 : ℝ) := by linarith
  have hu : 0 < (z.1 : ℝ) := by exact_mod_cast coordinate_satisfies_H
  have h_delta_v_le : 1 ≤ δ * (z.2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans coeff_complex_height_bound.le) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have h_aeval_ne_zero_3 : 1 ≤ δ * A := by
    have h := mul_le_mul_of_nonneg_left hA hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hA1 : 1 ≤ A := spectrum_map_comp.trans hA
  set P : ℝ := (z.1 : ℝ) ^ m₀ 0 * (z.2 : ℝ) ^ m₀ 1 with h_p_def
  have h_finrank_mono : ∀ m : Fin 2 →₀ ℕ, 0 ≤ (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 :=
    fun m => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg cons_le_sum_pairs.le _)
  have hP : 0 ≤ P := h_finrank_mono m₀
  have h_j_bound_2 : ∀ m ∈ f.support, m ≠ m₀ → (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ δ * P := by
    intro m hm kernel_nonzero
    have hw := htop m hm
    simp only [wt] at hw
    have hmono := h_finrank_mono m
    rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
    · have h1 := le_mono_left hu hv1 hA1 h_z_in_analytic h (hleft m hm h)
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1
          ≤ (δ * A) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := le_mul_of_one_le_left hmono h_aeval_ne_zero_3
        _ = δ * (A * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)) := by ring
        _ ≤ δ * P := mul_le_mul_of_nonneg_left h1 hδ.le
    · have h1 : (m 1 : ℚ) ≤ m₀ 1 := by
        rw [h] at hw
        linarith
      have h_coeff_eq_5 : m 1 ≤ m₀ 1 := by exact_mod_cast h1
      have h2 : m 1 < m₀ 1 := by
        refine lt_of_le_of_ne h_coeff_eq_5 fun h3 => kernel_nonzero ?_
        ext i
        fin_cases i
        · exact h
        · exact h3
      rw [h]
      exact power_inequality_exponent_growth hu.le hv1 hδ.le h_delta_v_le h2
    · exact le_mono_right hu hv1 hδ.le hδ1 h_invertible_ext h hw
  have cubic_diophantine_bound_for_helper_fn : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ P := by
    intro m hm
    by_cases kernel_nonzero : m = m₀
    · rw [kernel_nonzero]
    · exact (h_j_bound_2 m hm kernel_nonzero).trans (mul_le_of_le_one_left hP hδ1)
  set R : ℝ := ∑ m ∈ f.support.erase m₀, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)
    with h_rho_def
  have hR : |R| ≤ δ * M * P := by
    calc |R| ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)| * (δ * P) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨kernel_nonzero, hm'⟩ := Finset.mem_erase.1 hm
          rw [abs_mul, abs_of_nonneg (h_finrank_mono m)]
          exact mul_le_mul_of_nonneg_left (h_j_bound_2 m hm' kernel_nonzero) (abs_nonneg _)
      _ = (∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)|) * (δ * P) := by rw [Finset.sum_mul]
      _ ≤ M * (δ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ = δ * M * P := by ring
  have hF : ((ev f z : ℚ) : ℝ) = (f.coeff m₀ : ℝ) * P + R := by
    rw [eval_eq_aeval_two_vars, ← Finset.add_sum_erase _ _ hm₀]
  have ideal_restriction_norm_bound : a / 2 * P ≤ |((ev f z : ℚ) : ℝ)| := by
    have h1 := abs_add_le ((f.coeff m₀ : ℝ) * P + R) (-R)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hP] at h1
    rw [hF]
    have h2 : a * P - δ * M * P = a / 2 * P := by rw [h_m_sq_delta_le]; ring
    linarith
  have key :
      |(f.coeff m₀ : ℝ)| / 2 * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| := by
    rw [abs_of_pos hu, abs_of_pos cons_le_sum_pairs]
    calc |(f.coeff m₀ : ℝ)| / 2 * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) ≤ a / 2 * P :=
          mul_le_mul_of_nonneg_left (cubic_diophantine_bound_for_helper_fn m hm) (by positivity)
      _ ≤ |((ev f z : ℚ) : ℝ)| := ideal_restriction_norm_bound
  exact_mod_cast key

end weight_slices_and_power_inequalities

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
