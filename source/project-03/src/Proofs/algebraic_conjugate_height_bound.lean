import Proofs.embedding_norm_height_bound
import Proofs.sparse_poly_height
import Proofs.charpoly_eigenvalue_bounds
import Proofs.height_coefficient_bounds

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem height_bound_on_algebraic_conjugate {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, log_height_single_element (q.coeff i) ≤ h) {y : ℂ}
    (hy : (q.map σ).eval y = 0) :
    ‖y‖ ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
  have hG : (1 : ℝ) ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q.natDegree])
      (one_le_pow₀ (by norm_num))
  by_cases hy1 : ‖y‖ ≤ 1
  · exact hy1.trans hG
  have hy0 : y ≠ 0 := fun h0 => hy1 (by simp [h0])
  letI : Invertible y := invertibleOfNonzero hy0
  have hr : q.reverse ≠ 0 := mt reverse_eq_zero.1 hq
  have r_exists : ∀ i, log_height_single_element (q.reverse.coeff i) ≤ h := fun i => by
    rw [coeff_reverse]
    exact hh _
  have hhy_2 : (q.reverse.map σ).eval y⁻¹ = 0 := by
    rw [eval_map]
    have h1 := (eval₂_reverse_eq_zero_iff σ y q).2 (by rwa [eval_map] at hy)
    simpa [invOf_eq_inv] using h1
  have hb := root_separation_bound_instance K σ q.reverse h hr r_exists y⁻¹ (inv_ne_zero hy0) hhy_2
  have hpos : 0 < ((q.reverse.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [norm_inv, one_div, inv_le_inv₀ hpos hy'] at hb
  have total_coeff_degree : (q.reverse.natDegree : ℝ) + 1 ≤ (q.natDegree : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (reverse_natDegree_le q) 1
  calc ‖y‖ ≤ _ := hb
    _ ≤ _ := by gcongr

theorem nonvanishing_beyond_height_bound {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, log_height_single_element (q.coeff i) ≤ h) {x : ℝ}
    (hx : ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) < x) :
    q.eval₂ σ (x : ℂ) ≠ 0 := by
  intro h0
  have h1 := height_bound_on_algebraic_conjugate σ hq hh (y := (x : ℂ)) (by rwa [eval_map])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self x]

theorem height_bound_of_determinant_construction {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D₀ h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (j : K)
    (hc : ∀ i, log_height_single_element ((c i).eval j) ≤ h) :
    log_height_single_element ((resultant_discriminant_poly D₀ c e).eval j) ≤
      bound_N_T_hA ((2 * linear_bound_s_D0 s D₀) ^ s) (bound_s_D0 s D₀) (bound_s_m_D0_h s m D₀ h) := by
  rw [eval_coefficient_identity]
  have hH := (determinant_height_degree_bound_instance K (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (bound_s_D0 s D₀)
    (bound_s_m_D0_h s m D₀ h) (matrix_from_recursive_polys D₀ (fun i => (c i).eval j) e)
    (matrix_entry_degree_bound_exponential_and_computability_lemmas D₀ _ e) (coefficient_height_bound_recursive_polys D₀ h _ e he hc)).1
  have hcard : Fintype.card (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) = (2 * linear_bound_s_D0 s D₀) ^ s := by simp
  rw [hcard] at hH
  exact hH _ _

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
