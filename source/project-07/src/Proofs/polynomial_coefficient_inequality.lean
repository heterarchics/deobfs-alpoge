module
public import Proofs.separation_bound_polynomial
public import Proofs.iterated_deriv_expansion

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial

theorem polynomial_coefficient_inequality_holds : polynomial_coefficient_inequality_hilbert_irreducibility_main := by
  classical
  intro F k e hk he hF main_conjunction_third_group_holds
  obtain ⟨mk, main_conjunction_third_group_holds, h_kernel_nonzero_2, lift_result⟩ := main_conjunction_third_group_holds
  set h := (pderiv 0)^[k - 2] F with hh
  set mt : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 k with hmt
  have h_degree_bound_2 : mt 0 = 2 := by simp [hmt]
  have mt_eq_k : mt 1 = k := by simp [hmt]
  have hshift : ∀ m : Fin 2 →₀ ℕ, (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 0 = m 0 + (k - 2) ∧
      (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 1 = m 1 := by
    intro m; simp
  have hsupp : ∀ m ∈ h.support, (m 0 + m 1 ≤ k + 1 ∧ ¬ (m 0 = 1 ∧ m 1 = k)) ∨ m = mt := by
    intro m hm
    obtain ⟨r, -, hc⟩ := separation_bound_geom_sum.iterated_partial_derivative_coeff_formula (k - 2) F m
    have isderm_implies_homogeneity : m + Finsupp.single 0 (k - 2) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [hc, h0, zero_mul]
    obtain ⟨h1, h2⟩ := hF _ isderm_implies_homogeneity
    obtain ⟨a0, a1⟩ := hshift m
    rw [a0, a1] at h1 h2
    rcases h1 with h1 | ⟨h1, h_coeff_eq_5⟩
    · left; omega
    · right; ext i; fin_cases i <;> simp [hmt] <;> omega
  have hmem : mt ∈ h.support := by
    obtain ⟨r, hr, hc⟩ := separation_bound_geom_sum.iterated_partial_derivative_coeff_formula (k - 2) F mt
    have h_step_result : mt + Finsupp.single 0 (k - 2) = mk := by
      ext i; fin_cases i <;> simp [hmt] <;> omega
    rw [MvPolynomial.mem_support_iff] at main_conjunction_third_group_holds ⊢
    rw [hc, h_step_result]
    exact mul_ne_zero main_conjunction_third_group_holds hr
  obtain ⟨C, spectrum_map_comp, hC⟩ := separation_bound_geom_sum.separation_bound_main k (h.coeff mt) (MvPolynomial.mem_support_iff.mp hmem)
    ((h.support.erase mt).filter fun m => m 0 = 0) ((h.support.erase mt).filter fun m => ¬ m 0 = 0)
    h.coeff (fun m => m 0) (fun m => m 1)
    (fun m hm => MvPolynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
    (by
      intro m hm m' hm' h1
      have h0 := (Finset.mem_filter.mp hm).2
      have k_nonneg := (Finset.mem_filter.mp hm').2
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [h0, k_nonneg]
      · exact h1)
    (by
      intro m hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_filter.mp hm
      obtain ⟨kernel_nonzero, hms⟩ := Finset.mem_erase.mp hm1
      rcases hsupp m hms with h1 | h1
      · exact ⟨by omega, h1⟩
      · exact absurd h1 kernel_nonzero)
    he
  refine ⟨C, spectrum_map_comp, fun B σ G s t hB sigma_b_ne_zero hσ hG hs ht h_cone_admissibility =>
    hC B σ G s t hB sigma_b_ne_zero hσ hG hs ht fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_cone_admissibility i
  refine ⟨h1, h2, h3, h4, ?_⟩
  have boolean_component_weight := separation_bound_geom_sum.eval_two_var_split_by_m h hmem (s i) (t i)
  rw [h_degree_bound_2, mt_eq_k] at boolean_component_weight
  rw [boolean_component_weight] at h5
  exact h5

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
