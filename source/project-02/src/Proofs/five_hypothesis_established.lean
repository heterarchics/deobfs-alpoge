import Proofs.adjoin_degree_finiteness
import Proofs.bivariate_polynomial_evaluation

namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation IntermediateField polynomial_evaluation_bounds_3

theorem five_hypothesis_theorem_established : theorem_with_five_hypotheses := by
  intro L hP h_product_bound_6 _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, h_log_height_bound_15, h_min_spec⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := h_product_bound_6 ℂ C.K C.z G n C.top hG h_log_height_bound_15 h_min_spec
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold two_generator_field_structure.submodule_of_sub
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (q_cross_term D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (q_cross_term D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := aeval_poly_degree_bound L hP C.z n hz D (fun m => y (true, m))
    have h3 := aeval_poly_degree_bound L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have h_adjoin_eq_top_3 : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have h_adjoin_top_4 : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact h_adjoin_eq_top_3
    have h_n_le_d : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := ratio_def L hP hj h_adjoin_eq_top_3 n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨implies_real_condition, h_y_pow_ne_zero⟩ := existence_of_interpolating_coefficients C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨h_poly_exists_4, h_directed⟩ := existence_of_interpolating_coefficients C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (implies_real_condition b.2) (h_poly_exists_4 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (q_cross_term D implies_real_condition) / MvPolynomial.aeval C.z (q_cross_term D h_poly_exists_4)
      rw [h_y_pow_ne_zero, h_directed]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := ratio_def L hP hj h_adjoin_top_4 n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨implies_real_condition, h_y_pow_ne_zero⟩ := existence_of_interpolating_coefficients C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨h_poly_exists_4, h_directed⟩ := existence_of_interpolating_coefficients C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (implies_real_condition b.2) (h_poly_exists_4 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (q_cross_term D implies_real_condition) / MvPolynomial.aeval C.z (q_cross_term D h_poly_exists_4)
      rw [h_y_pow_ne_zero, h_directed]; exact hfeq

end bounded_height_framework.algebraic_independence_bounding
