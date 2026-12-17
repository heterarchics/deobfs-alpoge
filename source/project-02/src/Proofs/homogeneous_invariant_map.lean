import Proofs.hensel_dvr_implications

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.discriminant_invariant_scaling
open integral_covering_and_lifting

theorem v_map_scalar_mul {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {K : Type} [Field K]
    (a : K) (G : quotient_etale_pderiv_vanishing K) : gen_element_of_index_schanuel_main_existence Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * gen_element_of_index_schanuel_main_existence Δ G := by
  unfold gen_element_of_index_schanuel_main_existence
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← total_coeff_degree]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem v_map_nonzero_homogeneous {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ)
    {K : Type} [Field K] [CharZero K] (G : quotient_etale_pderiv_vanishing K) (hG : G.IsHomogeneous δ) (hs : nonzero_solution_implies_nonvanishing_jacobian G) :
    gen_element_of_index_schanuel_main_existence Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have is_unit_preserved_under_ring_map : gen_element_of_index_schanuel_main_existence Δ (map (algebraMap K L) G) = algebraMap K L (gen_element_of_index_schanuel_main_existence Δ G) := by
    unfold gen_element_of_index_schanuel_main_existence
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, log_height_eq_2⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [is_unit_preserved_under_ring_map, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun log_height_eq_2 i
    simp only [braid_vector, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have h_delta_nonneg : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left h_delta_nonneg

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.discriminant_invariant_scaling
