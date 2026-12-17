module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace shear_algebra_homomorphism

theorem monomial_as_x1_pow_aeval (m : Fin 2 →₀ ℕ) (a : ℚ) :
    (monomial m a : lie_adjoint_and_bilinear_forms) = X 1 ^ m 1 * Polynomial.aeval (X 0) (Polynomial.monomial (m 0) a) := by
  have hm : m = Finsupp.single 1 (m 1) + Finsupp.single 0 (m 0) :=
    Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, X_pow_eq_monomial,
    C_mul_monomial, monomial_mul_monomial, mul_one, one_mul, ← hm]

theorem weighted_coeff_extraction (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (m : Fin 2 →₀ ℕ) (hm : wt lam m = μ) :
    (of_option f lam μ).coeff (m 0) = f.coeff m := by
  unfold of_option
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hb main_result_assembled_ultrametric_germ_davenport
    split_ifs with h
    · exfalso
      apply main_result_assembled_ultrametric_germ_davenport
      have hw := (Finset.mem_filter.mp hb).2
      unfold wt at hw hm
      rw [h] at hw
      have h1 : (b 1 : ℚ) = m 1 := by linarith
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h, by exact_mod_cast h1⟩)
    · rfl
  · intro hm'
    split_ifs with h
    · by_contra hc
      exact hm' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hm⟩)
    · rfl

theorem degree_threshold_bound (f : lie_adjoint_and_bilinear_forms) (lam : ℚ) (htop : good_configuration_coupling_entropy_bounds f lam 2) (is_homogeneous_2 : 0 < lam)
    (pred_trace : (of_option f lam 2).natTrailingDegree = 0) :
    ∃ (c : ℚ) (b g : Polynomial ℚ), c ≠ 0 ∧
      f = C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g := by
  obtain ⟨hle, m₀, hm₀, hwt⟩ := htop
  have h2 : wt lam (Finsupp.single 1 2) = 2 := by simp [wt]
  have hc : f.coeff (Finsupp.single 1 2) ≠ 0 := by
    have kernel_nonzero : of_option f lam 2 ≠ 0 := by
      intro h0
      have h := weighted_coeff_extraction f lam 2 m₀ hwt
      rw [h0, Polynomial.coeff_zero] at h
      exact (mem_support_iff.mp hm₀) h.symm
    have h := weighted_coeff_extraction f lam 2 _ h2
    have hz : (Finsupp.single (1 : Fin 2) 2) 0 = 0 := by simp
    rw [hz] at h
    rcases Polynomial.natTrailingDegree_eq_zero.mp pred_trace with h' | h'
    · exact absurd h' kernel_nonzero
    · rwa [h] at h'
  have hsup : ∀ m ∈ f.support, m 1 ≤ 2 ∧ (m 1 = 2 → m 0 = 0) := by
    intro m hm
    have h := hle m hm
    unfold wt at h
    have h0 : (0 : ℚ) ≤ (m 0 : ℚ) * lam := mul_nonneg (Nat.cast_nonneg _) is_homogeneous_2.le
    refine ⟨by exact_mod_cast (show (m 1 : ℚ) ≤ 2 by linarith), fun h1 => ?_⟩
    rw [h1] at h
    push_cast at h
    by_contra kernel_nonzero
    have hpos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.pos_of_ne_zero kernel_nonzero
    have := mul_pos hpos is_homogeneous_2
    linarith
  refine ⟨f.coeff (Finsupp.single 1 2),
    ∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m),
    ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      Polynomial.monomial (m 0) (f.coeff m), hc, ?_⟩
  have hA : ∑ m ∈ f.support.filter (fun m => m 1 = 1), monomial m (f.coeff m) =
      X 1 * Polynomial.aeval (X 0)
        (∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomial_as_x1_pow_aeval, (Finset.mem_filter.mp hm).2, pow_one]
  have hB : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      monomial m (f.coeff m) = Polynomial.aeval (X 0)
        (∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
          Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomial_as_x1_pow_aeval, (Finset.mem_filter.mp hm).2, pow_zero, one_mul]
  have hC : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => ¬ m 1 = 0),
      monomial m (f.coeff m) = C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
    rw [C_mul_X_pow_eq_monomial]
    refine Finset.sum_eq_single _ (fun m hm kernel_nonzero => ?_) (fun hn => ?_)
    · exfalso
      apply kernel_nonzero
      simp only [Finset.mem_filter] at hm
      obtain ⟨⟨h_mem_filter_2, h1⟩, h0⟩ := hm
      obtain ⟨exponential_inverse_for_level_two, h_inverse⟩ := hsup m h_mem_filter_2
      have h12 : m 1 = 2 := by omega
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [h_inverse h12], by simp [h12]⟩)
    · exfalso
      exact hn (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, by simp⟩, by simp⟩)
  conv_lhs => rw [f.as_sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun m => m 1 = 1),
    ← Finset.sum_filter_add_sum_filter_not (f.support.filter fun m => ¬ m 1 = 1)
      (fun m => m 1 = 0)]
  rw [hA, hB, hC]
  ring

def eval_succ_poly (D : lie_adjoint_and_bilinear_forms) : lie_adjoint_and_bilinear_forms →ₐ[ℚ] lie_adjoint_and_bilinear_forms := aeval ![X 0, X 1 + D]

theorem shear_alg_hom_X0 (D : lie_adjoint_and_bilinear_forms) : eval_succ_poly D (X 0) = X 0 := by simp [eval_succ_poly]

theorem shear_alg_hom_X1 (D : lie_adjoint_and_bilinear_forms) : eval_succ_poly D (X 1) = X 1 + D := by simp [eval_succ_poly]

theorem shear_alg_hom_C (D : lie_adjoint_and_bilinear_forms) (r : ℚ) : eval_succ_poly D (C r) = C r := by simp [eval_succ_poly, algebraMap_eq]

theorem shear_alg_hom_fixes_aeval_X0 (D : lie_adjoint_and_bilinear_forms) (p : Polynomial ℚ) :
    eval_succ_poly D (Polynomial.aeval (X 0) p) = Polynomial.aeval (X 0) p := by
  rw [← Polynomial.aeval_algHom_apply, shear_alg_hom_X0]

theorem shear_alg_hom_comp_inverse (d : Polynomial ℚ) :
    (eval_succ_poly (Polynomial.aeval (X 0) d)).comp (eval_succ_poly (Polynomial.aeval (X 0) (-d))) =
      AlgHom.id ℚ lie_adjoint_and_bilinear_forms := by
  refine algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, shear_alg_hom_X0]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, shear_alg_hom_X1, map_add, shear_alg_hom_fixes_aeval_X0, map_neg]
    ring

theorem eval_aeval_commutes_linear_map_algebra (z : Fin 2 → ℚ) (p : Polynomial ℚ) :
    eval z (Polynomial.aeval (X 0) p) = p.eval (z 0) := by
  have h := Polynomial.aeval_algHom_apply (aeval z : lie_adjoint_and_bilinear_forms →ₐ[ℚ] ℚ) (X 0) p
  rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [← coe_aeval_eq_eval]
  exact h.symm

theorem is_adic_complete_span_p (c : ℚ) (b g : Polynomial ℚ) (hc : c ≠ 0) :
    quadratic_in_one_variable_form (C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g) := by
  set d : Polynomial ℚ := Polynomial.C (2 * c)⁻¹ * (b - Polynomial.C (b.eval 0)) with hd
  have h2 : (2 : Polynomial ℚ) * Polynomial.C c * Polynomial.C (2 * c)⁻¹ = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hc), map_one]
  have hb : b = Polynomial.C (b.eval 0) + 2 * Polynomial.C c * d := by
    rw [hd]
    linear_combination -(b - Polynomial.C (b.eval 0)) * h2
  have hB : Polynomial.aeval (X 0 : lie_adjoint_and_bilinear_forms) b =
      C (b.eval 0) + 2 * C c * Polynomial.aeval (X 0) d := by
    conv_lhs => rw [hb]
    simp only [map_add, map_mul, Polynomial.aeval_C, map_ofNat, algebraMap_eq]
  have moller_character_formula : d.eval 0 = 0 := by simp [hd]
  let σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms := AlgEquiv.ofAlgHom (eval_succ_poly (Polynomial.aeval (X 0) (-d)))
    (eval_succ_poly (Polynomial.aeval (X 0) d)) (by simpa using shear_alg_hom_comp_inverse (-d)) (shear_alg_hom_comp_inverse d)
  have hσ : ∀ p, σ p = eval_succ_poly (Polynomial.aeval (X 0) (-d)) p := fun _ => rfl
  refine ⟨σ, c, b.eval 0, g + Polynomial.C c * d ^ 2 - b * d, ?_, ?_⟩
  · simp only [half_module, hσ, shear_alg_hom_X0, shear_alg_hom_X1, ev, map_add, eval_X, eval_aeval_commutes_linear_map_algebra]
    simp [moller_character_formula]
  · rw [hσ]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, shear_alg_hom_C, shear_alg_hom_X1, shear_alg_hom_fixes_aeval_X0,
      Polynomial.aeval_C, algebraMap_eq]
    rw [hB]
    ring

end shear_algebra_homomorphism

theorem trailing_degree_zero_case_result : trailing_degree_zero_case := by
  intro f lam htop is_homogeneous_2 pred_trace
  obtain ⟨c, b, g, hc, rfl⟩ := shear_algebra_homomorphism.degree_threshold_bound f lam htop is_homogeneous_2 pred_trace
  exact shear_algebra_homomorphism.is_adic_complete_span_p c b g hc

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
