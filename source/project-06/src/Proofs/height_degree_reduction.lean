import Proofs.height_mul_bound
import Proofs.homogeneous_witt_degree_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

private theorem height_mul_le_add_height_bounds_and_polynomial_evaluation {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  unfold log_house
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem reduce_mod_p_preserves_degree {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* witt_vector_over_Zp p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_degree_structure a N G) :
    monic_homogeneous_degree_condition a N (reduce_mod_p_witt σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [reduce_mod_p_witt, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [reduce_mod_p_witt, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map witt_vector_constant_coeff

theorem irreducible_gcd_combine_holds : irreducible_gcd_combine := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, h_approx_condition, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, h_prob_indep_bound, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero h_approx_condition h_prob_indep_bound, ?_, fun p _ σ hu hp => ?_⟩
  · have := height_mul_le_add_height_bounds_and_polynomial_evaluation E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, reduce_mod_p_preserves_degree σ hD.form, (hD.data.is_homogeneous_2.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem auxiliary_polynomial_condition_combined_holds : auxiliary_polynomial_condition_def sum_of_two_pow24_bounds :=
  irreducible_gcd_combine_holds _ _ irreducible_polynomial_condition_holds gcd_degree_bound_condition_lemma

end bounded_height_framework.algebraic_number_theory_minkowski
