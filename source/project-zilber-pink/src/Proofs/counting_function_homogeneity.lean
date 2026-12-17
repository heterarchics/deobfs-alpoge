import Proofs.root_height_complexity_bound
import Proofs.monomial_degree_bound

namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

def combined_counting_function (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem homogeneous_under_injective_map {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem monic_homogeneous_degree_structure.monic_preserved_under_field_map {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_degree_structure a N G) (φ : R →+* K) : complex_structure_matrix a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem witt_map_commutes_with_polynomial_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (positive_valuation_set p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduce_mod_p_witt σ G = G.map (MvPolynomial.map (quotient_is_reduced.comp σ)) := by
  rw [reduce_mod_p_witt, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem combined_satisfies_property {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : p_adic_gcd_degree_bound_statement cg) (hi : p_adic_irreducibility_statement ci) :
    p_adic_factorization_statement (combined_counting_function cg ci) := by
  intro a N d F _ _ hd lie_subalgebra_carrier_condition α₁ β₁ h_aux_6 Λ hΛ h_ring h_nonvanishing_3 height_zero_one_bound_2 power_series_homogenized_eval nonvanishing_persists_2 h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  obtain ⟨eval_permuted_u_factorization, h_eval_factorization, h_factor, h_final_component⟩ := hg a N d F hd lie_subalgebra_carrier_condition α₁ β₁ h_aux_6 Λ hΛ h_ring h_nonvanishing_3 height_zero_one_bound_2 power_series_homogenized_eval nonvanishing_persists_2 h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  obtain ⟨Ei, h_eisenstein_data, height_bound_3, obtain_ei⟩ := hi a N d F hd lie_subalgebra_carrier_condition α₁ β₁ h_aux_6 Λ hΛ h_ring h_nonvanishing_3 height_zero_one_bound_2 power_series_homogenized_eval
  refine ⟨eval_permuted_u_factorization * Ei, mul_ne_zero h_eval_factorization h_eisenstein_data, ?_, fun p _ σ h_mul_ne_zero_2 hkp => ?_⟩
  · calc one_le_pow_2 (eval_permuted_u_factorization * Ei) ≤ one_le_pow_2 eval_permuted_u_factorization + one_le_pow_2 Ei := height_bound_monomial_system.p_adic_mul_le_add _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add h_factor height_bound_3
      _ = (combined_counting_function cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [combined_counting_function, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ eval_permuted_u_factorization := fun h => h_mul_ne_zero_2 (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => h_mul_ne_zero_2 (dvd_mul_of_dvd_right h eval_permuted_u_factorization)
    have is_homogeneous_2 : h_aux_6.IsHomogeneous (a - 1) :=
      homogeneous_under_injective_map (IsFractionRing.injective (𝓞 F) F) h_nonvanishing_3.is_homogeneous_2
    refine ⟨h_nonvanishing_3.a1, h_nonvanishing_3.N2, ?_, is_homogeneous_2.map _, obtain_ei p σ hpi hkp, h_final_component p σ hpg hkp⟩
    rw [witt_map_commutes_with_polynomial_map]
    exact h_ring.monic_preserved_under_field_map _

end bounded_height_framework.D
