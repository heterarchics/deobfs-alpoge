import Proofs.derivation_levi_rule
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
open Matrix MvPowerSeries filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A : Type} [CommRing A]
variable {m : ℕ}
variable {φ₀ : A →+* A} {φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A} (h : frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ) (hp : p.Prime)
include h hp
omit h hp
theorem teichmuller_lift_implies_derivation_extension (fb : teichmuller_lift_step2) : derivation_extension_step3 := fun n l H s => (fb n l H s).compose_bounded_search_witness fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ h_out_component h f f' mapped_G_satisfies_condition => by
  have p_lifts_to_ring := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (pad_prefix h.1) p_lifts_to_ring).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' h_out_component _ φ x' (pad_prefix h.1) p_lifts_to_ring).2 G' f'
  let θ : jacobian_criterion_structure (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A) → sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : jacobian_criterion_structure (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A) (B : Fin k → vec_2 n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, prime_span_is_prime i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← map_ad_map, ← L.ad_smul_linear_bilinear_symplectic_bounds, ← L.ad_finset_sum]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivation_expansion_via_phi h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : jacobian_criterion_structure (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (prime_span_is_prime i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) mapped_G_satisfies_condition
    have e2 := F d
    have g_inverse_lipschitz := F' d
    simp only [derivation_matrix_product_levi] at e1
    simp only [derivation_compatibility_condition_p_adic_valuation_galois_2, RingHom.comp_apply] at e2 g_inverse_lipschitz
    have eventually_property_c_at_top : ∑ i, d (φ (X i)) • (θ (prime_span_is_prime i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (prime_span_is_prime i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using derivation_expansion_via_phi h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [eventually_property_c_at_top]
    simp only [θ]
    replace mapped_G_satisfies_condition : _ = _ := mapped_G_satisfies_condition
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + mapped_G_satisfies_condition * u + Γ.map φ * e2 - g_inverse_lipschitz * Γ - v * mapped_G_satisfies_condition
  have all : ∀ k, ∀ d : jacobian_criterion_structure (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ irrelevant_ideal (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => dvd_lift_of_regular (h.1.1.pow 2) ?_
      have := matrix_mul_subring (I := irrelevant_ideal (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (prime_span_is_prime i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => ideal_mul_power_increments ?_ (phi_preserves_ideal_power h hp (ih _ (partial_derivative_vanishes_on_constants q) i j))
        rw [h.2.2.1, derivation_power_rule_teichmuller_lift_and_adic_derivations]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (col_elem_in_span q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * directional_log_derivative p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (directional_log_derivative p H μ _), diagonal_matrix_product_identity w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (bounded_det_F hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => krull_intersection_zero inferInstance fun k => all k d h0 i j)⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
