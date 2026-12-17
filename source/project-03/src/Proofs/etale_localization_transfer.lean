module
public import Proofs.vanishing_lift_ideals
import Proofs.integral_closure_localization_3
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem function_exceeds_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem function_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem one_isDiv {σ : Type} (b : ℕ) : main_estimates_and_descent b (1 : MvPolynomial σ ℤ) := by
  have h := (bounded_poly_closure_properties_holds σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem triple_product_satisfies_property {b : ℕ} (hb : 3 ≤ b) :
    main_estimates_and_descent b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, main_estimates_and_descent 1 (X i : MvPolynomial (Fin 3) ℤ) := (bounded_poly_closure_properties_holds (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (bounded_poly_closure_properties_holds (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (bounded_poly_closure_properties_holds (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (bounded_poly_closure_properties_holds (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem subsingleton_ring_hom_etale {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open integral_closure_localization in
private theorem etale_localization_transfer {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (aeval_homogeneous_scaling_span_integrality_transcendence : Function.Injective (v ∘ e) → Algebra.FormallySmooth (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) →
      Algebra.Smooth (ring_closure_with_inverse N (v ∘ e)) (adjoin_alg_with_inv v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have alpha_is_integral : (poly_ring_hom_to_subring v e t a.natAbs).Etale := (etale_iff_localized_ring_hom v e t I hI a ha hu).1 het
  have hinj := etale_implies_aeval_injective v e t a.natAbs alpha_is_integral
  have finite_place_injective : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := formally_etale_from_etale_and_injective v e t a.natAbs alpha_is_integral hinj
  have := aeval_homogeneous_scaling_span_integrality_transcendence finite_place_injective inferInstance
  have hU := formally_unramified_transfer_integral_closure_localization v e t N
  have jacobian_nondegenerate : Algebra.Etale (ring_closure_with_inverse N (v ∘ e)) (adjoin_alg_with_inv v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : poly_ring_hom_to_subring v e t N = (algebraMap (ring_closure_with_inverse N (v ∘ e)) (adjoin_alg_with_inv v e t N)).comp (poly_ring_hom_to_adjoin_subring v e N) :=
    mv_polynomial_int_ring_hom_ext fun i => Subtype.ext (by
      change (poly_ring_hom_to_subring v e t N (X i) : K) = (poly_ring_hom_to_adjoin_subring v e N (X i) : K)
      rw [poly_ring_hom_cast_eq_aeval, adjoin_ring_hom_cast_eq_aeval])
  have hθ : (poly_ring_hom_to_subring v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (adjoin_ring_hom_etale v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 jacobian_nondegenerate)
  exact (etale_iff_localized_ring_hom v e t I hI (N : ℤ) hN' hu).2 hθ

theorem etale_localization_multivariate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s B : ℕ} (hP : problem_structure P s) (hsB : s ≤ B) (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (h_bound_91 : ∀ f, main_estimates_and_descent B (W f)) (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    (h_param_power_bound : ∀ E, main_estimates_and_descent B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n))
    (h_linear_le_tower : ∀ k, main_estimates_and_descent B (ch k))
    (h_scaled_weight : ∀ f, (W f).IsWeightedHomogeneous P.action_2 (dimension_formula_g g))
    (h_derivative_extension : ∀ E, (D E).IsWeightedHomogeneous P.action_2 (g + 2))
    (obtain_cover_2 : ∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : extended_domain_as_option g => algebraMap P.scaled_difference
      (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (f i)))) : MvPolynomial (extended_domain_as_option g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have h_intro_var_52 : size_bound_class.number_field_p_adic_transfer G := hT.1.1.2.1
  have hSA : smoothness_transfer_bounded_integral_presentation G := hT.2.2.2.2.2.1
  let v : P.witt_polynomial_data_index_type → complex_extension_type g := fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)
  have hI : ∀ p, p ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ↔ aeval v p = 0 := by
    intro p
    rw [P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, ← integral_closure_localization.ring_hom_commutes_with_aeval_gaussian_theta_transformations (fraction_ring_lift_to_target g) P.eval_map_cyclotomic_quotient_ring_construction p,
      map_eq_zero_iff _ (fraction_ring_lift_to_target g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact subsingleton_ring_hom_etale _
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, adjoin_subalgebra, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.proper_morphism_finite_affine_cover cone_satisfaction_2.2.2.2.1 cone_satisfaction_2.2.2.2.2.1
    cone_satisfaction_2.2.2.2.2.2.2.2.1 hc W h_scaled_weight hW D h_derivative_extension hD ch obtain_cover_2 hch
  refine etale_localization_transfer v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.homogeneous_vanishing_ideal_matrix_quadratic_forms hI hu a ha (het k f E)
    N valuation_bound_submodule_2 fun hinj bilinear_form_sub_left => ?_
  obtain ⟨τ, _, y, hy, bounded_submodule_family⟩ := hP.sized
  let lie_algebra_map_structure : alg_indep_data_algebraic_independence_bounding := { K := complex_extension_type g, τ := τ, y := y, indep := hy }
  have h_bound_ge : B < G B := function_exceeds_bound hG B
  have h_iso : G B ≤ G (G B) := hG.1 h_bound_ge.le
  have h4 : 4 ≤ G B := function_lower_bound hG B
  have hcard : card P.witt_polynomial_data_index_type ≤ s := by
    have := bounded_submodule_family.2.1
    rw [card_sum] at this
    omega
  have complex_sign_to_zmod2 : ∀ l, bounded_dependence_with_constant B y (v l) := fun l => approx_bound_monotone_degree hsB (bounded_submodule_family.2.2 (Sum.inl l))
  have group_convolution_form : ∀ F : MvPolynomial P.witt_polynomial_data_index_type ℤ, main_estimates_and_descent B F → bounded_dependence_with_constant (G B) y (aeval v F) := fun F hF =>
    (h_intro_var_52 lie_algebra_map_structure B P.witt_polynomial_data_index_type).1 v (aeval v F) complex_sign_to_zmod2 ⟨F, 1, hF, one_isDiv B, by simp, by simp⟩
  have hinv : bounded_dependence_with_constant (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (h_intro_var_52 lie_algebra_map_structure (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, one_isDiv _, triple_product_satisfies_property (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [group_convolution_form _ (h_linear_le_tower k), group_convolution_form _ (h_param_power_bound E), group_convolution_form _ (h_bound_91 f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA lie_algebra_map_structure (G (G B)) (extended_domain_as_option g) (Option P.witt_polynomial_data_index_type) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ bilinear_form_sub_left N valuation_bound_submodule_2 hN
  · exact le_trans bounded_submodule_family.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact approx_bound_monotone_degree (by omega) (complex_sign_to_zmod2 _)
  · exact le_trans bounded_submodule_family.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact approx_bound_monotone_degree (by omega) (complex_sign_to_zmod2 l)

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
