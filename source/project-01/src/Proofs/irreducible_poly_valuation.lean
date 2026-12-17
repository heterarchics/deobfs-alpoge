import Mathlib
import Proofs.derivation_extension_norms
import Proofs.valuation_integral_closure_4
import Proofs.integrality_valuation_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.norm_valuation_estimates

open Polynomial

theorem comp_const_mul_X_coeff_norm_valuation_estimates {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem irreducible_poly_valuation_bound {sum_lo_sq_times slash_automatic_continuation_factor : Type} [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field slash_automatic_continuation_factor]
    [Algebra sum_lo_sq_times slash_automatic_continuation_factor] {σ : slash_automatic_continuation_factor} (hK : FiniteDimensional (IntermediateField.adjoin sum_lo_sq_times {σ}) slash_automatic_continuation_factor)
    (A : Subalgebra sum_lo_sq_times slash_automatic_continuation_factor) (hA : A = Algebra.adjoin sum_lo_sq_times {σ})
    {lattice_structure : Type} [CommRing lattice_structure] [IsDomain lattice_structure] [UniqueFactorizationMonoid lattice_structure]
    (ι : lattice_structure →+* A) (hι : Function.Injective ι)
    (Z : Submonoid lattice_structure) (morphism_evaluation_at_points : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : lattice_structure, ι x = ι d * a)
    (P : lattice_structure[X]) (hP : Irreducible P) (total_coeff_degree : 1 ≤ P.natDegree) (φ : slash_automatic_continuation_factor)
    (hφ : aeval φ (P.map ι) = 0) (N : lattice_structure)
    (hN : ∀ (v : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := sum_lo_sq_times) σ v π →
      0 < v ((ι N : A) : slash_automatic_continuation_factor) → 0 ≤ v φ) :
    ∃ x y d : lattice_structure, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton sum_lo_sq_times σ⟩ : A) : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin sum_lo_sq_times {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have dual_alg_hom : ∀ d : lattice_structure, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have h_lattice_scaling : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : lattice_structure[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, h_moller, moller_column_decomposition, weighted_summable_submodule, spectrum_map_composition⟩ := hf
      obtain ⟨d2, h_modular_diff, modular_difference_expression_derivative, zmod_two, zmod_two_2⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem h_moller h_modular_diff, mul_ne_zero moller_column_decomposition modular_difference_expression_derivative, C d2 * weighted_summable_submodule + C d1 * zmod_two, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, spectrum_map_composition, zmod_two_2, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, h_d_exists, hd, x, hx⟩ := hlift a
      exact ⟨d, h_d_exists, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have corollary_Q : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have residue_map_compat : ι P.leadingCoeff ≠ 0 := dual_alg_hom _ corollary_Q
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, h_intro_var_16, hle⟩ := Ideal.exists_le_maximal _ hI
    have h_not_in_p_2 : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d h_d_exists hd hmem =>
      h_intro_var_16.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (morphism_evaluation_at_points d h_d_exists hd))
    have ideal_in_p : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have lc_in_prime : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, h_deformation⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have h_mem_iff_dvd : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← h_deformation, Ideal.mem_span_singleton]
    have pi_ne_zero_2 : π ≠ 0 := by
      rintro h0
      have := (h_mem_iff_dvd _).1 lc_in_prime
      rw [h0, zero_dvd_iff] at this
      exact residue_map_compat this
    have h_prime_pi : Prime π := (Ideal.span_singleton_prime pi_ne_zero_2).1 (h_deformation ▸ h_intro_var_16.isPrime)
    have pi_mem_prime : π ∈ 𝔭 := (h_mem_iff_dvd π).2 dvd_rfl
    have hp_w : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have h_index_to_var : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have h_is_integral_2 : IsIntegral A (((ι P.leadingCoeff : A) : slash_automatic_continuation_factor) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [h_index_to_var, Algebra.smul_def] at this
    obtain ⟨j, c, h_quotient_eq_3, he⟩ := WfDvdMonoid.max_power_factor residue_map_compat h_prime_pi.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact h_quotient_eq_3 (dvd_zero π)
    have h_c_not_in_p : c ∉ 𝔭 := fun h => h_quotient_eq_3 ((h_mem_iff_dvd c).1 h)
    have hθ : IsIntegral A ((c : slash_automatic_continuation_factor) * φ) := by
      have h := integrality_from_valuation_bound_norm_valuation_estimates hK (y := (c : slash_automatic_continuation_factor) * φ) (by
        intro v π' ratio_le_sum_cross
        have hAn : ∀ x : A, 0 ≤ v (x : slash_automatic_continuation_factor) := fun x =>
          elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_adjoin_valuation_nonnegativity_and_derivations v σ ratio_le_sum_cross.1 ratio_le_sum_cross.2.1 (hA ▸ x.2)
        by_cases h_val_ne_zero : 0 < v (π : slash_automatic_continuation_factor)
        · have h_weight_cond_3 : 0 < v ((ι N : A) : slash_automatic_continuation_factor) := by
            obtain ⟨a, ha⟩ := (h_mem_iff_dvd _).1 ideal_in_p
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le h_val_ne_zero (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' ratio_le_sum_cross h_weight_cond_3)
        · have cons_le_sum_pairs : v (π : slash_automatic_continuation_factor) = 0 := le_antisymm (not_lt.1 h_val_ne_zero) (hAn π)
          have h1 := elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_integral_elements v A (fun x hx => hAn ⟨x, hx⟩) h_is_integral_2
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, cons_le_sum_pairs, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have h_nonzero_points_sum : aeval ((c : slash_automatic_continuation_factor) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A slash_automatic_continuation_factor) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ h_nonzero_points_sum
    have hm0 : minpoly A ((c : slash_automatic_continuation_factor) * φ) ≠ 0 := minpoly.ne_zero hθ
    have h_degree_bound_20 : 0 < (minpoly A ((c : slash_automatic_continuation_factor) * φ)).natDegree := minpoly.natDegree_pos hθ
    have h_monic_4 : (minpoly A ((c : slash_automatic_continuation_factor) * φ)).Monic := minpoly.monic hθ
    have zero_character_bounded_denominator : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, hp_w] at this
      omega
    have hsum : (minpoly A ((c : slash_automatic_continuation_factor) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 zero_character_bounded_denominator, ← hq, natDegree_scaleRoots, hp_w]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [comp_const_mul_X_coeff_norm_valuation_estimates, coeff_scaleRoots, coeff_C_mul, hp_w]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hp_w]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : slash_automatic_continuation_factor) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have nat_degree_linear : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, h_moller, moller_column_decomposition, M, hM⟩ := h_lattice_scaling ((minpoly A ((c : slash_automatic_continuation_factor) * φ)).comp (C c * X))
    obtain ⟨d2, h_modular_diff, modular_difference_expression_derivative, Q, hQ⟩ := h_lattice_scaling (q.comp (C c * X))
    obtain ⟨d3, lift_bound_4, h_poly_expr, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : slash_automatic_continuation_factor) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have h_nat_degree_eq_5 : M.natDegree = (minpoly A ((c : slash_automatic_continuation_factor) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (dual_alg_hom d1 moller_column_decomposition),
        natDegree_comp, nat_degree_linear, mul_one]
    have h_aeval_bound_2 : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (dual_alg_hom d2 modular_difference_expression_derivative),
        natDegree_comp, nat_degree_linear, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have hq_bound : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ h_poly_expr))
          rw [natDegree_C] at this; omega
        · have omega1_relation : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at h_nat_degree_eq_5; omega
          have := natDegree_le_of_dvd h' omega1_relation
          omega
      · have h_log_height_nonneg_2 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, comp_const_mul_X_coeff_norm_valuation_estimates] at h5
          exact mul_ne_zero (dual_alg_hom d2 modular_difference_expression_derivative)
            (mul_ne_zero (leadingCoeff_ne_zero.2 zero_character_bounded_denominator) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h h_log_height_nonneg_2
        omega
    have h_smooth_bound : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, h_index_to_var, eq_C_of_natDegree_eq_zero hq_bound, leadingCoeff_mul,
        h_monic_4.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have h_coeff_in_p : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero hq_bound, coeff_mul_C, h_smooth_bound, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ lc_in_prime
      rcases h_intro_var_16.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (h_intro_var_16.isPrime.mem_of_pow_mem _ h3) h_c_not_in_p
    obtain ⟨two_le_W3_two_pow_2, h_lift_bound_2, term_rhfoio, product_triple_homomorphism, h_delta_bound_7⟩ := hlift π
    have h_product_ne_zero_2 : product_triple_homomorphism ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_delta_bound_7
      exact mul_ne_zero (dual_alg_hom two_le_W3_two_pow_2 term_rhfoio) pi_ne_zero_2 h_delta_bound_7.symm
    have h_in_prime : ι product_triple_homomorphism ∈ 𝔭 := by rw [h_delta_bound_7]; exact Ideal.mul_mem_left _ _ pi_mem_prime
    have exists_prime_divisor : ∀ x : lattice_structure, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : lattice_structure, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) h_intro_var_16.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases h_intro_var_16.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, h_tsupport_subset, h_rho_bound_5⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right h_tsupport_subset p, h_rho_bound_5⟩
    obtain ⟨ρ, hρ, triple_homomorphism_bound, h_rho_bound_5⟩ := exists_prime_divisor product_triple_homomorphism h_product_ne_zero_2 h_in_prime
    have rho_divides_coeff : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (h_mem_iff_dvd _).1 (h_coeff_in_p n)
      obtain ⟨eval_composed_with_w_nonzero, lift_nonzero_property, hdn, bounded_nat_quantifier_transfer, hxn⟩ := hlift a
      have h1 : two_le_W3_two_pow_2 * eval_composed_with_w_nonzero * P.coeff n = product_triple_homomorphism * bounded_nat_quantifier_transfer := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, h_delta_bound_7, hxn]; ring
      have h2 : ρ ∣ (two_le_W3_two_pow_2 * eval_composed_with_w_nonzero) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left triple_homomorphism_bound bounded_nat_quantifier_transfer
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply h_not_in_p_2 (two_le_W3_two_pow_2 * eval_composed_with_w_nonzero) (Z.mul_mem h_lift_bound_2 lift_nonzero_property) (mul_ne_zero term_rhfoio hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ h_rho_bound_5
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 rho_divides_coeff
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, h_du_lift, hdu, exp_to_GL, hxu⟩ := hlift u
  obtain ⟨downward_map, hlift_second_component, diagonal_neg_x, scaled_card_term, hxw⟩ := hlift w
  refine ⟨exp_to_GL * downward_map, scaled_card_term * du, du * downward_map, Z.mul_mem h_du_lift hlift_second_component, mul_ne_zero hdu diagonal_neg_x, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι downward_map) * huw

end elliptic_torsion_conjecture.X.norm_valuation_estimates
