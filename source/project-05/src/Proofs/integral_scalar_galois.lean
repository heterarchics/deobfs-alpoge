import Proofs.valuation_poly_annihilation
import Proofs.valuation_norm_bounds
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure valuation_ring_specialization_property MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
namespace valuation_norm_bounds_2

theorem univariate_coeff_via_unique_alg_equiv (H : MvPolynomial Unit ℤ) (j : ℕ) :
    (uniqueAlgEquiv ℤ Unit H).coeff j = H.coeff (Finsupp.single () j) := by
  induction H using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = Finsupp.single () j
    · subst h
      simp
    · have h' : d default ≠ j := fun h' => h (Finsupp.ext fun u => by cases u; simpa using h')
      simp [h, h']
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, hP, hQ]
    rfl

theorem integral_scalar_existence {E : Type} [Field E] {g : ℕ} {t : E} (h : bounded_algebraic_dependence g fun _ : Unit => t) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ 2 ^ g ∧ IsIntegral ℤ (c • t) := by
  obtain ⟨H, h_alg_indep_apply, ⟨-, hHs⟩, h_def_eq⟩ := h
  set P := uniqueAlgEquiv ℤ Unit H
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 h_alg_indep_apply
  have h_bound_41 : Polynomial.aeval t P = 0 := by
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
    exact h_def_eq
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP0, ?_, isIntegral_leadingCoeff_smul (p := P) (x := t) h_bound_41⟩
  rw [Polynomial.leadingCoeff, univariate_coeff_via_unique_alg_equiv]
  refine le_trans ?_ hHs
  by_cases hm : Finsupp.single () P.natDegree ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

end valuation_norm_bounds_2

open valuation_norm_bounds_2 in
theorem prime_valuation_galois_condition : valuation_norm_bounds_2 := by
  intro G G' left_kernel_of_one_minus_eps g k E _ _ _ _ _ V hV
  have hG : 2 * 2 ^ g ≤ G' g := by
    have h1 : 2 * 2 ^ g ≤ (g + 2) ^ (g + 2) :=
      calc 2 * 2 ^ g ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    exact h1.trans ((left_kernel_of_one_minus_eps.1.2 g).trans ((left_kernel_of_one_minus_eps.1.G_le_f_omega g).trans (by simpa using left_kernel_of_one_minus_eps.2 g)))
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] alg_closure_Q := IsAlgClosure.equiv ℚ E alg_closure_Q
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ g) (pow_ne_zero _ two_ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let eA : alg_closure_Q →+* PadicAlgCl p := (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] PadicAlgCl p).toRingHom
  let exponential_bound_k_bounded_field_degree_framework := eA.comp (φ : E →+* alg_closure_Q)
  refine ⟨p, unit_ball_valuation_subring exponential_bound_k_bounded_field_degree_framework, hp, g.lt_two_pow_self.trans hlo, hhi.trans hG, ?_, fun t ht => ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [valuation_lt_one_iff_norm_lt_one_padic_valuation_subring_and_galois_automorphisms, map_natCast]
    exact padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd.2 dvd_rfl
  · obtain ⟨c, hc0, hcg, hci⟩ := integral_scalar_existence (hV.2 t ht)
    have := integral_element_norm_le_one_galois_automorphisms_alg_closure (hci.map exponential_bound_k_bounded_field_degree_framework.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, small_integer_norm_one p hc0 (hcg.trans_lt hlo), one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hqp, hσ⟩ := exists_frobenius_approximation_valuation_norm_bounds_2 F exponential_bound_k_bounded_field_degree_framework
    refine ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ?_, contracting_map_condition exponential_bound_k_bounded_field_degree_framework _ q hσ⟩
    rwa [Module.finrank_mul_finrank ℚ k F]
  · exact fixed_valuation_values_finite_bound F φ eA

end valuation_height_bounds_4.derivation_height_main
