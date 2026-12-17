import Proofs.poly_swap_irreducibility_2
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
open MvPolynomial IntermediateField

theorem small {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hu : Transcendental ℂ u)
    [FiniteDimensional ℂ⟮u⟯ K] : ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧
      Q.degreeOf 1 ≤ Module.finrank ℂ⟮u⟯ K := by
  let F := ℂ⟮u⟯
  let w : F := ⟨u, mem_adjoin_simple_self ℂ u⟩
  let φ : Polynomial ℂ →+* F := (Polynomial.aeval w).toRingHom
  letI : Algebra (Polynomial ℂ) F := φ.toAlgebra
  have hcomp : (algebraMap F K).comp (algebraMap (Polynomial ℂ) F) = (Polynomial.aeval u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [RingHom.algebraMap_toAlgebra, φ]
    · simp [RingHom.algebraMap_toAlgebra, φ, w]
  have h_injective_19 : Function.Injective ((algebraMap F K).comp (algebraMap (Polynomial ℂ) F)) := by
    rw [hcomp]; exact (transcendental_iff_injective.1 hu)
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) F) := fun a b h =>
    h_injective_19 (by simp only [RingHom.comp_apply, h])
  haveI : FaithfulSMul (Polynomial ℂ) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have surj : ∀ z : F, ∃ x y, z = algebraMap (Polynomial ℂ) F x / algebraMap (Polynomial ℂ) F y := by
    intro z
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := u) z.1).1 z.2
    refine ⟨r, s, (algebraMap F K).injective ?_⟩
    rw [map_div₀]
    have h1 := RingHom.congr_fun hcomp r
    have h2 := RingHom.congr_fun hcomp s
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
    exact hrs
  haveI : IsFractionRing (Polynomial ℂ) F := IsFractionRing.of_field (R := Polynomial ℂ) (K := F) surj
  have tendsto_v : IsIntegral F v := IsIntegral.of_finite F v
  let m := minpoly F v
  have hm0 : m ≠ 0 := minpoly.ne_zero tendsto_v
  obtain ⟨b, hb, hQp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) m
  set rational_pauli_element := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) m
  have corollary_Q : algebraMap (Polynomial ℂ) F b ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hb)
  have aeval_homogeneous_scaling_span_integrality_transcendence : b • m = Polynomial.C (algebraMap (Polynomial ℂ) F b) * m := by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have total_coeff_degree : rational_pauli_element.natDegree = m.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hQp, aeval_homogeneous_scaling_span_integrality_transcendence, Polynomial.natDegree_C_mul corollary_Q]
  have h_nonzero_4 : rational_pauli_element ≠ 0 := by
    intro h
    have : b • m = 0 := by rw [← hQp, h, Polynomial.map_zero]
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at this
    exact hm0 ((mul_eq_zero.1 this).resolve_left (Polynomial.C_ne_zero.2 corollary_Q))
  have homogeneous_form_eval_diophantine_approximation_main_2 : rational_pauli_element.eval₂ (Polynomial.aeval u).toRingHom v = 0 := by
    rw [← hcomp, ← Polynomial.eval₂_map, hQp, aeval_homogeneous_scaling_span_integrality_transcendence]
    rw [← Polynomial.aeval_def, map_mul, minpoly.aeval, mul_zero]
  let ι : Polynomial ℂ →+* MvPolynomial (Fin 1) ℂ := (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℂ)).toRingHom
  have hι : (aeval fun _ : Fin 1 => u).toRingHom.comp ι = (Polynomial.aeval u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [ι]
    · simp [ι]
  have h_injective_18 : Function.Injective ι := fun a b h => by
    have := congrArg (aeval fun _ : Fin 1 => u) h
    have h1 := RingHom.congr_fun hι a
    have h2 := RingHom.congr_fun hι b
    simp only [RingHom.comp_apply] at h1 h2
    exact (transcendental_iff_injective.1 hu) (h1.symm.trans (Eq.trans this h2))
  let vandermonde_and_nonvanishing := (finSuccEquiv ℂ 1).symm (rational_pauli_element.map ι)
  refine ⟨rename swap_fin_two_bounded_poly_construction vandermonde_and_nonvanishing, ?_, ?_, ?_⟩
  · intro h
    have h1 : vandermonde_and_nonvanishing = 0 := rename_injective _ (Equiv.injective swap_fin_two_bounded_poly_construction) (by rw [h, map_zero])
    have h2 : rational_pauli_element.map ι = 0 := by
      rw [← (finSuccEquiv ℂ 1).apply_symm_apply (rational_pauli_element.map ι)]
      show (finSuccEquiv ℂ 1) vandermonde_and_nonvanishing = 0
      rw [h1, map_zero]
    exact h_nonzero_4 (Polynomial.map_injective ι h_injective_18 (by rw [h2, Polynomial.map_zero]))
  · rw [aeval_rename_swap_eq_swap_aeval, aeval_two_var_decomposition_valuation_ring_transcendence, AlgEquiv.apply_symm_apply, Polynomial.eval₂_map, hι]
    exact homogeneous_form_eval_diophantine_approximation_main_2
  · have h1 := degreeOf_rename_of_injective (Equiv.injective swap_fin_two_bounded_poly_construction) (p := vandermonde_and_nonvanishing) 0
    rw [show swap_fin_two_bounded_poly_construction 0 = 1 from rfl] at h1
    rw [h1, ← natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply,
      Polynomial.natDegree_map_eq_of_injective h_injective_18, total_coeff_degree]
    exact minpoly.natDegree_le v

end bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
