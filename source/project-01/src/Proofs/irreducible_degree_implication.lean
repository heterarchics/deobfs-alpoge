import Proofs.ideal_sheaf_implication_chain
import Proofs.transcendence_basis_finite_dim
import Proofs.trace_independence_bound

open bounded_height_framework_2.V.extended_scheme_height_properties MvPolynomial bounded_height_framework_2.main_multivariable_approximation.valuation_bound_integrality

namespace bounded_height_framework_2.main_multivariable_approximation

theorem opaque_prop_implication_4_holds : irreducible_poly_to_bounded_lin_indep_implication := by
  intro h_irred_poly k K _ _ _ _ n Y ξ hn hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : Algebra (MvPolynomial (Fin (m + 1)) k) K := (aeval ξ).toRingHom.toAlgebra
  have hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p := fun _ => rfl
  have hinj := alg_map_injective_valuation_bound_integrality hξ.1 hφ
  let : Algebra (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) k)
      (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    finite_dimensional_from_transcendence hξ hφ Y
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have : CharZero (FractionRing (MvPolynomial (Fin (m + 1)) k)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (MvPolynomial (Fin (m + 1)) k)) K).injective).2
      inferInstance
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin (m + 1)) k)) K := inferInstance
  obtain ⟨h, height_bound_with_discriminant_height_and_lattice_definitions, hhx⟩ := exists_nonzero_integral_multiplier hξ hφ Y
  refine ⟨fun E => ?_, ?_⟩
  · have left_kernel_of_one_minus_eps : ∀ b, ∃ J, valuation_bound_integrality.valuation_bound_def k ξ J
        (algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E * Y.x b ^ E) := fun b =>
      integrality_condition_exists_degree_bound h_irred_poly hξ.1 hφ (by rw [← mul_pow]; exact (hhx b).pow E)
    choose J left_kernel_of_one_minus_eps using left_kernel_of_one_minus_eps
    exact ⟨Finset.univ.sup J, algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E,
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 height_bound_with_discriminant_height_and_lattice_definitions),
      fun b => (left_kernel_of_one_minus_eps b).mono (Finset.le_sup (Finset.mem_univ b))⟩
  · obtain ⟨ι, _, bv, Δ, hΔ, h_linear_comb_integral, h_matrix_identity_2⟩ := exists_map_global (A := MvPolynomial (Fin (m + 1)) k)
      (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) (K := K)
    have hC : ∀ a, ∃ J, valuation_bound_integrality.valuation_bound_def k ξ J (bv a) := fun a =>
      integrality_condition_exists_degree_bound h_irred_poly hξ.1 hφ (h_linear_comb_integral a)
    choose C0 valuation_compat_3 using hC
    refine ⟨Fintype.card ι * (Finset.univ.sup C0 + 1) ^ m, fun E j i r s h0 h_linear_map hs => ?_⟩
    have key := linear_independence_bound_valuation_bound_integrality (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) h_irred_poly hξ.1 hφ
      bv Δ hΔ h_matrix_identity_2 (C0 := Finset.univ.sup C0)
      (fun a => (valuation_compat_3 a).mono (Finset.le_sup (Finset.mem_univ a))) Y h height_bound_with_discriminant_height_and_lattice_definitions hhx s h0 h_linear_map hs
    refine key.trans ?_
    set S := Finset.univ.sup C0
    have h1 : j + i + S + 1 ≤ (S + 1) * (j + i + 1) := by nlinarith
    have h2 : (j + i + S + 1) ^ m ≤ (S + 1) ^ m * (j + i + 1) ^ m := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 m
    rw [Nat.add_sub_cancel]
    calc Fintype.card ι * (i * (j + i + S + 1) ^ m)
        ≤ Fintype.card ι * (i * ((S + 1) ^ m * (j + i + 1) ^ m)) := by gcongr
      _ = Fintype.card ι * (S + 1) ^ m * i * (j + i + 1) ^ m := by ring

end bounded_height_framework_2.main_multivariable_approximation
