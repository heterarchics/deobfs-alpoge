module
public import Proofs.valuation_subring_cover
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem derivation_vanishes_on_base_kahler_differential_scheme_theory_4 (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have bounded_integral_power_and_root : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [bounded_integral_power_and_root, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero bounded_integral_power_and_root)

private noncomputable def restrict_to_k_derivation (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, derivation_vanishes_on_base_kahler_differential_scheme_theory_4, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem restrict_to_k_derivation_apply (d : Derivation ℚ K K) (x : K) :
    restrict_to_k_derivation (k := k) d x = d x := rfl

private noncomputable def extend_to_rat_derivation (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def dual_basis_from_derivations {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (restrict_to_k_derivation (shift_deriv j)).liftKaehlerDifferential

private theorem dual_basis_eval_on_dz {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    dual_basis_from_derivations k shift_deriv j (KaehlerDifferential.D k K z) = shift_deriv j z := by
  simp [dual_basis_from_derivations, restrict_to_k_derivation_apply]

private theorem dual_basis_expansion_kahler_differential_scheme_theory {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, shift_deriv.repr
      (extend_to_rat_derivation (φ.compDer (KaehlerDifferential.D k K))) j • dual_basis_from_derivations k shift_deriv j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := extend_to_rat_derivation (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, shift_deriv.repr d j * shift_deriv j z := by
    calc d z = (∑ j, shift_deriv.repr d j • shift_deriv j) z := by rw [shift_deriv.sum_repr]
      _ = ∑ j, shift_deriv.repr d j * shift_deriv j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, shift_deriv.repr d j • dual_basis_from_derivations k shift_deriv j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, dual_basis_eval_on_dz, smul_eq_mul]
  exact h

private theorem dual_maps_linearly_independent {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (dual_basis_from_derivations k shift_deriv) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • shift_deriv j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [dual_basis_eval_on_dz] using this
  exact Fintype.linearIndependent_iff.mp shift_deriv.linearIndependent g hd

variable (k) in
private noncomputable def kaehler_differential_to_pi_map {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (dual_basis_from_derivations k shift_deriv)

private theorem kaehler_differential_to_pi_map_apply {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) (z : K) :
    kaehler_differential_to_pi_map k shift_deriv (KaehlerDifferential.D k K z) = fun j => shift_deriv j z := by
  ext j
  simp [kaehler_differential_to_pi_map, dual_basis_eval_on_dz]

private theorem kaehler_differential_to_pi_map_injective {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (kaehler_differential_to_pi_map k shift_deriv) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [dual_basis_expansion_kahler_differential_scheme_theory shift_deriv φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [kaehler_differential_to_pi_map, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem kaehler_differential_to_pi_map_bijective {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (kaehler_differential_to_pi_map k shift_deriv) := by
  have hinj := kaehler_differential_to_pi_map_injective (k := k) shift_deriv
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have independent_on_Z : n ≤ finrank K (Ω[K⁄k]) := by
    have := (dual_maps_linearly_independent (k := k) shift_deriv).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def exterior_power_det_map {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (kaehler_differential_to_pi_map k shift_deriv))

private theorem exterior_power_det_map_apply {n : ℕ} (shift_deriv : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    exterior_power_det_map k shift_deriv (kaehler_differential_wedge k n z) = (Matrix.of fun i j => shift_deriv j (z i)).det := by
  rw [exterior_power_det_map, kaehler_differential_wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [kaehler_differential_to_pi_map_apply]
  rfl

private theorem exterior_power_det_map_bijective {n : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (exterior_power_det_map k shift_deriv) := by
  obtain ⟨hinj, hsurj⟩ := kaehler_differential_to_pi_map_bijective (k := k) shift_deriv
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (kaehler_differential_to_pi_map k shift_deriv) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have house_one_le_one_house_function_and_theta_polynomials : exterior_power_det_map k shift_deriv (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [exterior_power_det_map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => kaehler_differential_to_pi_map k shift_deriv (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (exterior_power_det_map k shift_deriv) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, house_one_le_one_house_function_and_theta_polynomials, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem main_result_37 : property_v_evaluation_determinant := by
  intro k K _ _ _ _ _ n m shift_deriv
  let φ := LinearEquiv.ofBijective (exterior_power_det_map k shift_deriv) (exterior_power_det_map_bijective shift_deriv)
  let ev : tensor_exterior_power k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => exterior_power_det_map_apply shift_deriv (z e)

end bounded_height_framework.V.extended_scheme_height_properties
