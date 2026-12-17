module
public import Proofs.kaehler_derivation_wedge

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

variable {K : Type} [Field K] [CharZero K]

def eval_to_univariate_ring_hom (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem eval_ring_hom_eq_aeval (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    eval_to_univariate_ring_hom a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem homogeneous_component_in_kernel (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : eval_to_univariate_ring_hom a p = 0)
    (d : ℕ) : eval_to_univariate_ring_hom a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, eval_to_univariate_ring_hom a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, eval_ring_hom_eq_aeval]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def span_set (a : Fin 4 → K) (h0 : a 0 = 1) : projective_scheme_data ℚ where
  M := 3
  ideal := RingHom.ker (eval_to_univariate_ring_hom a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := homogeneous_component_in_kernel a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, eval_ring_hom_eq_aeval, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def constants_to_fraction_ring : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem constants_to_fraction_ring_injective : Function.Injective (constants_to_fraction_ring (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def lift_to_fraction_ring (a : Fin 4 → K) (h0 : a 0 = 1) : (span_set a h0).homogeneous_fraction_ring →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((span_set a h0).M + 1)) ℚ ⧸ (span_set a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (eval_to_univariate_ring_hom a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem lift_maps_generator (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    lift_to_fraction_ring a h0 ((span_set a h0).mv_polynomial_var_image i) = constants_to_fraction_ring (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold lift_to_fraction_ring projective_scheme_data.mv_polynomial_var_image
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (eval_to_univariate_ring_hom a) (Ideal.Quotient.mk (RingHom.ker (eval_to_univariate_ring_hom a)) (X i))) = _
  rw [RingHom.kerLift_mk, eval_ring_hom_eq_aeval, aeval_X, map_mul]
  rfl

theorem lift_maps_ratio (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    lift_to_fraction_ring a h0 ((span_set a h0).mv_polynomial_var_image i / (span_set a h0).mv_polynomial_var_image j) = constants_to_fraction_ring (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, lift_maps_generator, lift_maps_generator, mul_div_mul_right _ _ hX, map_div₀]

theorem exists_preimage_under_ring_hom (a : Fin 4 → K) (h0 : a 0 = 1) (z : (span_set a h0).adjoin_y_gamma) : ∃ k, constants_to_fraction_ring k = lift_to_fraction_ring a h0 z := by
  let F : IntermediateField ℚ (span_set a h0).homogeneous_fraction_ring := ((constants_to_fraction_ring (K := K)).fieldRange.comap (lift_to_fraction_ring a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (span_set a h0).adjoin_y_gamma ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (lift_maps_ratio a h0 i j).symm⟩)
  exact hF z.2

def choose_preimage_algebraic_independence_and_ring_homomorphisms (a : Fin 4 → K) (h0 : a 0 = 1) (z : (span_set a h0).adjoin_y_gamma) : K := (exists_preimage_under_ring_hom a h0 z).choose

theorem choose_preimage_spec (a : Fin 4 → K) (h0 : a 0 = 1) (z : (span_set a h0).adjoin_y_gamma) :
    constants_to_fraction_ring (choose_preimage_algebraic_independence_and_ring_homomorphisms a h0 z) = lift_to_fraction_ring a h0 z := (exists_preimage_under_ring_hom a h0 z).choose_spec

def subring_to_K_ring_hom (a : Fin 4 → K) (h0 : a 0 = 1) : (span_set a h0).adjoin_y_gamma →+* K where
  toFun := choose_preimage_algebraic_independence_and_ring_homomorphisms a h0
  map_one' := constants_to_fraction_ring_injective (by
    rw [choose_preimage_spec, RingHom.map_one constants_to_fraction_ring, OneMemClass.coe_one, RingHom.map_one (lift_to_fraction_ring a h0)])
  map_mul' x y := constants_to_fraction_ring_injective (by
    rw [choose_preimage_spec, RingHom.map_mul constants_to_fraction_ring, choose_preimage_spec, choose_preimage_spec, MulMemClass.coe_mul,
      RingHom.map_mul (lift_to_fraction_ring a h0)])
  map_zero' := constants_to_fraction_ring_injective (by
    rw [choose_preimage_spec, RingHom.map_zero constants_to_fraction_ring, ZeroMemClass.coe_zero, RingHom.map_zero (lift_to_fraction_ring a h0)])
  map_add' x y := constants_to_fraction_ring_injective (by
    rw [choose_preimage_spec, RingHom.map_add constants_to_fraction_ring, choose_preimage_spec, choose_preimage_spec, AddMemClass.coe_add,
      RingHom.map_add (lift_to_fraction_ring a h0)])

theorem subring_hom_maps_correctly (a : Fin 4 → K) (h0 : a 0 = 1) (z : (span_set a h0).adjoin_y_gamma) :
    constants_to_fraction_ring (subring_to_K_ring_hom a h0 z) = lift_to_fraction_ring a h0 z := choose_preimage_spec a h0 z

theorem hom_sends_quotients_to_ratios (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (span_set a h0).mv_polynomial_var_image i / (span_set a h0).mv_polynomial_var_image j ∈ (span_set a h0).adjoin_y_gamma) :
    subring_to_K_ring_hom a h0 ⟨(span_set a h0).mv_polynomial_var_image i / (span_set a h0).mv_polynomial_var_image j, h⟩ = a i / a j :=
  constants_to_fraction_ring_injective (by rw [subring_hom_maps_correctly, ← lift_maps_ratio])

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
