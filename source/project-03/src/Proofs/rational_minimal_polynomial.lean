module
public import Proofs.generic_eval_primitive

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace height_bounds_and_integral_closure

theorem clear_denominators_mv_polynomial_height_bounds_and_integral_closure {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨a.den, a.den_nz, monomial s a.num, ?_⟩
    have h : algebraMap ℤ ℚ a.num = (a.den : ℚ) * a := by
      rw [eq_intCast, mul_comm]; exact (Rat.mul_den_eq_num a).symm
    rw [map_monomial, h, ← C_mul_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ)]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    rw [map_add, map_mul, map_mul, h₁, h₂, map_natCast, map_natCast, Nat.cast_mul]
    ring

theorem clear_denominators_poly_mv_polynomial {σ : Type} (p : Polynomial (MvPolynomial σ ℚ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : Polynomial (MvPolynomial σ ℤ), q.map (map (algebraMap ℤ ℚ)) = (N : _) * p := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨N, hN, q, hq⟩ := clear_denominators_mv_polynomial_height_bounds_and_integral_closure a
    refine ⟨N, hN, Polynomial.monomial n q, ?_⟩
    rw [Polynomial.map_monomial, hq, ← Polynomial.C_mul_monomial, ← map_natCast Polynomial.C]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : Polynomial (MvPolynomial σ ℤ)) * q₁ + (N₁ : _) * q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h₁, h₂, Polynomial.map_natCast,
      Polynomial.map_natCast, Nat.cast_mul]
    ring

end height_bounds_and_integral_closure

open height_bounds_and_integral_closure

variable {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace auxiliary_polynomial_system_height_bound_transcendence
variable (M : auxiliary_polynomial_system_height_bound_transcendence g w)

attribute [local instance] alg_gen_w alg_fraction_ring_gen_w

def minimal_polynomial_rational : Polynomial (MvPolynomial (Fin M.dim) ℚ) := M.minimal.map (map (algebraMap ℤ ℚ))

theorem minimal_polynomial_rational_monic : M.minimal_polynomial_rational.Monic := M.minimal_monic.map _

theorem minimal_polynomial_rational_degree : M.minimal_polynomial_rational.natDegree = M.minimal.natDegree :=
  M.minimal_monic.natDegree_map _

theorem aeval_commute_map_int_to_rat (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (x : gen w) :
    ((Polynomial.aeval x (q.map (map (algebraMap ℤ ℚ))) : gen w) : E.K) =
      q.eval₂ (aeval (R := ℤ) M.eval_basis).toRingHom (x : E.K) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have h := Polynomial.hom_eval₂ q ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    (map (algebraMap ℤ ℚ))) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.eval_basis).toRingHom := RingHom.ext fun p => by
    show ((algebraMap _ (gen w) (map (algebraMap ℤ ℚ) p) : gen w) : E.K) = _
    rw [algebraMap_gen_coe_eq_aeval, aeval_map_algebraMap]
    rfl
  rw [hc] at h
  exact h

theorem aeval_zero_iff_minimal_divides (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    Polynomial.aeval M.gen_eval_prim (q.map (map (algebraMap ℤ ℚ))) = 0 ↔ M.minimal ∣ q := by
  rw [← M.poly_height_bound, eval_mem_iff_zero]
  change _ ↔ Polynomial.eval₂ _ M.eval_prim q = 0
  rw [← gen_eval_prim_coe_eq, ← aeval_commute_map_int_to_rat]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.val_injective h⟩

theorem minimal_polynomial_rational_is_root : Polynomial.aeval M.gen_eval_prim M.minimal_polynomial_rational = 0 := (M.aeval_zero_iff_minimal_divides _).mpr dvd_rfl

theorem is_integral_element_resultant_integral_basis : IsIntegral (MvPolynomial (Fin M.dim) ℚ) M.gen_eval_prim :=
  ⟨M.minimal_polynomial_rational, M.minimal_polynomial_rational_monic, M.minimal_polynomial_rational_is_root⟩

theorem minpoly_eq_rational_minimal : minpoly (MvPolynomial (Fin M.dim) ℚ) M.gen_eval_prim = M.minimal_polynomial_rational := by
  refine Polynomial.eq_of_monic_of_associated (minpoly.monic M.is_integral_element_resultant_integral_basis) M.minimal_polynomial_rational_monic
    (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd M.is_integral_element_resultant_integral_basis M.minimal_polynomial_rational_is_root) ?_)
  obtain ⟨N, hN, q, hq⟩ := clear_denominators_poly_mv_polynomial (minpoly (MvPolynomial (Fin M.dim) ℚ) M.gen_eval_prim)
  have zero_character_bounded_denominator : Polynomial.aeval M.gen_eval_prim (q.map (map (algebraMap ℤ ℚ))) = 0 := by
    rw [hq, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨r, hr⟩ := (M.aeval_zero_iff_minimal_divides q).mp zero_character_bounded_denominator
  have hunit : IsUnit ((N : Polynomial (MvPolynomial (Fin M.dim) ℚ))) := by
    have h := ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN : (N : ℚ) ≠ 0)).map
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin M.dim) ℚ)).map
      (Polynomial.C : MvPolynomial (Fin M.dim) ℚ →+* Polynomial (MvPolynomial (Fin M.dim) ℚ))
    simpa only [map_natCast] using h
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹ * r.map (map (algebraMap ℤ ℚ)), ?_⟩
  rw [← mul_assoc, mul_comm M.minimal_polynomial_rational, mul_assoc, minimal_polynomial_rational, ← Polynomial.map_mul, ← hr, hq, ← mul_assoc,
    ← hu, Units.inv_mul, one_mul]

theorem aeval_base_commute (p : MvPolynomial (Fin M.dim) ℤ) :
    aeval w (aeval (R := ℤ) M.base p) = aeval (R := ℤ) M.eval_basis p := by
  rw [← AlgHom.comp_apply, comp_aeval]; rfl

theorem aeval_eval2_commute_resultant_integral_basis (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    aeval w (q.eval₂ (aeval (R := ℤ) M.base).toRingHom u) =
      q.eval₂ (aeval (R := ℤ) M.eval_basis).toRingHom (aeval w u) := by
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.eval_basis).toRingHom := RingHom.ext M.aeval_base_commute
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact h2

theorem den_mul_gen_eq_aeval_num (l : ι) :
    algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) * gen_element_of_index_height_bounds_and_integral_closure w l =
      Polynomial.aeval M.gen_eval_prim ((M.num l).map (map (algebraMap ℤ ℚ))) := by
  apply Subtype.val_injective
  have h := M.den_mul l
  rw [kernel_eval_hom, RingHom.mem_ker, map_sub, map_mul, aeval_X] at h
  change aeval w (aeval (R := ℤ) M.base M.den) * w l -
    aeval w ((M.num l).eval₂ (aeval (R := ℤ) M.base).toRingHom M.prim) = 0 at h
  rw [aeval_base_commute, aeval_eval2_commute_resultant_integral_basis, sub_eq_zero] at h
  rw [IntermediateField.coe_mul, algebraMap_gen_coe_eq_aeval, aeval_map_algebraMap, aeval_commute_map_int_to_rat, gen_eval_prim_coe_eq]
  exact h

theorem adjoin_gen_eq_top_resultant_integral_basis : Algebra.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.gen_eval_prim} = ⊤ := by
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.gen_eval_prim := M.is_integral_element_resultant_integral_basis.tower_top
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, eq_top_iff]
  intro x _
  let S := IntermediateField.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.gen_eval_prim}
  let T : IntermediateField ℚ (gen w) := S.toSubfield.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have coefficients_realizable_as_mvpolynomials : ∀ p : Polynomial (MvPolynomial (Fin M.dim) ℚ), Polynomial.aeval M.gen_eval_prim p ∈ T := fun p => by
    show _ ∈ S
    rw [← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin M.dim) ℚ))]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hw : ∀ l, gen_element_of_index_height_bounds_and_integral_closure w l ∈ T := fun l => by
    have hd : algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.algebraMap_gen_injective.eq_iff,
        ← map_zero (map (algebraMap ℤ ℚ) : MvPolynomial (Fin M.dim) ℤ →+* _),
        (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int).eq_iff]
      exact M.den_ne_zero
    have hm : gen_element_of_index_height_bounds_and_integral_closure w l = Polynomial.aeval M.gen_eval_prim ((M.num l).map (map (algebraMap ℤ ℚ))) /
        algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) := by
      rw [eq_div_iff hd, mul_comm, M.den_mul_gen_eq_aeval_num]
    rw [hm]
    refine div_mem (coefficients_realizable_as_mvpolynomials _) ?_
    show _ ∈ S
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (gen w)]
    exact IntermediateField.algebraMap_mem _ _
  have hle : gen w ≤ T.map (gen w).val :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact ⟨gen_element_of_index_height_bounds_and_integral_closure w l, hw l, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  show x ∈ S
  exact this ▸ hy

def power_basis : PowerBasis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  PowerBasis.ofAdjoinEqTop M.is_integral_element_resultant_integral_basis.tower_top M.adjoin_gen_eq_top_resultant_integral_basis

theorem power_basis_gen_eq_resultant_integral_basis : M.power_basis.gen = M.gen_eval_prim := PowerBasis.ofAdjoinEqTop_gen _ _

instance finite_dimensional_extension_adjoin_eval_coefficients : FiniteDimensional (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  M.power_basis.finite

theorem power_basis_dim_eq_minimal_degree : M.power_basis.dim = M.minimal.natDegree := by
  rw [← PowerBasis.natDegree_minpoly, power_basis_gen_eq_resultant_integral_basis,
    minpoly.isIntegrallyClosed_eq_field_fractions' _ M.is_integral_element_resultant_integral_basis, minpoly_eq_rational_minimal,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), minimal_polynomial_rational_degree]

def order : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w) := Algebra.adjoin _ {M.gen_eval_prim}

theorem order_to_submodule_eq_span_basis : Subalgebra.toSubmodule M.order =
    Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range M.power_basis.basis) := by
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, order, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    have hpos : 0 < M.minimal_polynomial_rational.natDegree := by
      rw [← M.minpoly_eq_rational_minimal]; exact minpoly.natDegree_pos M.is_integral_element_resultant_integral_basis
    have hne1 : M.minimal_polynomial_rational ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hpos; exact lt_irrefl _ hpos
    have hlt := Polynomial.natDegree_modByMonic_lt p M.minimal_polynomial_rational_monic hne1
    rw [minimal_polynomial_rational_degree, ← power_basis_dim_eq_minimal_degree] at hlt
    show Polynomial.aeval M.gen_eval_prim p ∈ _
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root M.minimal_polynomial_rational_is_root, Polynomial.aeval_eq_sum_range' hlt]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩)
    rw [PowerBasis.coe_basis, power_basis_gen_eq_resultant_integral_basis]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [PowerBasis.coe_basis, power_basis_gen_eq_resultant_integral_basis]
    exact Subalgebra.pow_mem M.order (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ)

theorem linear_indep_preserved_under_alg_hom : LinearIndependent (MvPolynomial (Fin M.dim) ℚ) M.power_basis.basis :=
  M.power_basis.basis.linearIndependent.restrict_scalars (fun a b h => IsFractionRing.injective
    (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (by simpa only [Algebra.algebraMap_eq_smul_one] using h))

end auxiliary_polynomial_system_height_bound_transcendence

namespace height_bounds_and_integral_closure

theorem fraction_ring_coprime_denominators {A F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field F]
    [Algebra A F] [IsFractionRing A F] (c : F)
    (h : ∀ π : A, Prime π → ∃ a : A, ¬π ∣ a ∧ ∃ r, algebraMap A F r = algebraMap A F a * c) :
    ∃ r, algebraMap A F r = c := by
  obtain ⟨u, v, huv, rfl⟩ := IsFractionRing.exists_reduced_fraction A c
  by_cases boolean_component_weight : IsUnit (v : A)
  · obtain ⟨t, ht⟩ := boolean_component_weight
    refine ⟨u * ↑t⁻¹, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [← map_mul, mul_assoc, ← ht, Units.inv_mul, mul_one]
  · exfalso
    obtain ⟨π, hπ, h_val_lt_one⟩ := WfDvdMonoid.exists_irreducible_factor boolean_component_weight (nonZeroDivisors.coe_ne_zero v)
    have hπ' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    obtain ⟨a, ha, r, hr⟩ := h π hπ'
    have hrv : r * v = a * u := IsFractionRing.injective A F (by
      rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hdvd : π ∣ a * u := hrv ▸ dvd_mul_of_dvd_right h_val_lt_one r
    rcases hπ'.dvd_or_dvd hdvd with h1 | h1
    · exact ha h1
    · exact hπ'.not_isUnit (huv h1 h_val_lt_one)

end height_bounds_and_integral_closure

namespace auxiliary_polynomial_system_height_bound_transcendence
variable (M : auxiliary_polynomial_system_height_bound_transcendence g w)
attribute [local instance] alg_gen_w alg_fraction_ring_gen_w

theorem order_is_finitely_generated : height_bound_valuation_framework (Subalgebra.toSubmodule M.order) := by
  intro x hx
  have hc : ∀ i, ∃ r, algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ)) r =
      M.power_basis.basis.repr x i := fun i => by
    refine fraction_ring_coprime_denominators _ fun π hπ => ?_
    obtain ⟨a, ha, hax⟩ := hx π hπ
    refine ⟨a, ha, ?_⟩
    rw [order_to_submodule_eq_span_basis, Submodule.mem_span_range_iff_exists_fun] at hax
    obtain ⟨c, hc⟩ := hax
    refine ⟨c i, ?_⟩
    have h1 := congrArg (fun y => M.power_basis.basis.repr y i) hc
    simp only [← algebraMap_smul (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (c _), ← algebraMap_smul
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) a, map_smul, Module.Basis.repr_sum_self] at h1
    simpa [Algebra.smul_def] using h1
  choose r hr using hc
  rw [← M.power_basis.basis.sum_repr x, order_to_submodule_eq_span_basis]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hr i, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end auxiliary_polynomial_system_height_bound_transcendence
end bounded_height_framework.bounded_integral_presentation
