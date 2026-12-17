module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace cubic_scaling_ratio

variable {K : Type} [Field K]

theorem aeval_alg_hom_compat {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (x y : A) (p : K[X][X]) :
    g (aevalAeval x y p) = aevalAeval (g x) (g y) p := by
  have h := (aevalAevalEquiv K B).apply_symm_apply (g.comp (aevalAeval x y))
  rw [← AlgHom.comp_apply, ← h]
  simp

theorem aeval_aeval_eq_eval2_aeval_cubic_monomial_substitution {A : Type} [CommRing A] [Algebra K A] (x y : A) (p : K[X][X]) :
    p.eval₂ (aeval x).toRingHom y = aevalAeval x y p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [eval₂_add, hp, hr, map_add]
  | monomial n a _ => simp [eval₂_mul, eval₂_pow]

theorem cube_root_in_rational_function_field_is_constant {z : RatFunc K} {a : K}
    (h : z ^ 3 = algebraMap K (RatFunc K) a) : ∃ r : K, z = algebraMap K (RatFunc K) r := by
  have hz : IsIntegral K[X] z :=
    ⟨X ^ 3 - C (C a), monic_X_pow_sub_C _ (by norm_num), by simp [h, RatFunc.algebraMap_C]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have hp : p ^ 3 = C a := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h
  have hd : p.natDegree = 0 := by
    have := congrArg natDegree hp
    rw [natDegree_pow, natDegree_C] at this
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

def box_set (c : K) : RatFunc K := algebraMap K[X] (RatFunc K) (C c * X ^ 3)

theorem cubic_monomial_eq_scalar_times_X_cubed (c : K) : box_set c = algebraMap K (RatFunc K) c * RatFunc.X ^ 3 := by
  simp [box_set, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

theorem cubic_monomial_not_constant {c : K} (hc : c ≠ 0) : ¬∃ a, box_set c = RatFunc.C a := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f => f.num.natDegree) ha
  simp only [box_set, RatFunc.num_algebraMap, RatFunc.num_C, natDegree_C] at this
  rw [natDegree_C_mul_X_pow 3 c hc] at this
  omega

theorem aeval_cubic_monomial_injective {c : K} (hc : c ≠ 0) :
    Function.Injective (aeval (box_set c) : K[X] →ₐ[K] RatFunc K) :=
  transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C _ (cubic_monomial_not_constant hc))

def subst {c : K} (hc : c ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (box_set c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_cubic_monomial_injective hc))

theorem subst_maps_polynomial_to_aeval {c : K} (hc : c ≠ 0) (p : K[X]) :
    subst hc (algebraMap K[X] (RatFunc K) p) = aeval (box_set c) p := by
  rw [subst, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one,
    div_one]

abbrev map_poly_to_rational_func_poly (R : K[X][X]) : (RatFunc K)[X] := R.map (algebraMap K[X] (RatFunc K))

theorem irreducible_preserved_under_map {R : K[X][X]} (hm : R.Monic) (hi : Irreducible R) :
    Irreducible (map_poly_to_rational_func_poly R) :=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hi

theorem subst_eval_of_aeval_aeval_zero {R : K[X][X]} {c : K} (hc : c ≠ 0) {q : K[X]}
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    (map_poly_to_rational_func_poly R).eval₂ (subst hc : RatFunc K →+* RatFunc K)
      (algebraMap K[X] (RatFunc K) q) = 0 := by
  have hcomp : ((subst hc : RatFunc K →+* RatFunc K).comp (algebraMap K[X] (RatFunc K))) =
      (aeval (box_set c)).toRingHom := by
    exact RingHom.ext fun p => subst_maps_polynomial_to_aeval hc p
  rw [eval₂_map, hcomp, aeval_aeval_eq_eval2_aeval_cubic_monomial_substitution]
  have := aeval_alg_hom_compat (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (C c * X ^ 3) q R
  rw [h, map_zero] at this
  simpa [box_set] using this.symm

variable {R : K[X][X]} {c : K} {q : K[X]}

def dehom_ring_hom (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    AdjoinRoot (map_poly_to_rational_func_poly R) →ₐ[K] RatFunc K :=
  AdjoinRoot.liftAlgHom (map_poly_to_rational_func_poly R) (subst hc) (algebraMap K[X] (RatFunc K) q) (subst_eval_of_aeval_aeval_zero hc h)

theorem adjoin_root_hom_sends_X_to_c (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    dehom_ring_hom hc h (AdjoinRoot.of (map_poly_to_rational_func_poly R) RatFunc.X) = box_set c := by
  rw [dehom_ring_hom, AdjoinRoot.liftAlgHom_of, ← RatFunc.algebraMap_X, subst_maps_polynomial_to_aeval, aeval_X]

theorem finrank_adjoin_element_eq_three (hc : c ≠ 0) : Module.finrank K⟮box_set c⟯ (RatFunc K) = 3 := by
  rw [RatFunc.finrank_eq_max_natDegree, box_set, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X_pow 3 c hc, natDegree_one]
  rfl

theorem q_not_in_adjoin_subfield (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) (hc : c ≠ 0)
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    algebraMap K[X] (RatFunc K) q ∉ K⟮box_set c⟯ := by
  intro hq
  have hle : K⟮box_set c⟯ ≤ (subst hc).fieldRange := by
    rw [adjoin_simple_le_iff]
    refine ⟨RatFunc.X, ?_⟩
    rw [← RatFunc.algebraMap_X]
    exact (subst_maps_polynomial_to_aeval hc X).trans (aeval_X _)
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp (hle hq)
  have h0 := subst_eval_of_aeval_aeval_zero hc h
  rw [← hg] at h0
  have k_nonneg : (subst hc : RatFunc K →+* RatFunc K) ((map_poly_to_rational_func_poly R).eval g) = 0 := by
    rw [← eval₂_at_apply]; exact h0
  have bounded_integral_power_and_root : (map_poly_to_rational_func_poly R).IsRoot g :=
    (map_eq_zero_iff _ (subst hc : RatFunc K →+* RatFunc K).injective).mp k_nonneg
  have hirr := irreducible_preserved_under_map hm hi
  have h1 := degree_eq_one_of_irreducible_of_root hirr bounded_integral_power_and_root
  rw [degree_eq_natDegree hirr.ne_zero, hm.natDegree_map] at h1
  norm_cast at h1
  omega

theorem adjoin_root_hom_surjective (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree)
    (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) : Function.Surjective (dehom_ring_hom hc h) := by
  have : Fact (Irreducible (map_poly_to_rational_func_poly R)) := ⟨irreducible_preserved_under_map hm hi⟩
  set F := K⟮box_set c⟯
  set Q := algebraMap K[X] (RatFunc K) q
  have hfin : Module.finrank F (RatFunc K) = 3 := finrank_adjoin_element_eq_three hc
  have : FiniteDimensional F (RatFunc K) := Module.finite_of_finrank_pos (by omega)
  have hdvd : Module.finrank F F⟮Q⟯ ∣ 3 :=
    hfin ▸ ⟨_, (Module.finrank_mul_finrank F F⟮Q⟯ (RatFunc K)).symm⟩
  have kernel_nonzero : Module.finrank F F⟮Q⟯ ≠ 1 := by
    rw [ne_eq, IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
    rintro ⟨y, hy⟩
    refine q_not_in_adjoin_subfield hm hi hd hc h ?_
    rw [show algebraMap K[X] (RatFunc K) q = Q from rfl, ← hy]
    exact y.2
  have h3 : Module.finrank F F⟮Q⟯ = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left kernel_nonzero
  have htop : F⟮Q⟯ = ⊤ := eq_of_le_of_finrank_eq le_top (by rw [h3, finrank_top', hfin])
  have hF : F ≤ (dehom_ring_hom hc h).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨_, adjoin_root_hom_sends_X_to_c hc h⟩
  have hle : (F⟮Q⟯).restrictScalars K ≤ (dehom_ring_hom hc h).fieldRange := by
    rw [restrictScalars_adjoin, adjoin_le_iff]
    refine Set.union_subset (fun y hy => hF hy) ?_
    rw [Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root _, by simp [dehom_ring_hom, Q]⟩
  intro y
  have hy : y ∈ (F⟮Q⟯).restrictScalars K := by
    rw [mem_restrictScalars, htop]
    trivial
  exact AlgHom.mem_fieldRange.mp (hle hy)

theorem coefficients_differ_by_cube (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) {c' : K}
    {q' : K[X]} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0)
    (h' : aevalAeval (C c' * X ^ 3) q' R = 0) : ∃ r : K, c = c' * r ^ 3 := by
  have : Fact (Irreducible (map_poly_to_rational_func_poly R)) := ⟨irreducible_preserved_under_map hm hi⟩
  obtain ⟨e, he⟩ := adjoin_root_hom_surjective hm hi hd hc' h' RatFunc.X
  have h1 : algebraMap K (AdjoinRoot (map_poly_to_rational_func_poly R)) c' * e ^ 3 =
      AdjoinRoot.of (map_poly_to_rational_func_poly R) RatFunc.X := by
    apply (dehom_ring_hom hc' h' : AdjoinRoot (map_poly_to_rational_func_poly R) →+* RatFunc K).injective
    simp only [RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes, he, adjoin_root_hom_sends_X_to_c, cubic_monomial_eq_scalar_times_X_cubed]
  have h2 := congrArg (dehom_ring_hom hc h) h1
  rw [map_mul, map_pow, AlgHom.commutes, adjoin_root_hom_sends_X_to_c, cubic_monomial_eq_scalar_times_X_cubed] at h2
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h_constant_bound : algebraMap K (RatFunc K) c' ≠ 0 := by simpa using hc'
  have hw : (dehom_ring_hom hc h e / RatFunc.X) ^ 3 = algebraMap K (RatFunc K) (c / c') := by
    rw [div_pow, map_div₀, div_eq_div_iff (pow_ne_zero 3 hX) h_constant_bound, mul_comm, h2]
  obtain ⟨r, hr⟩ := cube_root_in_rational_function_field_is_constant hw
  have h3 : algebraMap K (RatFunc K) (r ^ 3) = algebraMap K (RatFunc K) (c / c') := by
    rw [map_pow, ← hr, hw]
  have h4 := (algebraMap K (RatFunc K)).injective h3
  refine ⟨r, ?_⟩
  rw [h4]
  field_simp

end cubic_scaling_ratio

theorem cubic_scaling_ratio_is_cube : cubic_scaling_ratio := fun _ _ _ _ _ hm hi hd hc hc' h h' =>
  cubic_scaling_ratio.coefficients_differ_by_cube hm hi hd hc hc' h h'

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
