import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace quadratic_adjoin_root
open Polynomial IntermediateField

theorem no_rational_square_root_of_squarefree {k : Type} [Field k] [IsAlgClosed k] (f : k[X]) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∀ b : RatFunc k, b ^ 2 ≠ algebraMap k[X] (RatFunc k) f := by
  intro b hb
  have rational_in_zmultiples_implies_zero : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree rational_in_zmultiples_implies_zero]; exact_mod_cast hd.ne')
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos rational_in_zmultiples_implies_zero).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra h
      have h2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff rational_in_zmultiples_implies_zero).1 (by omega)
      exact not_isUnit_X_sub_C a (hf (X - C a) (by rwa [← pow_two]))
    omega
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := IsFractionRing.injective _ _
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap k[X] (RatFunc k) b.denom ≠ 0 := by
    intro h; exact hq (hinj (by rw [h, map_zero]))
  have key : b.num ^ 2 = f * b.denom ^ 2 := by
    apply hinj
    rw [← b.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hq')] at hb
    simp only [map_pow, map_mul]
    exact hb
  have hp : b.num ≠ 0 := by
    intro h0
    rw [h0] at key
    have : f * b.denom ^ 2 = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact rational_in_zmultiples_implies_zero h
    · exact hq (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e1 : rootMultiplicity a (b.num ^ 2) = 2 * rootMultiplicity a b.num := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  have e2 : rootMultiplicity a (f * b.denom ^ 2) = 1 + 2 * rootMultiplicity a b.denom := by
    rw [rootMultiplicity_mul (mul_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero 2 hq)), h1, pow_two,
      rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have ratio_bilinear_derivation_difference := congrArg (rootMultiplicity a) key
  omega

def valuation_bound_aeval_poly {k : Type} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)

section Field
variable {k : Type} [Field k] (f : k[X]) [Fact (Irreducible (valuation_bound_aeval_poly f))]

def twentieth_root_of_J : AdjoinRoot (valuation_bound_aeval_poly f) := algebraMap (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f)) RatFunc.X

theorem aeval_generator_is_algebra_map (p : k[X]) :
    aeval (twentieth_root_of_J f) p =
      algebraMap (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f)) (algebraMap k[X] (RatFunc k) p) := by
  rw [twentieth_root_of_J, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem alg_hom_maps_into_submodule (E : IntermediateField k (AdjoinRoot (valuation_bound_aeval_poly f))) (ht : twentieth_root_of_J f ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f)) r ∈ E := by
  have hp : ∀ p : k[X], aeval (twentieth_root_of_J f) p ∈ E := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  rw [← r.num_div_denom, map_div₀, ← aeval_generator_is_algebra_map, ← aeval_generator_is_algebra_map]
  exact div_mem (hp _) (hp _)

theorem finrank_adjoin_root_eq_two : Module.finrank (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f)) = 2 := by
  have h0 : valuation_bound_aeval_poly f ≠ 0 := (Fact.out : Irreducible (valuation_bound_aeval_poly f)).ne_zero
  rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim, valuation_bound_aeval_poly, natDegree_X_pow_sub_C]

theorem finrank_adjoin_root_over_adjoin_eq_two :
    Module.finrank k⟮twentieth_root_of_J f⟯ (AdjoinRoot (valuation_bound_aeval_poly f)) = 2 := by
  let φ : RatFunc k →+* k⟮twentieth_root_of_J f⟯ :=
    (algebraMap (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f))).codRestrict k⟮twentieth_root_of_J f⟯
      (alg_hom_maps_into_submodule f _ (mem_adjoin_simple_self k _))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f))).injective
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    let ψ := IsScalarTower.toAlgHom k (RatFunc k) (AdjoinRoot (valuation_bound_aeval_poly f))
    have hle : k⟮twentieth_root_of_J f⟯ ≤ ψ.fieldRange :=
      adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, rfl⟩)
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle hx)
    exact ⟨r, Subtype.ext hr⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ hbij)
    (RingEquiv.refl (AdjoinRoot (valuation_bound_aeval_poly f))) (by ext r; rfl)]
  exact finrank_adjoin_root_eq_two f

theorem adjoin_root_generates_top : k⟮twentieth_root_of_J f, AdjoinRoot.root (valuation_bound_aeval_poly f)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : twentieth_root_of_J f ∈ k⟮twentieth_root_of_J f, AdjoinRoot.root (valuation_bound_aeval_poly f)⟯ := subset_adjoin k _ (by simp)
  have hy : AdjoinRoot.root (valuation_bound_aeval_poly f) ∈ k⟮twentieth_root_of_J f, AdjoinRoot.root (valuation_bound_aeval_poly f)⟯ :=
    subset_adjoin k _ (by simp)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (alg_hom_maps_into_submodule f _ ht _) (pow_mem hy i)

theorem root_squared_eq_aeval : AdjoinRoot.root (valuation_bound_aeval_poly f) ^ 2 = aeval (twentieth_root_of_J f) f := by
  have h : eval₂ (AdjoinRoot.of (valuation_bound_aeval_poly f)) (AdjoinRoot.root (valuation_bound_aeval_poly f))
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) = 0 := AdjoinRoot.eval₂_root (valuation_bound_aeval_poly f)
  rw [aeval_generator_is_algebra_map]
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

end Field

end quadratic_adjoin_root

theorem quadratic_adjoin_root : auxiliary_decomposition_data_height_bound_specialization := by
  intro k _ _ _ f hf hd
  have hirr : Irreducible (quadratic_adjoin_root.valuation_bound_aeval_poly f) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (quadratic_adjoin_root.no_rational_square_root_of_squarefree f hf hd)
  have : Fact (Irreducible (quadratic_adjoin_root.valuation_bound_aeval_poly f)) := ⟨hirr⟩
  have pred_trace : Transcendental k (quadratic_adjoin_root.twentieth_root_of_J f) :=
    (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (AdjoinRoot (quadratic_adjoin_root.valuation_bound_aeval_poly f))).injective).2
      RatFunc.transcendental_X
  have hfin := quadratic_adjoin_root.finrank_adjoin_root_over_adjoin_eq_two f
  refine ⟨AdjoinRoot (quadratic_adjoin_root.valuation_bound_aeval_poly f), inferInstance, inferInstance, quadratic_adjoin_root.twentieth_root_of_J f,
    AdjoinRoot.root _, ⟨⟨quadratic_adjoin_root.twentieth_root_of_J f, pred_trace,
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)⟩, ?_⟩,
    pred_trace, quadratic_adjoin_root.adjoin_root_generates_top f, quadratic_adjoin_root.root_squared_eq_aeval f, hfin⟩
  intro x hx
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exact ⟨c, hc⟩

end bounded_height_framework.quartic_invariant_dependence_conjectures
