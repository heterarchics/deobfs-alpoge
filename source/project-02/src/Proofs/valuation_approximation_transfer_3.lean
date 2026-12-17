import Proofs.bivariate_polynomial_eval
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K : Type} [Field K]

theorem number_field_finite_subset_range [IsAlgClosed K] (G : K[X][Y]) (hd : 0 < G.natDegree) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra K L) (_ : transcendence_cone_data K L) (x y : L), Transcendental K x ∧ K⟮x, y⟯ = ⊤ ∧ aevalAeval x y G = 0 := by
  have i := IsFractionRing.injective K[X] (RatFunc K)
  obtain ⟨q, hq, dq⟩ := exists_irreducible_of_natDegree_pos (f := G.map (algebraMap K[X] (RatFunc K)))
    (by rwa [natDegree_map_eq_of_injective i])
  have : Fact (Irreducible q) := ⟨hq⟩
  have fin : FiniteDimensional (RatFunc K) (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have top : K⟮(RatFunc.X : RatFunc K)⟯ = ⊤ := eq_top_iff.2 fun z _ => (mem_adjoin_simple_iff K z).2
    ⟨z.num, z.denom, by simp [RatFunc.aeval_X_left_eq_algebraMap]⟩
  have : transcendence_cone_data K (RatFunc K) := ⟨RatFunc.X, RatFunc.transcendental_X, 
    .of_surjective (Algebra.linearMap _ _) fun z => ⟨⟨z, top ▸ mem_top⟩, rfl⟩⟩
  refine ⟨AdjoinRoot q, inferInstance, inferInstance, transcendence_cone_data.ext (F := RatFunc K) _, algebraMap (RatFunc K) _ RatFunc.X,
    AdjoinRoot.root q, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X,
    eq_top_iff.2 fun z _ => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) _)
    have : K⟮(RatFunc.X : RatFunc K)⟯ ≤ K⟮algebraMap (RatFunc K) _ RatFunc.X, AdjoinRoot.root q⟯.comap
        (IsScalarTower.toAlgHom K (RatFunc K) (AdjoinRoot q)) :=
      adjoin_simple_le_iff.2 (subset_adjoin K _ (by simp))
    exact this (top ▸ mem_top)
  · rw [aeval_aeval_eq_eval_map_bivariate_polynomial_evaluation, eval_map, ← AdjoinRoot.mk_eq_zero.2 dq, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map]
    congr 1
    refine RingHom.ext fun p => ?_
    change aeval _ p = _
    rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]; rfl

variable {L : Type} [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L] {x y : L} {G : K[X][Y]} {a b : K}

theorem chart_hom_existence (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) (m : G.Monic) (hd : G.natDegree = finrank K⟮x⟯ L)
    (hG : aevalAeval x y G = 0) (h : G.evalEval a b = 0) :
    ∃ Q : place_type_measure_minkowski_constructions K L, Q.1 (x - algebraMap K L a) < 1 ∧ Q.1 (y - algebraMap K L b) < 1 := by
  let φ : K[X][Y] →ₐ[K] L := aevalAeval x y
  let I := (RingHom.ker (evalEvalRingHom a b)).map φ.rangeRestrict
  have h1 : φ.rangeRestrict (C (X - C a)) ∈ I := Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])
  have h2 : φ.rangeRestrict (Y - C (C b)) ∈ I := Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])
  have e1 : (φ.rangeRestrict (C (X - C a)) : L) = x - algebraMap K L a := by simp [φ]
  have e2 : (φ.rangeRestrict (Y - C (C b)) : L) = y - algebraMap K L b := by simp [φ]
  refine (ideal_gives_place φ.range I (fun e => ?_) fun e => ?_).imp fun Q hQ => ⟨e1 ▸ hQ.2 _ h1, e2 ▸ hQ.2 _ h2⟩
  · rw [e, Ideal.mem_bot] at h1
    rw [h1] at e1
    exact transcendental_iff_not_in_range.1 tr ⟨a, (sub_eq_zero.1 e1.symm).symm⟩
  · obtain ⟨p, hp, e⟩ := (Ideal.mem_map_iff_of_surjective _ φ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one I).1 e)
    have e : φ p = 1 := congrArg Subtype.val e
    have := evalEval_dvd a b (monic_min_poly_divides (p := p - 1) top tr m hd hG (by rw [map_sub, e]; simp))
    rw [h, evalEval_sub, show p.evalEval a b = 0 from hp] at this
    simp at this

theorem approximation_implies_vanishing (Q : place_type_measure_minkowski_constructions K L) (hG : aevalAeval x y G = 0) (h : Q.1 (x - algebraMap K L a) < 1)
    (h' : Q.1 (y - algebraMap K L b) < 1) : G.evalEval a b = 0 := by
  obtain ⟨φ, e⟩ := Q.ev_factors_through_ring_hom
  let c : K →+* Q.1.valuationSubring := (algebraMap K L).codRestrict _ (valuation_unit_bound_valuation_derivation_degree Q)
  have z : eval_bivariate_bivariate_polynomial_evaluation c ⟨x, valuation_element_bound Q h⟩ ⟨y, valuation_element_bound Q h'⟩ G = 0 :=
    Subtype.ext ((eval_bivariate_naturality Q.1.valuationSubring.subtype c _ _ G).trans ((aeval_aeval_eq_eval_bivariate x y G).symm.trans hG))
  have := eval_bivariate_naturality φ c ⟨x, valuation_element_bound Q h⟩ ⟨y, valuation_element_bound Q h'⟩ G
  have i : φ.comp c = algebraMap K K := RingHom.ext fun t => (e _).trans (Q.valuation_residue_unique 
    (by change Q.1 (algebraMap K L t - _) < 1; simp))
  rw [z, map_zero, i, e, e, Q.valuation_residue_unique h, Q.valuation_residue_unique h', ← aeval_aeval_eq_eval_bivariate, coe_aevalAeval_eq_evalEval] at this
  exact this.symm

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
