import Mathlib.Algebra.Algebra.ZMod
import Proofs.compatible_morphism_props
import Proofs.nullstellensatz_parametrization_2
import Proofs.padic_norm_triangle

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {ι : alg_closure_Q →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}
section
variable {q : ℕ} [Fact q.Prime] {ε : alg_closure_Q →+* PadicAlgCl q}

private theorem prime_ideal_quotient_embeds_into_alg_closed_field {R : Type} [CommRing R] (I : Ideal R) [I.IsPrime] :
    ∃ (F : Type) (_ : Field F)
    (_ : IsAlgClosed F) (ρ : R →+* F), ∀ x, ρ x = 0 ↔ x ∈ I :=
  ⟨AlgebraicClosure I.ResidueField, inferInstance, inferInstance,
    (algebraMap I.ResidueField _).comp (algebraMap R _), fun x => by
      rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]⟩

theorem padic_valuation_ring_to_alg_closed_field (ε : alg_closure_Q →+* PadicAlgCl q) :
    ∃ (R : Subring alg_closure_Q) (F : Type) (_ : Field F)
    (_ : IsAlgClosed F) (_ : CharP F q) (ρ : R →+* F),
    (∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1) ∧ ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1 := by
  let R : Subring alg_closure_Q :=
    { carrier := {x | ‖ε x‖ ≤ 1}
      one_mem' := by simp
      zero_mem' := by simp
      mul_mem' := fun {a b} ha hb => show ‖ε _‖ ≤ 1 by
        rw [map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
      add_mem' := fun {a b} ha hb => show ‖ε _‖ ≤ 1 by
        rw [map_add]; exact valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle ha hb
      neg_mem' := fun {a} ha => show ‖ε _‖ ≤ 1 by rwa [map_neg, norm_neg] }
  let I : Ideal R :=
    { carrier := {x | ‖ε x‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => show ‖ε (a + b)‖ < 1 by
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      smul_mem' := fun a b hb => show ‖ε (a * b)‖ < 1 by
        rw [map_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right a.2 (norm_nonneg _) hb }
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one I).2 fun h => by
    have : ‖ε 1‖ < 1 := h
    simp at this, fun {a b} h => by
    have h : ‖ε (a * b)‖ < 1 := h
    rw [map_mul, norm_mul] at h
    by_contra k
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := not_or.1 k
    exact absurd h (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 ceiling_quotient_formula) (not_lt.1 degree_formula_local_embedding_approximation)))⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := prime_ideal_quotient_embeds_into_alg_closed_field I
  replace hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1 := hρ
  refine ⟨R, F, inferInstance, inferInstance, ?_, ρ, fun _ => Iff.rfl, hρ⟩
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast ρ, hρ, SubringClass.coe_natCast,
    map_natCast, padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd]

end

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

section
open multivariate_polynomial_homogeneous.bi_arithmetically_definable
namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Complex Polynomial Matrix

theorem padic_elements_are_algebraic_over_finite_field {q : ℕ} [Fact q.Prime] {R : Subring alg_closure_Q} {F : Type} [Field F]
    [Algebra (ZMod q) F]
    (ρ : R →+* F) (x : R) : IsAlgebraic (ZMod q) (ρ x) := by
  obtain ⟨p, p0, hp⟩ : IsAlgebraic ℤ (x : alg_closure_Q) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ alg_closure_Q).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _)
  have h1 : aeval (x : alg_closure_Q) p.primPart = 0 := by
    rw [p.eq_C_content_mul_primPart, map_mul, aeval_C, mul_eq_zero] at hp
    refine hp.resolve_left ?_
    simpa [content_eq_zero_iff] using p0
  have h2 : aeval x p.primPart = 0 := Subtype.val_injective
    ((aeval_algHom_apply R.subtype.toIntAlgHom x _).symm.trans h1)
  refine ⟨p.primPart.map (algebraMap ℤ (ZMod q)), fun k => ?_, ?_⟩
  · have := p.isPrimitive_primPart (q : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (coeff · i) k
      simp only [coeff_map, eq_intCast, coeff_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
    exact (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit this
  · have := aeval_algHom_apply ρ.toIntAlgHom x p.primPart
    rw [h2, map_zero] at this
    rw [aeval_map_algebraMap]
    exact this

theorem integral_elements_surject_onto_alg_closed {q : ℕ} [Fact q.Prime] {F : Type} [Field F]
    [Algebra (ZMod q) F]
    (e : integral_closure_Z_in_algebraic_closure_Q →+* F) {y : F} (alg_independent_y : IsIntegral (ZMod q) y) : ∃ x, e x = y := by
  obtain ⟨p, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts (f := Int.castRingHom (ZMod q)) _).2
      (map_surjective _ (ZMod.ringHom_surjective _) _)) (minpoly.monic alg_independent_y)
  have sp : (p.map (Int.castRingHom integral_closure_Z_in_algebraic_closure_Q)).Splits := by
    refine Splits.of_splits_map_of_injective (i := algebraMap integral_closure_Z_in_algebraic_closure_Q alg_closure_Q)
      Subtype.val_injective
      (IsAlgClosed.splits _) fun a ha => ⟨⟨a, p, h2, ?_⟩, rfl⟩
    have := (mem_roots'.1 ha).2
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      (algebraMap ℤ alg_closure_Q)] at this
  have scaling_factor_existence : ((p.map (Int.castRingHom integral_closure_Z_in_algebraic_closure_Q)).map e).IsRoot y := by
    have := minpoly.aeval (ZMod q) y
    rw [← h1, aeval_def, eval₂_map] at this
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      ((algebraMap (ZMod q) F).comp (Int.castRingHom _))]
  have ne := ((h2.map (Int.castRingHom integral_closure_Z_in_algebraic_closure_Q)).map e).ne_zero
  rw [← mem_roots ne, sp.roots_map_of_ne_zero ne, Multiset.mem_map] at scaling_factor_existence
  exact scaling_factor_existence.imp fun _ h => h.2

theorem padic_surjective_alg_closed_factorization {q : ℕ} [Fact q.Prime] (ε : alg_closure_Q →+* PadicAlgCl q) :
    ∃ (R : Subring alg_closure_Q) (F : Type)
    (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F q) (ρ : R →+* F) (e : integral_closure_Z_in_algebraic_closure_Q →+* F),
    (∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1) ∧ (∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) ∧ Function.Surjective e := by
  obtain ⟨R, F, _, _, _, ρ, hR, hρ⟩ := padic_valuation_ring_to_alg_closed_field ε
  let _ : Algebra (ZMod q) F := ZMod.algebra F q
  let F' := algebraicClosure (ZMod q) F
  have : IsAlgClosed F' := IsAlgClosure.isAlgClosed (ZMod q)
  have : CharP F' q := charP_of_injective_algebraMap (algebraMap (ZMod q) F').injective q
  let ρ' : R →+* F' :=
    ρ.codRestrict F' fun x => mem_algebraicClosure_iff.2 (padic_elements_are_algebraic_over_finite_field ρ x)
  let e₀ : integral_closure_Z_in_algebraic_closure_Q →+* R := (algebraMap integral_closure_Z_in_algebraic_closure_Q alg_closure_Q).codRestrict R fun x =>
    (hR _).2 (valuation_subring_data_reduced_basis_valuation.norm_integral_element_le_one (map_isIntegral_int ε x.2))
  exact ⟨R, F', inferInstance, inferInstance, inferInstance, ρ', ρ'.comp e₀, hR,
    fun x => Subtype.ext_iff.trans (hρ x), fun y =>
      integral_elements_surject_onto_alg_closed (q := q) _ (Algebra.IsIntegral.isIntegral y)⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

end
