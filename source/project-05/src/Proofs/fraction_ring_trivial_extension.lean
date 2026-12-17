module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

open Polynomial
open scoped Differential

namespace finite_bad_shifts

abbrev fraction_ring_rat_poly : Type := FractionRing ℚ[X]

def poly_to_trivSqZeroExt_ring_hom : ℚ[X] →+* TrivSqZeroExt fraction_ring_rat_poly fraction_ring_rat_poly where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] fraction_ring_rat_poly p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] fraction_ring_rat_poly (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem poly_to_trivSqZeroExt_fst (p : ℚ[X]) : (poly_to_trivSqZeroExt_ring_hom p).fst = algebraMap ℚ[X] fraction_ring_rat_poly p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt fraction_ring_rat_poly fraction_ring_rat_poly).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem poly_to_trivSqZeroExt_snd (p : ℚ[X]) : (poly_to_trivSqZeroExt_ring_hom p).snd = algebraMap ℚ[X] fraction_ring_rat_poly (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt fraction_ring_rat_poly fraction_ring_rat_poly).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem poly_to_trivSqZeroExt_isUnit_on_nonZeroDivisors (y : nonZeroDivisors ℚ[X]) : IsUnit (poly_to_trivSqZeroExt_ring_hom y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, poly_to_trivSqZeroExt_fst]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def lift_to_fraction_ring_ring_hom : fraction_ring_rat_poly →+* TrivSqZeroExt fraction_ring_rat_poly fraction_ring_rat_poly := IsLocalization.lift poly_to_trivSqZeroExt_isUnit_on_nonZeroDivisors

theorem lift_agrees_on_polynomials (p : ℚ[X]) : lift_to_fraction_ring_ring_hom (algebraMap ℚ[X] fraction_ring_rat_poly p) = poly_to_trivSqZeroExt_ring_hom p :=
  IsLocalization.lift_eq _ p

theorem lift_fst_is_identity (z : fraction_ring_rat_poly) : (lift_to_fraction_ring_ring_hom z).fst = z := by
  let fst : TrivSqZeroExt fraction_ring_rat_poly fraction_ring_rat_poly →+* fraction_ring_rat_poly :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp lift_to_fraction_ring_ring_hom = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (lift_to_fraction_ring_ring_hom (algebraMap ℚ[X] fraction_ring_rat_poly p)).fst = algebraMap ℚ[X] fraction_ring_rat_poly p
      rw [lift_agrees_on_polynomials, poly_to_trivSqZeroExt_fst])
  exact RingHom.congr_fun h z

@[instance_reducible]
def derivation_on_fraction_ring_fraction_ring_derivations : Differential fraction_ring_rat_poly :=
  letI : Algebra ℤ fraction_ring_rat_poly := Ring.toIntAlgebra fraction_ring_rat_poly
  { deriv :=
    { toFun := fun z => (lift_to_fraction_ring_ring_hom z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, lift_fst_is_identity]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (lift_to_fraction_ring_ring_hom (a * b)).snd = a * (lift_to_fraction_ring_ring_hom b).snd + b * (lift_to_fraction_ring_ring_hom a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, lift_fst_is_identity, lift_fst_is_identity, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem derivation_extends_polynomial_derivative (p : ℚ[X]) :
    derivation_on_fraction_ring_fraction_ring_derivations.deriv (algebraMap ℚ[X] fraction_ring_rat_poly p) = algebraMap ℚ[X] fraction_ring_rat_poly (derivative p) := by
  change (lift_to_fraction_ring_ring_hom (algebraMap ℚ[X] fraction_ring_rat_poly p)).snd = _
  rw [lift_agrees_on_polynomials, poly_to_trivSqZeroExt_snd]

def indeterminate_in_fraction_ring : fraction_ring_rat_poly := algebraMap ℚ[X] fraction_ring_rat_poly X

theorem derivative_of_indeterminate_in_fraction_ring : derivation_on_fraction_ring_fraction_ring_derivations.deriv indeterminate_in_fraction_ring = 1 := by
  rw [indeterminate_in_fraction_ring, derivation_extends_polynomial_derivative, derivative_X, map_one]

theorem deriv_of_rational_eq_zero (q : ℚ) : derivation_on_fraction_ring_fraction_ring_derivations.deriv (algebraMap ℚ fraction_ring_rat_poly q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ fraction_ring_rat_poly) ((algebraMap ℚ[X] fraction_ring_rat_poly).comp C)) q,
    RingHom.comp_apply, derivation_extends_polynomial_derivative, derivative_C, map_zero]

def extend_int_derivation_to_rat {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem extend_int_derivation_to_rat_apply {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : extend_int_derivation_to_rat D hD z = D z := rfl

theorem coeff_derivative_commute (g : lie_adjoint_and_bilinear_forms) (n : ℕ) : (polynomial_derivative g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [polynomial_derivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem formal_derivative_add_fraction_ring_derivations (g h : lie_adjoint_and_bilinear_forms) : polynomial_derivative (g + h) = polynomial_derivative g + polynomial_derivative h := by
  ext1 n; simp [coeff_derivative_commute]

theorem formal_derivative_sub (g h : lie_adjoint_and_bilinear_forms) : polynomial_derivative (g - h) = polynomial_derivative g - polynomial_derivative h := by
  ext1 n; simp [coeff_derivative_commute]

theorem formal_derivative_monomial_fraction_ring_derivations (n : ℕ) (p : ℚ[X]) : polynomial_derivative (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [coeff_derivative_commute, coeff_monomial]; split_ifs <;> simp

theorem formal_derivative_constant_fraction_ring_derivations (a : ℚ) : polynomial_derivative (C (C a)) = 0 := by
  ext1 n; simp only [coeff_derivative_commute, coeff_C]; split_ifs <;> simp

theorem derivation_aeval_two_vars {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : lie_adjoint_and_bilinear_forms) :
    D (aevalAeval x y g) = aevalAeval x y (polynomial_derivative g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, formal_derivative_add_fraction_ring_derivations, hg, hh]; ring
  | monomial n p =>
    rw [formal_derivative_monomial_fraction_ring_derivations, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def lift_bivariate_poly_to_rat_poly (g : lie_adjoint_and_bilinear_forms) : fraction_ring_rat_poly[X][X] := g.map (mapRingHom (algebraMap ℚ fraction_ring_rat_poly))

theorem lift_poly_eval_commutes {K : Type*} [CommRing K] [Algebra ℚ K] (φ : fraction_ring_rat_poly[X][X] →+* K) (g : lie_adjoint_and_bilinear_forms) :
    φ (lift_bivariate_poly_to_rat_poly g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ fraction_ring_rat_poly)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem ideal_span_derivatives_is_top (f : lie_adjoint_and_bilinear_forms) :
    Ideal.span {lift_bivariate_poly_to_rat_poly (polynomial_derivative f), lift_bivariate_poly_to_rat_poly (derivative f), lift_bivariate_poly_to_rat_poly f - C (C indeterminate_in_fraction_ring)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (fraction_ring_rat_poly[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType fraction_ring_rat_poly (fraction_ring_rat_poly[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ fraction_ring_rat_poly m)
      (Ideal.Quotient.mkₐ_surjective fraction_ring_rat_poly m)
  have : FiniteDimensional fraction_ring_rat_poly (fraction_ring_rat_poly[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing fraction_ring_rat_poly _
  let : Differential fraction_ring_rat_poly := derivation_on_fraction_ring_fraction_ring_derivations
  let := Differential.differentialFiniteDimensional fraction_ring_rat_poly (fraction_ring_rat_poly[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := fraction_ring_rat_poly) (K := fraction_ring_rat_poly[X][X] ⧸ m)
  have hL : ∀ l : fraction_ring_rat_poly, (algebraMap fraction_ring_rat_poly (fraction_ring_rat_poly[X][X] ⧸ m) l)′ = algebraMap fraction_ring_rat_poly _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (fraction_ring_rat_poly[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (fraction_ring_rat_poly[X][X] ⧸ m) q = algebraMap fraction_ring_rat_poly _ (algebraMap ℚ fraction_ring_rat_poly q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap fraction_ring_rat_poly _).comp (algebraMap ℚ fraction_ring_rat_poly))) q,
      hL, deriv_of_rational_eq_zero, map_zero]
  have mem : ∀ g ∈ ({lift_bivariate_poly_to_rat_poly (polynomial_derivative f), lift_bivariate_poly_to_rat_poly (derivative f), lift_bivariate_poly_to_rat_poly f - C (C indeterminate_in_fraction_ring)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := derivation_aeval_two_vars (extend_int_derivation_to_rat _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← lift_poly_eval_commutes, ← lift_poly_eval_commutes, ← lift_poly_eval_commutes, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C indeterminate_in_fraction_ring)) = algebraMap fraction_ring_rat_poly _ indeterminate_in_fraction_ring := rfl
  rw [ht, extend_int_derivation_to_rat_apply] at key
  rw [hL, derivative_of_indeterminate_in_fraction_ring, map_one] at key
  simp at key

def restrict_to_T (g : lie_adjoint_and_bilinear_forms) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem nonzero_elem_in_ideal_span (f : lie_adjoint_and_bilinear_forms) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {restrict_to_T (polynomial_derivative f), restrict_to_T (derivative f), restrict_to_T f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) fraction_ring_rat_poly[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) fraction_ring_rat_poly[X][X] :=
    Polynomial.isLocalization _ _
  have is_unit_preserved_under_ring_map : ∀ g, algebraMap ℚ[X][X][X] fraction_ring_rat_poly[X][X] (restrict_to_T g) = lift_bivariate_poly_to_rat_poly g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, restrict_to_T, lift_bivariate_poly_to_rat_poly,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] fraction_ring_rat_poly).comp C)]
  have hX : algebraMap ℚ[X][X][X] fraction_ring_rat_poly[X][X] (C (C X)) = C (C indeterminate_in_fraction_ring) := by
    simp [Polynomial.algebraMap_def, indeterminate_in_fraction_ring]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] fraction_ring_rat_poly[X][X])
      (Ideal.span {restrict_to_T (polynomial_derivative f), restrict_to_T (derivative f), restrict_to_T f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map,
      map_sub, is_unit_preserved_under_ring_map, hX]
    exact ideal_span_derivatives_is_top f
  have h1 : (1 : fraction_ring_rat_poly[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] fraction_ring_rat_poly[X][X])
      (Ideal.span {restrict_to_T (polynomial_derivative f), restrict_to_T (derivative f), restrict_to_T f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) fraction_ring_rat_poly[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] fraction_ring_rat_poly[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] fraction_ring_rat_poly))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end finite_bad_shifts

open finite_bad_shifts in
theorem main_theorem_bivariate_transcendence_valuation : finite_bad_shifts := by
  intro f
  obtain ⟨w, hw, hmem⟩ := nonzero_elem_in_ideal_span f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra bounded_integral_power_and_root
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* lie_adjoint_and_bilinear_forms := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : lie_adjoint_and_bilinear_forms, σ (restrict_to_T g) = g := by
    intro g
    rw [restrict_to_T, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have h_inverse_ext : σ (C (C X)) = C (C a) := by simp [σ]
  have h_sigma_prop_6 : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, h_inverse_ext, h_sigma_prop_6] at e
  have kernel_nonzero : w.eval a ≠ 0 := bounded_integral_power_and_root
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [formal_derivative_sub, formal_derivative_constant_fraction_ring_derivations, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * polynomial_derivative f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ kernel_nonzero, map_one, map_one]

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
