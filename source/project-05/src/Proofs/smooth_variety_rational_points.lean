module
public import Proofs.diophantine_approx_bound_6
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section

universe u

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module MvPolynomial

def is_standard_local_ring (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def is_regular_embedding {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      is_standard_local_ring (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def formally_rational_at_point {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

structure V_structure (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
  M : ℕ
  coord : Fin (M + 1) → X.functionField
  elem_map_nonzero : ∀ i, coord i ≠ 0
  base_change_index : Fin (M + 1) → X.affineOpens
  mem_local_ring_iff_aeval : ∀ b x, x ∈ (base_change_index b).1 ↔ ∀ i, formally_rational_at_point x (coord i / coord b)
  teichmuller_cover : ∀ x, ∃ b, x ∈ (base_change_index b).1
  formal_rationality_iff : ∀ b y, (∀ x ∈ (base_change_index b).1, formally_rational_at_point x y) ↔
    y ∈ Algebra.adjoin k (Set.range fun i => coord i / coord b)

attribute [instance] V_structure.isIntegral V_structure.isProper
  V_structure.smooth V_structure.algebra

namespace V_structure

variable {k : Type} [Field k] (V : V_structure k)

abbrev K : Type := V.X.functionField

noncomputable def const : k →+* Γ(V.X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom

structure pointed_stalk_hom (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  iso : V.X.residueField pt ≃+* F
  forall_c_property : ∀ c : k,
    iso ((V.X.residue pt).hom (V.X.presheaf.germ ⊤ pt trivial (V.const c))) = algebraMap k F c

variable {V}

def projective_coordinate_condition {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F) {ι E : Type}
    [AddCommGroup E] [Module V.K E] (v : ι → E) (z : ι → F) : Prop :=
  ∃ (w : E) (a : ι → V.X.presheaf.stalk P.pt), w ≠ 0 ∧
    (∀ i, v i = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w) ∧ (∃ i, IsUnit (a i)) ∧
      ∀ i, z i = P.iso ((V.X.residue P.pt).hom (a i))

variable (V)

def has_exterior_form (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.X.presheaf.stalk x) (a : Fin T → Fin V.dim → V.X.presheaf.stalk x),
    ω = ∑ τ, algebraMap _ V.K (c τ) • exteriorPower.ιMulti V.K V.dim
      (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (a τ i)))

def ideal_sheaf_vanishing_condition (D : V.X.IdealSheafData) (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∀ x : V.X, ∃ b, x ∈ (V.base_change_index b).1 ∧ ∃ (U : V.X.affineOpens) (hx : x ∈ U.1) (h : Γ(V.X, U.1)),
    D.ideal U = Ideal.span {h} ∧
    V.has_exterior_form x
      ((algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) * (V.coord 0 / V.coord b) ^ a) • ω)

def ideal_sheaf_polynomial_vanishing [NumberField k] (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : Prop :=
  (∃ e, g.IsHomogeneous e) ∧ ∀ x ∈ D.support, ∀ b, x ∈ (V.base_change_index b).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

def valuation_polynomial_condition [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (y : Fin (V.M + 1) → F) (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ g, V.ideal_sheaf_polynomial_vanishing D g → ∃ b, y b ≠ 0 ∧ (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
    w.valuation F (aeval (fun i => y i / y b) (g.map (algebraMap (𝓞 k) k))) < 1

noncomputable def normalized_height_sum [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F) : ℝ :=
  (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : V.valuation_polynomial_condition D y w),
    Real.log (Ideal.absNorm w.asIdeal)) / finrank k F

end V_structure

end bounded_height_framework.V.extended_scheme_height_properties
