module
public import Proofs.smooth_variety_rational_points
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter bounded_height_framework.V.extended_scheme_height_properties

abbrev valuation_subring_data_reduced_basis_valuation (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace valuation_subring_data_reduced_basis_valuation
variable {F : Type} [Field F] [NumberField F]

def norm : valuation_subring_data_reduced_basis_valuation F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def cone_height : valuation_subring_data_reduced_basis_valuation F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def place_compatible {k : Type} [Field k] [NumberField k] [Algebra k F] (w : valuation_subring_data_reduced_basis_valuation F) (v : valuation_subring_data_reduced_basis_valuation k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end valuation_subring_data_reduced_basis_valuation

def discriminant_ratio_log (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def minimal_generators_mod_sq {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def formally_smooth_adic_condition {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), minimal_generators_mod_sq z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure proper_integral_group_object_etale_derivations_galois_spectrum (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] proper_integral_group_object_etale_derivations_galois_spectrum.isIntegral proper_integral_group_object_etale_derivations_galois_spectrum.isProper proper_integral_group_object_etale_derivations_galois_spectrum.smooth proper_integral_group_object_etale_derivations_galois_spectrum.algebra

namespace proper_integral_group_object_etale_derivations_galois_spectrum
variable {k : Type} [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k)

abbrev K : Type := V.X.functionField

structure pointed_stalk_hom (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def pointed_stalk_hom.gen_element_of_index_schanuel_main_existence {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def regular_and_invertible (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ formally_rational_at_point x f ∧ formally_rational_at_point x f⁻¹

def affine_open_spanning (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, formally_rational_at_point x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def max_minors_matrix (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def has_exterior_form (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, formally_rational_at_point x (c a)) ∧
    (∀ a i, formally_rational_at_point x (z a i)) ∧ ω = ∑ a, c a • max_minors_matrix (z a)

variable (V) in
structure divisor_data where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, regular_and_invertible y (eqn x / eqn y)

namespace divisor_data
variable (D : V.divisor_data)

def ratio_regular_on_affine (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, regular_and_invertible x (f / D.eqn x)

def singular_locus : Set V.X := {x | ¬ regular_and_invertible x (D.eqn x)}

def periodic_function_structure (m : ℕ) (f : V.K) : Prop := ∀ x, formally_rational_at_point x (f * D.eqn x ^ m)

def adjoin_is_algebraic_valuation_implication_chain_2 : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.periodic_function_structure m f})

def good_kahler_form (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, has_exterior_form x (f • ω) ↔ formally_rational_at_point x (f * D.eqn x)

def weight_function_structure : Prop := ∃ ω, D.good_kahler_form ω

def stalk_condition_at_closed_points : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ formally_smooth_adic_condition h
end divisor_data

variable (V) in
def real_valued_invariant : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.pointed_stalk_hom F → valuation_subring_data_reduced_basis_valuation F → ℝ

def divisor_data.bounded_height_function (D : V.divisor_data) (l : V.real_valued_invariant) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.ratio_regular_on_affine U f ∧
    affine_open_spanning U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F),
      P.pt ∈ U.1 → P.pt ∉ D.singular_locus → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence f))| ≤ Real.log (w.bound N')

namespace real_valued_invariant
variable (l : V.real_valued_invariant) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F)

def log_height_with_one : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (valuation_subring_data_reduced_basis_valuation k))

def normalized_sum_split_places : ℝ := (∑ᶠ (w : valuation_subring_data_reduced_basis_valuation F) (_ : ∃ v ∈ S, w.place_compatible v), l F P w) / finrank k F

def normalized_height_sum : ℝ := (∑ᶠ (w : valuation_subring_data_reduced_basis_valuation F) (_ : ∀ v ∈ S, ¬ w.place_compatible v), min (l F P w) w.cone_height) / finrank k F
end real_valued_invariant

end proper_integral_group_object_etale_derivations_galois_spectrum
end bounded_height_framework.distance_completeness
