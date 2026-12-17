module
public import Proofs.graded_complex_coefficient_chain
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def graded_complex.graded_piece_submodule_graded_flatness_complex (C : graded_complex ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → add_monoid_algebra_int_indexed ι B) where
  carrier := {v | ∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v l) ∧ coeff_support_sum_eq (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} boolean_component_weight hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (boolean_component_weight l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (boolean_component_weight l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v boolean_component_weight l := by
    constructor
    · intro a ha i hi
      exact (boolean_component_weight l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (boolean_component_weight l).2 a (Finsupp.support_smul ha)

abbrev graded_complex.graded_piece_quotient (C : graded_complex ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.graded_piece_submodule_graded_flatness_complex 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (mv_polynomial_to_add_monoid_algebra_hom ι B))).restrictScalars B)
    (C.graded_piece_submodule_graded_flatness_complex 1 J d)).comap (C.graded_piece_submodule_graded_flatness_complex 0 J d).subtype

def flat_exact_sequence_prop : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def flat_graded_piece_induction_base : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : graded_complex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.graded_piece_quotient J d)

def flat_graded_full_induction_step : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.decomposition_property_graded_complex_exactness 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.graded_piece_quotient J m)) →
    Module.Flat B (C.cohomology_at_zero m)

def flat_main_implication_graded_flatness_complex : Prop := flat_exact_sequence_prop.{u} → flat_graded_full_induction_step.{u}

def flat_eventual_graded_flatness : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.cohomology_at_zero d)

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
