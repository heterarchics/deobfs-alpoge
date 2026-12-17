import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import Proofs.galois_fixing_subgroups

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry MonObj

structure proper_integral_group_object_etale_derivations_galois_spectrum (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] proper_integral_group_object_etale_derivations_galois_spectrum.grp proper_integral_group_object_etale_derivations_galois_spectrum.proper proper_integral_group_object_etale_derivations_galois_spectrum.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : proper_integral_group_object_etale_derivations_galois_spectrum F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev proper_integral_group_object_etale_derivations_galois_spectrum.injective_nonzero_galois_stable (A : proper_integral_group_object_etale_derivations_galois_spectrum F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def perm_preserves_agreement_sets {A : proper_integral_group_object_etale_derivations_galois_spectrum F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.injective_nonzero_galois_stable i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.restrict_embedding_to_smaller_subalgebra {k M : intermediate_field_Q_galois_automorphisms_alg_closure} (h : k ≤ M) :
    field_fixing_subgroup M →* field_fixing_subgroup k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometrically_integral_of_dominant {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure.is_frobenius_approx (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def proper_integral_group_object_etale_derivations_galois_spectrum.torsion_fixed_by_automorphism (A : proper_integral_group_object_etale_derivations_galois_spectrum F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ fixing_subgroup_galois_automorphisms_alg_closure (Set.range i), galois_automorphisms_alg_closure.is_frobenius_approx e 1 ψ → ∀ P : A.injective_nonzero_galois_stable i, P ^ N = 1 →
    perm_preserves_agreement_sets ψ P P

end

def uniform_torsion_invariance : Prop :=
  ∀ (M : intermediate_field_Q_galois_automorphisms_alg_closure) [NumberField M] (A : proper_integral_group_object_etale_derivations_galois_spectrum M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : alg_closure_Q →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.torsion_fixed_by_automorphism (algebraMap M alg_closure_Q) e N

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : proper_integral_group_object_etale_derivations_galois_spectrum F} {i : F →+* Ω}

noncomputable def automorphism_induced_over_morphism (ψ : fixing_subgroup_galois_automorphisms_alg_closure (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def torsion_action_by_automorphism (A : proper_integral_group_object_etale_derivations_galois_spectrum F) (ψ : fixing_subgroup_galois_automorphisms_alg_closure (Set.range i)) :
    A.injective_nonzero_galois_stable i →* A.injective_nonzero_galois_stable i where
  toFun P := automorphism_induced_over_morphism ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem equivalence_iff_action_fixes (ψ : fixing_subgroup_galois_automorphisms_alg_closure (Set.range i)) {P Q : A.injective_nonzero_galois_stable i} :
    perm_preserves_agreement_sets ψ.1 P Q ↔ torsion_action_by_automorphism A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

end

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spec_map_of_ring_hom_etale_derivations_galois_spectrum (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev over_category_object_from_ring_hom (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spec_map_of_ring_hom_etale_derivations_galois_spectrum i)

noncomputable def over_morphism_from_compatible_hom_etale_derivations_galois_spectrum {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    over_category_object_from_ring_hom i' ⟶ over_category_object_from_ring_hom i :=
  Over.homMk (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ) (by
    simp only [Over.mk_hom, spec_map_of_ring_hom_etale_derivations_galois_spectrum, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def additive_monoid_hom_to_obj (A : proper_integral_group_object_etale_derivations_galois_spectrum F) (i : F →+* R) : Type := Additive (over_category_object_from_ring_hom i ⟶ A.X)

open MonObj in
noncomputable instance (A : proper_integral_group_object_etale_derivations_galois_spectrum F) (i : F →+* R) : AddCommGroup (additive_monoid_hom_to_obj A i) :=
  inferInstanceAs (AddCommGroup (Additive (over_category_object_from_ring_hom i ⟶ A.X)))

def additive_monoid_hom_to_obj.to_monoid_hom {A : proper_integral_group_object_etale_derivations_galois_spectrum F} {i : F →+* R} (P : additive_monoid_hom_to_obj A i) :
    over_category_object_from_ring_hom i ⟶ A.X := Additive.toMul P

noncomputable def additive_monoid_hom_to_obj.to_left_component {A : proper_integral_group_object_etale_derivations_galois_spectrum F} {i : F →+* R} (P : additive_monoid_hom_to_obj A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.to_monoid_hom.left

theorem additive_monoid_hom_to_obj.ext {A : proper_integral_group_object_etale_derivations_galois_spectrum F} {i : F →+* R} {P Q : additive_monoid_hom_to_obj A i}
    (h : P.to_left_component = Q.to_left_component) : P = Q :=
  Over.OverMorphism.ext (f := P.to_monoid_hom) (g := Q.to_monoid_hom) h

noncomputable def additive_monoid_hom_to_obj.pair_data_map (A : proper_integral_group_object_etale_derivations_galois_spectrum F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : additive_monoid_hom_to_obj A i →+ additive_monoid_hom_to_obj A i' where
  toFun P := Additive.ofMul (over_morphism_from_compatible_hom_etale_derivations_galois_spectrum ψ h ≫ P.to_monoid_hom)
  map_zero' := MonObj.comp_one (over_morphism_from_compatible_hom_etale_derivations_galois_spectrum ψ h)
  map_add' P Q := MonObj.comp_mul (over_morphism_from_compatible_hom_etale_derivations_galois_spectrum ψ h) P.to_monoid_hom Q.to_monoid_hom

noncomputable def topological_krull_dim_nat_etale_derivations_galois_spectrum (A : proper_integral_group_object_etale_derivations_galois_spectrum F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure}

abbrev height_one_spectrum_adic (A : proper_integral_group_object_etale_derivations_galois_spectrum K) : Type := additive_monoid_hom_to_obj A (algebraMap K alg_closure_Q)

theorem galois_action_preserves_algebra_map (g : field_fixing_subgroup K) :
    (g.1 : alg_closure_Q →+* alg_closure_Q).comp (algebraMap K alg_closure_Q) = algebraMap K alg_closure_Q :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : proper_integral_group_object_etale_derivations_galois_spectrum K) : DistribMulAction (field_fixing_subgroup K) (height_one_spectrum_adic A) where
  smul g P := additive_monoid_hom_to_obj.pair_data_map A (g.1 : alg_closure_Q →+* alg_closure_Q) (galois_action_preserves_algebra_map g) P
  one_smul P := by
    apply additive_monoid_hom_to_obj.ext
    show spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id alg_closure_Q) ≫ P.to_left_component = _
    simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]
  mul_smul g h P := by
    apply additive_monoid_hom_to_obj.ext
    show spec_map_of_ring_hom_etale_derivations_galois_spectrum ((g.1 : alg_closure_Q →+* alg_closure_Q).comp (h.1 : alg_closure_Q →+* alg_closure_Q)) ≫
      P.to_left_component =
      spec_map_of_ring_hom_etale_derivations_galois_spectrum (g.1 : alg_closure_Q →+* alg_closure_Q) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum
        (h.1 : alg_closure_Q →+* alg_closure_Q) ≫ P.to_left_component
    simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]
  smul_zero g := map_zero (additive_monoid_hom_to_obj.pair_data_map A _ (galois_action_preserves_algebra_map g))
  smul_add g := map_add (additive_monoid_hom_to_obj.pair_data_map A _ (galois_action_preserves_algebra_map g))

abbrev valuation_subring_data_reduced_basis_valuation (K : intermediate_field_Q_galois_automorphisms_alg_closure) := HeightOneSpectrum (𝓞 K)

structure height_one_prime_structure (w : valuation_subring_data_reduced_basis_valuation K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : alg_closure_Q →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : alg_closure_Q)‖ < 1

attribute [instance] height_one_prime_structure.prime

def mem_ideal_of_int (w : valuation_subring_data_reduced_basis_valuation K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def residue_field_cardinality_etale_derivations_galois_spectrum (w : valuation_subring_data_reduced_basis_valuation K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def galois_orbit_condition (w : valuation_subring_data_reduced_basis_valuation K) (g : field_fixing_subgroup K) : Prop :=
  ∃ E : height_one_prime_structure w, near_identity_mod_p E.e 1 g.1

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure}
section smooth_frame_approximation_height_bounds

open Classical in
noncomputable def section_to_ring_hom_eval {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure uniformizable_at_zero {X : proper_integral_group_object_etale_derivations_galois_spectrum F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ additive_monoid_hom_to_obj X σ) : Prop where
  surj : Function.Surjective u
  V_smoothness_transfer : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => section_to_ring_hom_eval (u z).to_left_component V s)
      {z | ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).to_left_component ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => section_to_ring_hom_eval (u z).to_left_component U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end smooth_frame_approximation_height_bounds

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem spec_map_comp_etale_derivations_galois_spectrum {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : spec_map_of_ring_hom_etale_derivations_galois_spectrum g ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum f = spec_map_of_ring_hom_etale_derivations_galois_spectrum (g.comp f) := by
  simp only [spec_map_of_ring_hom_etale_derivations_galois_spectrum, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem polarization_base_change {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {i : K →+* R} (P : additive_monoid_hom_to_obj A i) :
    P.to_left_component ≫ A.X.hom = spec_map_of_ring_hom_etale_derivations_galois_spectrum i :=
  Over.w P.to_monoid_hom

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure}

structure has_finite_uniformization_data (X : proper_integral_group_object_etale_derivations_galois_spectrum K) where
  U : X.X.left.Opens
  t : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) → ℂ) →+ additive_monoid_hom_to_obj X σ, uniformizable_at_zero t u

def uniformization_conjecture_etale_derivations_galois_spectrum_2 : Prop := ∀ (K : intermediate_field_Q_galois_automorphisms_alg_closure) (X : proper_integral_group_object_etale_derivations_galois_spectrum K), Nonempty (has_finite_uniformization_data X)

def uniformization_kernel_dense_etale_derivations_galois_spectrum_2 : Prop :=
  ∀ (K : intermediate_field_Q_galois_automorphisms_alg_closure) (X : proper_integral_group_object_etale_derivations_galois_spectrum K) (U : X.X.left.Opens) (t : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) → ℂ) →+ additive_monoid_hom_to_obj X σ), uniformizable_at_zero t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) → ℂ)) = ⊤

def torsion_cardinality_formula : Prop :=
  ∀ (K : intermediate_field_Q_galois_automorphisms_alg_closure) (X : proper_integral_group_object_etale_derivations_galois_spectrum K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := additive_monoid_hom_to_obj X i) n).ker = n ^ (2 * topological_krull_dim_nat_etale_derivations_galois_spectrum X)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField IsDedekindDomain

def torsion_surjective_and_card : Prop :=
  ∀ (K : intermediate_field_Q_galois_automorphisms_alg_closure) (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := height_one_spectrum_adic A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := height_one_spectrum_adic A) n).ker = n ^ (2 * topological_krull_dim_nat_etale_derivations_galois_spectrum A)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem finite_stabilizer_of_point {A : proper_integral_group_object_etale_derivations_galois_spectrum K} (P : height_one_spectrum_adic A) :
    ∃ S : Finset alg_closure_Q, ∀ g : field_fixing_subgroup K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of alg_closure_Q)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.to_left_component x))
  have hr : Set.range P.to_left_component ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.to_left_component hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.to_left_component := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K alg_closure_Q) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact polarization_base_change P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => additive_monoid_hom_to_obj.ext ?_⟩
  show spec_map_of_ring_hom_etale_derivations_galois_spectrum (g.1 : alg_closure_Q →+* alg_closure_Q) ≫ P.to_left_component = _
  rw [← e, ← Category.assoc, spec_map_of_ring_hom_etale_derivations_galois_spectrum, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of alg_closure_Q => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem spec_automorphism_section_pullback {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (spec_map_of_ring_hom_etale_derivations_galois_spectrum σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, section_to_ring_hom_eval (spec_map_of_ring_hom_etale_derivations_galois_spectrum σ ≫ x) U s = σ (section_to_ring_hom_eval x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : spec_map_of_ring_hom_etale_derivations_galois_spectrum σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (spec_map_of_ring_hom_etale_derivations_galois_spectrum σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [section_to_ring_hom_eval, section_to_ring_hom_eval, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (spec_map_of_ring_hom_etale_derivations_galois_spectrum σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem torsion_kernel_finite (h : torsion_surjective_and_card) (X : proper_integral_group_object_etale_derivations_galois_spectrum K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := height_one_spectrum_adic X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem finite_set_stabilizer {X : proper_integral_group_object_etale_derivations_galois_spectrum K} {s : Set (height_one_spectrum_adic X)} (hs : s.Finite) :
    ∃ S : Finset alg_closure_Q, ∀ g : field_fixing_subgroup K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : height_one_spectrum_adic X => finite_stabilizer_of_point P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField
variable {K : intermediate_field_Q_galois_automorphisms_alg_closure}

abbrev height_one_prime_structure.g_fixes_elliptic_point {w : valuation_subring_data_reduced_basis_valuation K} (E : height_one_prime_structure w) (g : field_fixing_subgroup K) : Prop :=
  near_identity_mod_p E.e 1 g.1

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

end
