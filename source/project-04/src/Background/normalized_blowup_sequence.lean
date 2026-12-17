import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def locally_principal_ideal {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def normalized_blowup {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  locally_principal_ideal (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), locally_principal_ideal (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure blowup_sequence (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  is_scalar_tower_map : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : is_scalar_tower_map.obj (op 0) ≅ X
  center : ∀ i : ℕ, (is_scalar_tower_map.obj (op i)).IdealSheafData
  blowup_map : ∀ i : ℕ, i < length →
    normalized_blowup (is_scalar_tower_map.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace blowup_sequence

variable {X : Scheme.{u}}

abbrev blowup_sequence_term (s : blowup_sequence X) (i : ℕ) : Scheme.{u} := s.is_scalar_tower_map.obj (op i)

def val_tendsto_inf (s : blowup_sequence X) {i i' : ℕ} (h : i ≤ i') : s.blowup_sequence_term i' ⟶ s.blowup_sequence_term i :=
  s.is_scalar_tower_map.map (homOfLE h).op

def blowup_sequence_step (s : blowup_sequence X) (i : ℕ) : s.blowup_sequence_term (i + 1) ⟶ s.blowup_sequence_term i :=
  s.val_tendsto_inf (Nat.le_succ i)

def stratum_inclusion (s : blowup_sequence X) (i : ℕ) : s.blowup_sequence_term i ⟶ X :=
  s.val_tendsto_inf (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : blowup_sequence X) : Scheme.{u} := s.blowup_sequence_term s.length

def top_stratum_inclusion (s : blowup_sequence X) : s.top ⟶ X := s.stratum_inclusion s.length

theorem stratum_inclusion_compat (s : blowup_sequence X) {i i' : ℕ} (h : i ≤ i') :
    s.val_tendsto_inf h ≫ s.stratum_inclusion i = s.stratum_inclusion i' :=
  Eq.trans (Category.assoc (s.val_tendsto_inf h) (s.val_tendsto_inf (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.val_tendsto_inf h ≫ s.val_tendsto_inf (Nat.zero_le i) = s.val_tendsto_inf (Nat.zero_le i') from
        (s.is_scalar_tower_map.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def pullback_stratum_map (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.stratum_inclusion i') ⟶ pullback φ (s.stratum_inclusion i) :=
  pullback.map φ (s.stratum_inclusion i') φ (s.stratum_inclusion i) (𝟙 X') (s.val_tendsto_inf h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.stratum_inclusion i')).trans (s.stratum_inclusion_compat h).symm)

def strata_in_set (s : blowup_sequence X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.stratum_inclusion i).base x ∈ S

end blowup_sequence

def singular_locus_closed {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def vanishing_ideal_pullback {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def is_standard_local_ring (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def is_regular_embedding {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      is_standard_local_ring (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def stratification_lift {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : blowup_sequence X') (s : blowup_sequence X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.blowup_sequence_term i) (pullback φ (s.stratum_inclusion (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.stratum_inclusion (r i)) = s'.stratum_inclusion i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.blowup_sequence_step i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullback_stratum_map φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.stratum_inclusion (r i))))

abbrev spec_field_extension (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev map_graded_complex {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (spec_field_extension k K)

abbrev base_change_projection_to_X {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : map_graded_complex p K ⟶ X :=
  pullback.fst p (spec_field_extension k K)

abbrev base_change_projection_to_SpecK {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    map_graded_complex p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (spec_field_extension k K)

abbrev stratification_class : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    blowup_sequence X

def resolution_axiom_A (R : stratification_class.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).top_stratum_inclusion ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).top_stratum_inclusion ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).top_stratum_inclusion f.smoothLocus) ∧
    Dense ((R k X f).top_stratum_inclusion.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).strata_in_set ((singular_locus_closed f : TopologicalSpace.Closeds X) : Set X) ∧
    is_regular_embedding (vanishing_ideal_pullback (R k X f).top_stratum_inclusion (singular_locus_closed f))

def resolution_axiom_B (R : stratification_class.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → stratification_lift φ (R k X' f') (R k X f)

def resolution_axiom_C (R : stratification_class.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (map_graded_complex f K)],
    stratification_lift (base_change_projection_to_X f K)
      (R K (map_graded_complex f K) (base_change_projection_to_SpecK f K)) (R k X f)

def resolution_exists : Prop :=
  ∃ R : stratification_class.{u},
    resolution_axiom_A R ∧ resolution_axiom_B R ∧ resolution_axiom_C R

def weak_resolution_exists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end ideal_sheaf_smooth_resolution

end

end
