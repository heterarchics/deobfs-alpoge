import Mathlib
import Background.formally_smooth_witt_vector
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.kahler_differential_etale
import Background.ideal_sheaf_localization_4
import Background.det_ideal_kahler
import Background.affine_scheme_ideal_maps
import Background.scheme_structure_morphism
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem formally_smooth_from_chart {X₁ : Scheme.{u}} {k₁ : Type u} [Field k₁]
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {U₁ : X₁.Opens} {m₁ : ℕ}
    [Algebra k₁ Γ(X₁, U₁)]
    (hk : algebraMap k₁ Γ(X₁, U₁) = structure_morphism_ring_hom k₁ p₁ U₁)
    (hU : IsAffineOpen U₁) (c : tale_chart_data p₁ U₁ m₁) :
    Algebra.FormallySmooth k₁ Γ(X₁, U₁) := by
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) := c.algebra
  have instT : IsScalarTower k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [hk, MvPolynomial.algebraMap_eq]
      exact (c.eval_ring_hom_C_pointwise a).symm
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    c.chart_algebra_formally_etale hU
  exact Algebra.FormallySmooth.comp k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁)

private theorem top_iso_compat_with_sheaf_map {Y : Scheme.{u}} {V₁ W₁ : Y.Opens} (h : W₁ ≤ V₁) :
    Scheme.Hom.appTop (Y.homOfLE h) ≫ W₁.topIso.hom =
      V₁.topIso.hom ≫ Y.presheaf.map (homOfLE h).op := by
  have jacobian_eq : ∀ {A B : (Y.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B),
      Y.presheaf.map g₁ = Y.presheaf.map g₂ := fun g₁ g₂ =>
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq ..
  simp
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((jacobian_eq _ _).trans (Y.presheaf.map_comp _ _))

private theorem vanishing_locus_complement {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : ideal_sheaf_data_restrict I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← ideal_sheaf_data_restrict_eq_comap, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

private theorem span_eq_implies_unit_multiple {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (homogeneous_submodule_as_span : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← homogeneous_submodule_as_span]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [homogeneous_submodule_as_span]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have left_cancellation_x : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := left_cancellation_x _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩

private theorem basis_repr_of_linear_combination {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]

private theorem kaehler_diff_map_repr_compat (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S j)
        = integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S' j := by
    intro j
    simp only [integral_closure_kahler_differential.kaehler_differential_basis_apply, KaehlerDifferential.map_D,
      integral_closure_kahler_differential.algebra_map_commutes_with_construction]
  have hω : ω = ∑ j : ι₀, (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S).repr ω j •
      integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S j :=
    ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S).repr ω j) •
        integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S).repr ω j)
      (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S' j)
  rw [key]
  exact basis_repr_of_linear_combination (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S')
    (fun j => algebraMap S S' ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k₀ ι₀ S).repr ω j)) i

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}

theorem algebra_instance_from_chart (hV : IsAffineOpen V)
    (c : tale_chart_data p V n) (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := structure_morphism_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.chart_algebra_formally_etale hV
    IsUnit ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) →
      ∃ c' : tale_chart_data p V n, ∀ j : Fin n, c'.mv_polynomial_var_image j = w (ULift.up j) := by
  intro h_scalar_det_zero
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have hk : algebraMap k Γ(X, V) = structure_morphism_ring_hom k p V := algebra_map_eq_structure_morphism k p V
  have formally_smooth : Algebra.FormallySmooth k Γ(X, V) := formally_smooth_from_chart hk hV c
  have det_bound_divisibility : IsUnit ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := h_scalar_det_zero
  obtain ⟨f, hfC, hfX, h_smoothness_3⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, V),
        (∀ a : k, f (MvPolynomial.C a) = structure_morphism_ring_hom k p V a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k) w).toRingHom, fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval w (MvPolynomial.C a) = structure_morphism_ring_hom k p V a
      rw [MvPolynomial.aeval_C, hk]
    · show MvPolynomial.aeval w (MvPolynomial.X i) = w i
      rw [MvPolynomial.aeval_X]
    · exact integral_closure_kahler_differential.formally_etale_instance_of_unit_det
        (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)) w det_bound_divisibility
  exact etale_sections_factor_through_coordinates p hV w f hfC hfX
    (formally_etale_implies_etale p hV f hfC h_smoothness_3)

theorem algebra_instance_at_point
    (hV : IsAffineOpen V) (c : tale_chart_data p V n) {x : X} (hx : x ∈ V)
    (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := structure_morphism_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.chart_algebra_formally_etale hV
    ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_v'_property : V' ≤ V) (_ : x ∈ V')
        (c' : tale_chart_data p V' n),
        ∀ j : Fin n,
          c'.mv_polynomial_var_image j = (X.presheaf.map (homOfLE h_v'_property).op).hom (w (ULift.up j)) := by
  intro hg0
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  obtain ⟨g, hgd⟩ : ∃ g : Γ(X, V),
      g = (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i) := ⟨_, rfl⟩
  have hg : g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgd]
    exact hg0
  have hle : X.basicOpen g ≤ V := X.basicOpen_le g
  have h_v_extra : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hxg : x ∈ X.basicOpen g := section_not_in_prime_implies_basic_open hV hx g hg
  let h_field : Algebra k Γ(X, X.basicOpen g) := structure_morphism_algebra k p (X.basicOpen g)
  let stalk_algebra_3 : Algebra Γ(X, V) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, X.basicOpen g) z =
        (X.presheaf.map (homOfLE hle).op).hom z := fun _ => rfl
  have h_scalar_tower_16 : IsScalarTower k Γ(X, V) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (ideal_sheaf_smooth_resolution.structure_morphism_compat_restriction_elem k p hle a).symm
  have h_is_localization_2 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hV.isLocalization_basicOpen g
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g)
      ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i))) := by
    rw [← hgd]
    exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨e, he⟩ := formally_etale_kahler_basis (k := k)
    (S' := Γ(X, X.basicOpen g)) (Submonoid.powers g) w hunit
  have formally_smooth : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    formally_smooth_from_chart (algebra_map_eq_structure_morphism k p (X.basicOpen g)) h_v_extra
      (c.restrict_embedding_to_smaller_subalgebra hle)
  obtain ⟨f, hfC, hfX, h_smoothness_3⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen g),
        (∀ a : k, f (MvPolynomial.C a) = structure_morphism_ring_hom k p (X.basicOpen g) a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) =
          algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen g) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k)
      (fun i : ULift.{u} (Fin n) =>
        algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))).toRingHom,
      fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.C a) = structure_morphism_ring_hom k p (X.basicOpen g) a
      rw [MvPolynomial.aeval_C, algebra_map_eq_structure_morphism k p (X.basicOpen g)]
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.X i) = algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)
      rw [MvPolynomial.aeval_X]
    · exact integral_closure_kahler_differential.formally_etale_instance_of_unit_det e
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) he
  obtain ⟨c', hc'⟩ := etale_sections_factor_through_coordinates p h_v_extra
    (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) f hfC hfX
    (formally_etale_implies_etale p h_v_extra f hfC h_smoothness_3)
  exact ⟨X.basicOpen g, h_v_extra, hle, hxg, c', fun j => (hc' j).trans (halg _)⟩

theorem chart_coordinate_update (hV : IsAffineOpen V) (c : tale_chart_data p V n)
    (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : tale_chart_data p V n,
      c'.mv_polynomial_var_image j₂ = c.mv_polynomial_var_image j₂ + structure_morphism_ring_hom k p V t * c.mv_polynomial_var_image j₁ ∧
        ∀ j : Fin n, j ≠ j₂ → c'.mv_polynomial_var_image j = c.mv_polynomial_var_image j := by
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have hk : algebraMap k Γ(X, V) = structure_morphism_ring_hom k p V := algebra_map_eq_structure_morphism k p V
  have h_basis_ext : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.away_localization_ring_hom :=
    c.chart_algebra_map_eq
  have hypothesis_name : ∀ j : Fin n,
      integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.mv_polynomial_var_image j :=
    fun j => c.chart_aeval_eq j
  have h1 : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.mv_polynomial_var_image j₂) = 1 := by
    rw [← hypothesis_name j₂]
    exact integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
  have h2 : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.mv_polynomial_var_image j₁) = 0 := by
    rw [← hypothesis_name j₁]
    refine integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin n)) Γ(X, V)
      (ULift.up j₂) (ULift.up j₁) ?_
    intro hcon
    exact hj (congrArg ULift.down hcon).symm
  have h3 : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (structure_morphism_ring_hom k p V t) = 0 := by
    rw [← hk]
    simp
  have hpd : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.mv_polynomial_var_image j₂ + structure_morphism_ring_hom k p V t * c.mv_polynomial_var_image j₁) = 1 := by
    simp [Derivation.leibniz, h1, h2, h3]
  obtain ⟨w, w_nonzero, w_ne_zero, h_section_12⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₂) = c.mv_polynomial_var_image j₂ + structure_morphism_ring_hom k p V t * c.mv_polynomial_var_image j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → w (ULift.up j) = c.mv_polynomial_var_image j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₂)
          (KaehlerDifferential.D k Γ(X, V)
            (c.mv_polynomial_var_image j₂ + structure_morphism_ring_hom k p V t * c.mv_polynomial_var_image j₁)) := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.mv_polynomial_var_image i.down) (ULift.up j₂)
      (c.mv_polynomial_var_image j₂ + structure_morphism_ring_hom k p V t * c.mv_polynomial_var_image j₁), ?_, fun j h_ne_erase => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₂ => h_ne_erase (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₂
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (kaehler_differential_coordinate_formula c hk h_basis_ext i.down).symm
  have det_bound_divisibility : IsUnit ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := by
    rw [h_section_12, det_update_eq_repr, ← integral_closure_kahler_differential.kaehler_differential_derivation_apply, hpd]
    exact isUnit_one
  obtain ⟨c', hc'⟩ := algebra_instance_from_chart hV c w det_bound_divisibility
  refine ⟨c', ?_, fun j h_ne_erase => ?_⟩
  · rw [hc' j₂, w_nonzero]
  · rw [hc' j, w_ne_zero j h_ne_erase]

theorem algebra_instance_with_element
    (hV : IsAffineOpen V) (c : tale_chart_data p V n) {x : X} (hx : x ∈ V) (j₁ : Fin n)
    (x' : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := structure_morphism_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.chart_algebra_formally_etale hV
    integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_v'_property : V' ≤ V) (_ : x ∈ V')
        (c' : tale_chart_data p V' n),
        c'.mv_polynomial_var_image j₁ = (X.presheaf.map (homOfLE h_v'_property).op).hom x' ∧
          ∀ j : Fin n, j ≠ j₁ →
            c'.mv_polynomial_var_image j = (X.presheaf.map (homOfLE h_v'_property).op).hom (c.mv_polynomial_var_image j) := by
  intro h_pderiv_zero
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have hpd : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := h_pderiv_zero
  have hk : algebraMap k Γ(X, V) = structure_morphism_ring_hom k p V := algebra_map_eq_structure_morphism k p V
  have h_basis_ext : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.away_localization_ring_hom :=
    c.chart_algebra_map_eq
  obtain ⟨w, w_nonzero, w_ne_zero, h_section_12⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₁) = x' ∧
      (∀ j : Fin n, j ≠ j₁ → w (ULift.up j) = c.mv_polynomial_var_image j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₁) (KaehlerDifferential.D k Γ(X, V) x') := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.mv_polynomial_var_image i.down) (ULift.up j₁) x',
      ?_, fun j h_ne_erase => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₁ => h_ne_erase (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₁
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (kaehler_differential_coordinate_formula c hk h_basis_ext i.down).symm
  have det_bound_divisibility : ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_section_12, det_update_eq_repr, ← integral_closure_kahler_differential.kaehler_differential_derivation_apply]
    exact hpd
  obtain ⟨V', h_v_exists_2, hle, h_x_in_set, c', hc'⟩ :=
    algebra_instance_at_point hV c hx w det_bound_divisibility
  refine ⟨V', h_v_exists_2, hle, h_x_in_set, c', ?_, fun j h_ne_erase => ?_⟩
  · rw [hc' j₁, w_nonzero]
  · rw [hc' j, w_ne_zero j h_ne_erase]

def partial_derivative_via_chart (hV : IsAffineOpen V) (c : tale_chart_data p V n) (j : Fin n)
    (f : Γ(X, V)) : Γ(X, V) :=
  letI algebra_instance_13 : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  letI algebra_instance_7 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  haveI scalar_tower_instance_3 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  haveI formally_etale_algebra : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f

omit [AlgebraicGeometry.Smooth p] in
theorem partial_derivative_let_instance (hV : IsAffineOpen V) (c : tale_chart_data p V n) (j : Fin n)
    (f : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := structure_morphism_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.chart_algebra_formally_etale hV
    partial_derivative_via_chart hV c j f =
      integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f :=
  rfl

private theorem derivation_sum_eval_dual_derivations_existence_3 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]

omit [AlgebraicGeometry.Smooth p] in
private theorem partial_derivative_change_of_chart {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : tale_chart_data p W n₁) (c₂ : tale_chart_data p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    partial_derivative_via_chart hW c₂ j f =
      ∑ i : Fin n₁, partial_derivative_via_chart hW c₂ j (c₁.mv_polynomial_var_image i) * partial_derivative_via_chart hW c₁ i f := by
  classical
  let inst_field : Algebra k Γ(X, W) := structure_morphism_algebra k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = partial_derivative_via_chart hW c₂ j z := by
    let c_algebra : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have h_scalar_tower_5 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.chart_scalar_tower
    have h_formally_etale_9 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.chart_algebra_formally_etale hW
    exact ⟨integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let alg_instance_4 : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have h_scalar_tower_13 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.chart_scalar_tower
  have formally_etale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.chart_algebra_formally_etale hW
  have hypothesis_name : ∀ i : ULift.{u} (Fin n₁),
      integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.mv_polynomial_var_image i.down := by
    rintro ⟨i⟩
    exact c₁.chart_aeval_eq i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        partial_derivative_via_chart hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := integral_closure_kahler_differential.derivation_basis_expansion_integral_closure_kahler_differential k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [derivation_sum_eval_dual_derivations_existence_3]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [hypothesis_name i, hpd i, hD]

omit [AlgebraicGeometry.Smooth p] in
private theorem partial_derivative_of_coordinate (hV : IsAffineOpen V) (c : tale_chart_data p V n)
    (j : Fin n) : partial_derivative_via_chart hV c j (c.mv_polynomial_var_image j) = 1 := by
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have hypothesis_name : integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.mv_polynomial_var_image j :=
    c.chart_aeval_eq j
  show integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.mv_polynomial_var_image j) = 1
  rw [← hypothesis_name]
  exact integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)

omit [AlgebraicGeometry.Smooth p] in
private theorem dual_basis_vanishes_off_diagonal (hV : IsAffineOpen V) (c : tale_chart_data p V n)
    (j i : Fin n) (h : j ≠ i) : partial_derivative_via_chart hV c j (c.mv_polynomial_var_image i) = 0 := by
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have hypothesis_name : integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.mv_polynomial_var_image i :=
    c.chart_aeval_eq i
  show integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.mv_polynomial_var_image i) = 0
  rw [← hypothesis_name]
  refine integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)

omit [AlgebraicGeometry.Smooth p] in
private theorem dual_basis_kronecker_delta (hV : IsAffineOpen V) (c : tale_chart_data p V n)
    (j i : Fin n) :
    partial_derivative_via_chart hV c j (c.mv_polynomial_var_image i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact partial_derivative_of_coordinate hV c i
  · rw [if_neg h]
    exact dual_basis_vanishes_off_diagonal hV c j i (fun hc => h hc.symm)

omit [AlgebraicGeometry.Smooth p] in
private theorem dual_basis_linear (hV : IsAffineOpen V) (c : tale_chart_data p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    partial_derivative_via_chart hV c j (a + structure_morphism_ring_hom k p V t * b) =
      partial_derivative_via_chart hV c j a + structure_morphism_ring_hom k p V t * partial_derivative_via_chart hV c j b := by
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have hk : algebraMap k Γ(X, V) = structure_morphism_ring_hom k p V := algebra_map_eq_structure_morphism k p V
  have h3 : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (structure_morphism_ring_hom k p V t) = 0 := by
    rw [← hk]
    simp
  show integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + structure_morphism_ring_hom k p V t * b)
    = integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + structure_morphism_ring_hom k p V t *
        integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]

omit [AlgebraicGeometry.Smooth p] in
private theorem dual_basis_leibniz (hV : IsAffineOpen V) (c : tale_chart_data p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    partial_derivative_via_chart hV c j (a * b) =
      a * partial_derivative_via_chart hV c j b + b * partial_derivative_via_chart hV c j a := by
  let inst_field : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  show integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

omit [AlgebraicGeometry.Smooth p] in
private theorem dual_basis_change_of_basis (hV : IsAffineOpen V)
    (c c' : tale_chart_data p V n) (j : Fin n) (f : Γ(X, V)) :
    partial_derivative_via_chart hV c' j f =
      ∑ i : Fin n, partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image i) * partial_derivative_via_chart hV c i f :=
  partial_derivative_change_of_chart hV c c' j f

theorem dual_basis_row_operation (hV : IsAffineOpen V)
    (c : tale_chart_data p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : tale_chart_data p V n,
      c'.mv_polynomial_var_image j₂ = c.mv_polynomial_var_image j₂ + structure_morphism_ring_hom k p V t * c.mv_polynomial_var_image j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.mv_polynomial_var_image j = c.mv_polynomial_var_image j) ∧
      (∀ f : Γ(X, V),
        partial_derivative_via_chart hV c' j₁ f =
          partial_derivative_via_chart hV c j₁ f -
            structure_morphism_ring_hom k p V t * partial_derivative_via_chart hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        partial_derivative_via_chart hV c' j f = partial_derivative_via_chart hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := chart_coordinate_update hV c j₁ j₂ hj t
  have hc1 : c'.mv_polynomial_var_image j₁ = c.mv_polynomial_var_image j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image j₂) =
      partial_derivative_via_chart hV c' j (c'.mv_polynomial_var_image j₂) -
        structure_morphism_ring_hom k p V t * partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image j₁) := by
    intro j
    have happ : partial_derivative_via_chart hV c' j (c'.mv_polynomial_var_image j₂) =
        partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image j₂) +
          structure_morphism_ring_hom k p V t * partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image j₁) := by
      rw [h1]
      exact dual_basis_linear hV c' j (c.mv_polynomial_var_image j₂) (c.mv_polynomial_var_image j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then structure_morphism_ring_hom k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, dual_basis_kronecker_delta hV c' j j₂, dual_basis_kronecker_delta hV c' j j₁]
      by_cases j_eq_j_prime : j = j₁
      · simp [j_eq_j_prime]
      · simp [j_eq_j_prime, Ne.symm j_eq_j_prime]
    · rw [← h2 i hi, dual_basis_kronecker_delta hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [dual_basis_change_of_basis hV c c' j₁ f]
    have log_height_bound : ∀ i : Fin n,
        partial_derivative_via_chart hV c' j₁ (c.mv_polynomial_var_image i) * partial_derivative_via_chart hV c i f =
          (if i = j₁ then partial_derivative_via_chart hV c j₁ f else 0) +
            (if i = j₂ then
              -(structure_morphism_ring_hom k p V t * partial_derivative_via_chart hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases norm_inv_two_i_complex_le_one : i = j₂
        · simp [norm_inv_two_i_complex_le_one, Ne.symm hj]
        · simp [hi1, norm_inv_two_i_complex_le_one]
    simp only [log_height_bound]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f h_ne_erase
    rw [dual_basis_change_of_basis hV c c' j f]
    have log_height_bound : ∀ i : Fin n,
        partial_derivative_via_chart hV c' j (c.mv_polynomial_var_image i) * partial_derivative_via_chart hV c i f =
          (if i = j then partial_derivative_via_chart hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg h_ne_erase, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [log_height_bound]
    simp

omit [AlgebraicGeometry.Smooth p] in
private theorem restriction_compatible_with_presheaf_map (c : tale_chart_data p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.restrict_embedding_to_smaller_subalgebra hWV).away_localization_ring_hom =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.away_localization_ring_hom := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, tale_chart_data.eval_ring_hom_C_pointwise, tale_chart_data.eval_ring_hom_C_pointwise,
      ideal_sheaf_smooth_resolution.structure_morphism_compat_restriction_elem]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, tale_chart_data.eval_ring_hom_X_maps_to_coord, tale_chart_data.eval_ring_hom_X_maps_to_coord]
    exact ideal_sheaf_smooth_resolution.tale_chart_data.restriction_compatible_with_sheaf_map c hWV i

omit [AlgebraicGeometry.Smooth p] in
private theorem dual_basis_natural_in_restriction (hV : IsAffineOpen V) (c : tale_chart_data p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (partial_derivative_via_chart hV c j f)
      = partial_derivative_via_chart hW (c.restrict_embedding_to_smaller_subalgebra hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let alg_morphism_2 : Algebra k Γ(X, V) := structure_morphism_algebra k p V
  let alg_struct_3 : Algebra k Γ(X, W) := structure_morphism_algebra k p W
  let alg_instance_2 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let alg_structure_3 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict_embedding_to_smaller_subalgebra hWV).algebra
  let alg_instance_5 : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have h_scalar_tower_11 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_scalar_tower
  have scalar_tower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict_embedding_to_smaller_subalgebra hWV).chart_scalar_tower
  have formally_etale_2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.chart_algebra_formally_etale hV
  have formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict_embedding_to_smaller_subalgebra hWV).chart_algebra_formally_etale hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have h_scalar_tower_19 : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (ideal_sheaf_smooth_resolution.structure_morphism_compat_restriction_elem k p hWV a).symm
  have h_scalar_tower_4 : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.restrict_embedding_to_smaller_subalgebra hWV).away_localization_ring_hom z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.away_localization_ring_hom z)
      rw [restriction_compatible_with_presheaf_map c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (kaehler_diff_map_repr_compat k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : partial_derivative_via_chart hV c j f
      = (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : partial_derivative_via_chart hW (c.restrict_embedding_to_smaller_subalgebra hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key

private theorem prime_ideal_preserved_under_restriction {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (hy_witness : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, hy_witness⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    section_not_in_prime_implies_basic_open hW₁ hy_witness _ hcon
  have germ_eq_f : (X.presheaf.germ W₁ y hy_witness).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← germ_eq_f]
    exact (X.mem_basicOpen _ y hy_witness).mp h1
  exact not_in_basic_open_of_ideal_membership hV₁ hyV f hf h2

omit [AlgebraicGeometry.Smooth p] in
theorem ideal_sheaf_data_algebra_instance
    (hV : IsAffineOpen V) (c : tale_chart_data p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : coordinate_assignment_compatible c γ N) (witness_exists : index_assignment_injective γ N.length)
    (h_regular_embedding_2 : locally_split_by_chart p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (h_alpha_coord_eq : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := structure_morphism_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.chart_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.chart_algebra_formally_etale hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      partial_derivative_via_chart hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have cubic_diophantine_bound_for_helper_fn : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      partial_derivative_via_chart hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, h_embedding_6, hainj, h_embedding_2, h_gauss_emb_2⟩ := h_regular_embedding_2.elim_2
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have h_head_eq_3 : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, h_embedding_6 0 = some t := by
    rcases h_alg_independent_2 : h_embedding_6 0 with _ | t
    · exfalso
      have htop : ideal_sheaf_data_restrict ((H :: N)[0]'hlen0) U = ⊤ := h_embedding_2 0 hlen0 h_alg_independent_2
      rw [h_head_eq_3] at htop
      exact (vanishing_locus_complement H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have h_sub_map_le_sub : ideal_sheaf_data_restrict H U = c₂.pullback_ideal {t} := by
    have h1 := h_gauss_emb_2 0 hlen0 t hat
    rwa [h_head_eq_3] at h1
  have h_mem_inf : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨h_finitely_generated, h_basic_open_le_4, h_basic_open_le⟩ := hV.exists_basicOpen_le (⟨x, h_mem_inf⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, affine_open_image, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen h_finitely_generated, hV.basicOpen h_finitely_generated, X.basicOpen_le h_finitely_generated,
      le_trans h_basic_open_le_4 inf_le_left, h_basic_open_le⟩
  have le_of_kernel : ideal_sheaf_data_restrict H W = (c₂.restrict_embedding_to_smaller_subalgebra hWU).pullback_ideal {t} :=
    section_restriction_compat hWU c₂ H {t} h_sub_map_le_sub
  have ideal_span_eq : H.ideal ⟨W, affine_open_image⟩ = Ideal.span {(c₂.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image t} := by
    have h1 := (c₂.restrict_embedding_to_smaller_subalgebra hWU).ideal_sheaf_data_span affine_open_image H {t} le_of_kernel
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_monomial_in : H.ideal ⟨W, affine_open_image⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := ideal_sheaf_data_restriction_span H hV affine_open_image hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := span_eq_implies_unit_multiple
    (covering_nonzero_divisors affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t) (h_monomial_in.symm.trans ideal_span_eq)
  have fr_implies_property : (c₂.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image t ∈ (affine_open_image.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine ideal_sheaf_support_ideal_containment H affine_open_image hxW hxH ?_
    rw [ideal_span_eq]
    exact Ideal.mem_span_singleton_self _
  have h_surj_10 : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      partial_derivative_via_chart affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t ((c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j) ∈
        (affine_open_image.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, h_lt_self⟩
    have strong_approximation : ideal_sheaf_data_restrict (N[i]'hi) V = c.pullback_ideal {j} := (hγ i hi).2 j h_lt_self
    have h_cross_ratio : ideal_sheaf_data_restrict (N[i]'hi) W = (c.restrict_embedding_to_smaller_subalgebra hWV).pullback_ideal {j} :=
      section_restriction_compat hWV c (N[i]'hi) {j} strong_approximation
    have h_ideal_mem_3 : (N[i]'hi).ideal ⟨W, affine_open_image⟩
        = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j} := by
      have h1 := (c.restrict_embedding_to_smaller_subalgebra hWV).ideal_sheaf_data_span affine_open_image (N[i]'hi) {j} h_cross_ratio
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have index_lt : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have h_succ_index_eq : (H :: N)[i + 1]'index_lt = N[i]'hi := rfl
    obtain ⟨s, map_6⟩ : ∃ s : Fin m, h_embedding_6 (i + 1) = some s := by
      rcases h_alg_independent_2 : h_embedding_6 (i + 1) with _ | s
      · exfalso
        have htop := h_embedding_2 (i + 1) index_lt h_alg_independent_2
        rw [h_succ_index_eq] at htop
        exact (vanishing_locus_complement (N[i]'hi) htop hxU) (h_alpha_coord_eq i hi j h_lt_self)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) index_lt t hat (by rw [map_6, heq])
      omega
    have h_param_bound_4 : ideal_sheaf_data_restrict (N[i]'hi) U = c₂.pullback_ideal {s} := by
      have h1 := h_gauss_emb_2 (i + 1) index_lt s map_6
      rwa [h_succ_index_eq] at h1
    have h_sheaf_restrict_eq : ideal_sheaf_data_restrict (N[i]'hi) W = (c₂.restrict_embedding_to_smaller_subalgebra hWU).pullback_ideal {s} :=
      section_restriction_compat hWU c₂ (N[i]'hi) {s} h_param_bound_4
    have ideal_member : (N[i]'hi).ideal ⟨W, affine_open_image⟩
        = Ideal.span {(c₂.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image s} := by
      have h1 := (c₂.restrict_embedding_to_smaller_subalgebra hWU).ideal_sheaf_data_span affine_open_image (N[i]'hi) {s} h_sheaf_restrict_eq
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, h_j_bound_3⟩ := span_eq_implies_unit_multiple
      (covering_nonzero_divisors affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) s) (h_ideal_mem_3.symm.trans ideal_member)
    have hsq : (c₂.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image s ∈ (affine_open_image.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine ideal_sheaf_support_ideal_containment (N[i]'hi) affine_open_image hxW (h_alpha_coord_eq i hi j h_lt_self) ?_
      rw [ideal_member]
      exact Ideal.mem_span_singleton_self _
    rw [h_j_bound_3, dual_basis_leibniz,
      dual_basis_vanishes_off_diagonal affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have element_decomposition := partial_derivative_change_of_chart affine_open_image (c.restrict_embedding_to_smaller_subalgebra hWV) (c₂.restrict_embedding_to_smaller_subalgebra hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : partial_derivative_via_chart affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (affine_open_image.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [element_decomposition]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases almost_every : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (h_surj_10 i almost_every)
    · refine Ideal.mul_mem_left _ _ ?_
      have h_gamma_neq : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl absurd_contradiction
        exact almost_every ⟨l, hl, absurd_contradiction⟩
      have h1 := cubic_diophantine_bound_for_helper_fn i h_gamma_neq
      have h2 := prime_ideal_preserved_under_restriction hV affine_open_image hWV hx hxW _ h1
      rw [dual_basis_natural_in_restriction hV c affine_open_image hWV i g] at h2
      exact h2
  have hgt : partial_derivative_via_chart affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image t *
        partial_derivative_via_chart affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t u := by
    rw [hgu, dual_basis_leibniz, partial_derivative_of_coordinate]
  rw [hgt] at hsum
  have h_exists_u : u ∈ (affine_open_image.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image t *
        partial_derivative_via_chart affine_open_image (c₂.restrict_embedding_to_smaller_subalgebra hWU) t u
        ∈ (affine_open_image.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ fr_implies_property
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (affine_open_image.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_exists_u hu)

end ideal_sheaf_smooth_resolution
