import Mathlib
import Background.blowup_factorization
import Background.smooth_etale_schemes
import Background.affine_smooth_pullback
import Background.ideal_sheaf_localization_4
import Background.stalk_krull_dimension
import Background.scheme_structure_morphism
import Background.affine_open_neighborhoods
import Background.closed_immersion_pullback
import Background.krull_dim_local_bound
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem scheme_dim_eq_of_krull_dim_eq {V P : Scheme.{u}}
    (h : topologicalKrullDim ↥V = topologicalKrullDim ↥P) :
    scheme_dim V = scheme_dim P := by
  rw [scheme_dim_unfold, scheme_dim_unfold, h]

theorem stalk_krull_dim_open_embedding (X : Scheme.{u}) (U : X.Opens) (x : U.toScheme) :
    ringKrullDim (U.toScheme.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (U.ι.base x)) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι x) := inferInstance
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso (Scheme.Hom.stalkMap U.ι x)).commRingCatIsoToRingEquiv).symm

private theorem stalk_noetherian_open_subscheme {X : Scheme.{u}} (U : X.Opens)
    (y : U.toScheme) (h : IsNoetherianRing (X.presheaf.stalk (U.ι.base y))) :
    IsNoetherianRing (U.toScheme.presheaf.stalk y) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι y) := inferInstance
  have := h
  exact isNoetherianRing_of_ringEquiv _
    (asIso (Scheme.Hom.stalkMap U.ι y)).commRingCatIsoToRingEquiv

theorem fiber_dim_bound_stalk_krull {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.etale_map
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    stalk_noetherian_open_subscheme U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
    etale_stalk_krull_dim_le_m c.map (⟨x, hx⟩ : U.toScheme)
  rw [stalk_krull_dim_open_embedding X U (⟨x, hx⟩ : U.toScheme)] at h1
  exact h1

theorem fiber_dim_lower_bound_topological_krull {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (hU : IsAffineOpen U)
    (kernel_nonzero : (U : Set ↥X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  obtain ⟨x, hx, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := affine_open_closed_point_in_ambient U hU kernel_nonzero
  have : IsAffine U.toScheme := hU
  have := c.etale_map
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    stalk_noetherian_open_subscheme U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      = ((m : ℕ∞) : WithBot ℕ∞) :=
    etale_closed_point_stalk_krull_dim_eq_m c.map (⟨x, hx⟩ : U.toScheme) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h2 := stalk_krull_dim_open_embedding X U (⟨x, hx⟩ : U.toScheme)
  have h3 := stalk_dim_le_scheme_dim X (U.ι.base (⟨x, hx⟩ : U.toScheme))
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) := h1.symm
    _ = ringKrullDim (X.presheaf.stalk (U.ι.base (⟨x, hx⟩ : U.toScheme))) := h2
    _ ≤ topologicalKrullDim ↥X := h3

private theorem formally_unramified_field_is_field (K : Type v) (D : Type w) [Field K]
    [CommRing D] [IsDomain D] [Algebra K D] [Algebra.EssFiniteType K D]
    [Algebra.FormallyUnramified K D] : IsField D := by
  have : Algebra.FormallyUnramified D (FractionRing D) :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors D)
  have : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) (nonZeroDivisors D)
  have : Algebra.FormallyUnramified K (FractionRing D) :=
    Algebra.FormallyUnramified.comp K D (FractionRing D)
  have : Algebra.EssFiniteType K (FractionRing D) :=
    Algebra.EssFiniteType.comp K D (FractionRing D)
  have : Algebra.IsSeparable K (FractionRing D) :=
    (Algebra.FormallyUnramified.iff_isSeparable K (FractionRing D)).mp inferInstance
  have : Algebra.IsIntegral K D :=
    ⟨fun y => (Algebra.IsSeparable.isIntegral K (algebraMap D (FractionRing D) y)).tower_bot
      (IsFractionRing.injective D (FractionRing D))⟩
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

private theorem formally_unramified_prime_fiber_is_trivial (R : Type v) (D : Type w) [CommRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.EssFiniteType R D]
    [Algebra.FormallyUnramified R D]
    (p : Ideal R) (hp : p.IsPrime) (existence_of_differentiable_determinant_function : ∀ r : R, algebraMap R D r = 0 ↔ r ∈ p)
    (Q : Ideal D) (hQ : Q.IsPrime) (one_minus_eps_commutes_with_ad : ∀ r : R, algebraMap R D r ∈ Q → r ∈ p) :
    Q = ⊥ := by
  have := hp
  have := hQ
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : Submonoid D, M = Submonoid.map (algebraMap R D) p.primeCompl :=
    ⟨_, rfl⟩
  have h_nonzero_support_iff : ∀ r : R, r ∈ p.primeCompl → algebraMap R D r ∈ M := by
    intro r hr
    rw [matrix_def_proof]
    exact Submonoid.mem_map.mpr ⟨r, hr, rfl⟩
  have place_log_norm_bound : M ≤ nonZeroDivisors D := by
    intro z hz
    rw [matrix_def_proof] at hz
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hz
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact hr ((existence_of_differentiable_determinant_function r).mp h0)
  have : IsDomain (Localization M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization M) place_log_norm_bound
  have : Algebra.FormallyUnramified D (Localization M) :=
    Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType D (Localization M) :=
    Algebra.EssFiniteType.of_isLocalization (Localization M) M
  have : Algebra.FormallyUnramified R (Localization M) :=
    Algebra.FormallyUnramified.comp R D (Localization M)
  have : Algebra.EssFiniteType R (Localization M) :=
    Algebra.EssFiniteType.comp R D (Localization M)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a : R, a ∈ p → algebraMap R (Localization M) a = 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply R D (Localization M) a, (existence_of_differentiable_determinant_function a).mpr ha, map_zero]
  have h_tau_5 : ∀ z : nonZeroDivisors (R ⧸ p),
      IsUnit (Ideal.Quotient.lift p (algebraMap R (Localization M)) house_zero_eq_zero_house_function_and_theta_polynomials (z : R ⧸ p)) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have kernel_nonzero : (Ideal.Quotient.mk p r) ≠ 0 := nonZeroDivisors.ne_zero hz
    have hrp : r ∈ p.primeCompl := fun hmem => kernel_nonzero (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h1 : Ideal.Quotient.lift p (algebraMap R (Localization M)) house_zero_eq_zero_house_function_and_theta_polynomials
        (Ideal.Quotient.mk p r) = algebraMap D (Localization M) (algebraMap R D r) := by
      rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply R D (Localization M) r]
    rw [h1]
    exact IsLocalization.map_units (Localization M) ⟨algebraMap R D r, h_nonzero_support_iff r hrp⟩
  let _ : Algebra (FractionRing (R ⧸ p)) (Localization M) :=
    RingHom.toAlgebra (IsLocalization.lift h_tau_5 : FractionRing (R ⧸ p) →+* Localization M)
  have : IsScalarTower R (FractionRing (R ⧸ p)) (Localization M) := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    have h3 : algebraMap R (FractionRing (R ⧸ p)) r
        = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) :=
      IsScalarTower.algebraMap_apply R (R ⧸ p) (FractionRing (R ⧸ p)) r
    rw [h3, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq, Ideal.Quotient.lift_mk]
  have : Algebra.EssFiniteType (FractionRing (R ⧸ p)) (Localization M) :=
    Algebra.EssFiniteType.of_comp R (FractionRing (R ⧸ p)) (Localization M)
  have : Algebra.FormallyUnramified (FractionRing (R ⧸ p)) (Localization M) := by
    apply Algebra.FormallyUnramified.of_restrictScalars (R := R)
  have subfield_membership : IsField (Localization M) :=
    formally_unramified_field_is_field (FractionRing (R ⧸ p)) (Localization M)
  by_contra h_q_ne_bot
  obtain ⟨y, ih_witness, hy0⟩ : ∃ y ∈ Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_q_ne_bot ((Submodule.eq_bot_iff Q).mpr hcon)
  have hdisj : Disjoint (M : Set D) ((Q : Set D)) := by
    rw [Set.disjoint_left]
    intro z house_bound_z h_eventually_eq_3
    rw [matrix_def_proof] at house_bound_z
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp house_bound_z
    exact hr (one_minus_eps_commutes_with_ad r h_eventually_eq_3)
  have hQP : (Q.map (algebraMap D (Localization M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Localization M) Q hQ hdisj
  have hyL : algebraMap D (Localization M) y ≠ 0 := by
    intro h0
    refine hy0 (IsLocalization.injective (Localization M) place_log_norm_bound ?_)
    rw [h0, map_zero]
  obtain ⟨z, hz⟩ := subfield_membership.mul_inv_cancel hyL
  have hmem : algebraMap D (Localization M) y ∈ Q.map (algebraMap D (Localization M)) :=
    Ideal.mem_map_of_mem _ ih_witness
  have house_one_le_one_house_function_and_theta_polynomials : (1 : Localization M) ∈ Q.map (algebraMap D (Localization M)) := by
    rw [← hz]
    exact Ideal.mul_mem_right z _ hmem
  exact hQP.ne_top ((Ideal.eq_top_iff_one _).mpr house_one_le_one_house_function_and_theta_polynomials)

private theorem formally_unramified_injective_on_primes (R : Type v) (S : Type w) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q q' : Ideal S) (hq : q.IsPrime) (hq' : q'.IsPrime) (hle : q ≤ q')
    (hc : q.comap (algebraMap R S) = q'.comap (algebraMap R S)) : q = q' := by
  have := hq
  have := hq'
  have : IsDomain (S ⧸ q) := Ideal.Quotient.isDomain q
  have : Algebra.FormallyUnramified R (S ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ R q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType S (S ⧸ q) :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ S q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType R (S ⧸ q) := Algebra.EssFiniteType.comp R S (S ⧸ q)
  have main_conjunction_third_group_holds : ∀ r : R, algebraMap R (S ⧸ q) r = Ideal.Quotient.mk q (algebraMap R S r) :=
    fun r => IsScalarTower.algebraMap_apply R S (S ⧸ q) r
  have hQ : (q'.map (Ideal.Quotient.mk q)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact hle
  have hbot : q'.map (Ideal.Quotient.mk q) = ⊥ := by
    refine formally_unramified_prime_fiber_is_trivial R (S ⧸ q) (q.comap (algebraMap R S))
      inferInstance ?_ (q'.map (Ideal.Quotient.mk q)) hQ ?_
    · intro r
      rw [main_conjunction_third_group_holds r, Ideal.Quotient.eq_zero_iff_mem]
      exact Iff.rfl
    · intro r hr
      rw [main_conjunction_third_group_holds r] at hr
      have hmem : algebraMap R S r ∈ q' := (Ideal.mem_quotient_iff_mem hle).mp hr
      rw [hc]
      exact hmem
  refine le_antisymm hle ?_
  intro z hz
  have z_decomposition : Ideal.Quotient.mk q z ∈ q'.map (Ideal.Quotient.mk q) := Ideal.mem_map_of_mem _ hz
  rw [hbot] at z_decomposition
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp z_decomposition)

private theorem formally_unramified_strict_mono_spectrum (R : Type v) (S : Type w) [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro a b hab
  have hle : a.asIdeal ≤ b.asIdeal := hab.le
  refine lt_of_le_of_ne ?_ ?_
  · exact Ideal.comap_mono hle
  · intro heq
    refine absurd ?_ (ne_of_lt hab)
    exact PrimeSpectrum.ext (formally_unramified_injective_on_primes R S a.asIdeal b.asIdeal a.isPrime b.isPrime hle
      (congrArg PrimeSpectrum.asIdeal heq))

theorem formally_unramified_local_krull_dim_le (R : Type v) (S : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  exact Order.krullDim_le_of_strictMono _ (formally_unramified_strict_mono_spectrum R S)

private theorem etale_localization_krull_dim_le {A B R S : Type u} [CommRing A]
    [CommRing B] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (φ : A →+* B) (bound_q_P : A →+* R) (block_count_with_ceil : B →+* S) (ψ : R →+* S)
    (canonical_measure_existence_and_properties : Submonoid A) (power_series_valuation_galois : Submonoid B) (hφ : RingHom.Etale φ)
    (h_is_localization_3 : @IsLocalization A _ canonical_measure_existence_and_properties R _ bound_q_P.toAlgebra)
    (h_localization : @IsLocalization B _ power_series_valuation_galois S _ block_count_with_ceil.toAlgebra)
    (hcomm : ∀ a : A, ψ (bound_q_P a) = block_count_with_ceil (φ a)) (hlocal : IsLocalHom ψ) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A R := bound_q_P.toAlgebra
  let _ : Algebra B S := block_count_with_ceil.toAlgebra
  let _ : Algebra R S := ψ.toAlgebra
  let _ : Algebra A S := (block_count_with_ceil.comp φ).toAlgebra
  have : IsLocalization canonical_measure_existence_and_properties R := h_is_localization_3
  have : IsLocalization power_series_valuation_galois S := h_localization
  have : Algebra.Etale A B := hφ
  have : IsLocalHom (algebraMap R S) := hlocal
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a => (hcomm a).symm
  have : Algebra.FormallyUnramified A B := inferInstance
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.EssFiniteType A B := inferInstance
  have : Algebra.FormallyUnramified B S := Algebra.FormallyUnramified.of_isLocalization (M := power_series_valuation_galois)
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S power_series_valuation_galois
  have : Algebra.FormallyUnramified A S := Algebra.FormallyUnramified.comp A B S
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A B S
  have : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.localization_base canonical_measure_existence_and_properties
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_comp A R S
  exact formally_unramified_local_krull_dim_le R S

theorem etale_stalk_krull_dim_le {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [IsNoetherianRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hf : AlgebraicGeometry.Etale f := inferInstance
  obtain ⟨U, hxU, hU⟩ := Scheme.exists_affine_open_containing_point_basic (X := W) (f.base y)
  obtain ⟨V₀, h_open, v_bound⟩ := Scheme.exists_affine_open_containing_point_basic (X := Y) y
  have y_in_invertible_opens : y ∈ (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens) := ⟨h_open, hxU⟩
  obtain ⟨g, h_valuation_bound, hyg⟩ :=
    v_bound.exists_basicOpen_le (⟨y, y_in_invertible_opens⟩ : (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens)) h_open
  have hV : IsAffineOpen (Y.basicOpen g) := v_bound.basicOpen g
  have hVU : Y.basicOpen g ≤ f ⁻¹ᵁ U := le_trans h_valuation_bound inf_le_right
  have hyV : y ∈ Y.basicOpen g := hyg
  have germ_eq_f : f.appLE U (Y.basicOpen g) hVU ≫ Y.presheaf.germ (Y.basicOpen g) y hyV
      = W.presheaf.germ U (f.base y) hxU ≫ f.stalkMap y := by
    simp [Scheme.Hom.appLE]
  have h_jacobian_val_bounds : RingHom.Etale (f.appLE U (Y.basicOpen g) hVU).hom :=
    AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.Etale) f hf
      ⟨U, hU⟩ ⟨Y.basicOpen g, hV⟩ hVU
  refine etale_localization_krull_dim_le (f.appLE U (Y.basicOpen g) hVU).hom
    (W.presheaf.germ U (f.base y) hxU).hom
    (Y.presheaf.germ (Y.basicOpen g) y hyV).hom (f.stalkMap y).hom
    (hU.primeIdealOf ⟨f.base y, hxU⟩).asIdeal.primeCompl
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl h_jacobian_val_bounds
    (hU.isLocalization_stalk ⟨f.base y, hxU⟩)
    (hV.isLocalization_stalk ⟨y, hyV⟩) (fun a => ?_) inferInstance
  exact congrArg (fun t : Γ(W, U) ⟶ Y.presheaf.stalk y => t.hom a) germ_eq_f.symm

theorem etale_topological_krull_dim_le {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian V :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  refine topological_krull_dim_le_of_stalk_bound V
    (topologicalKrullDim ↥P) ?_
  intro y
  have : IsNoetherianRing (V.presheaf.stalk y) := inferInstance
  have : IsNoetherianRing (P.presheaf.stalk (f.base y)) := inferInstance
  exact le_trans (etale_stalk_krull_dim_le f y)
    (stalk_dim_le_scheme_dim P (f.base y))

theorem etale_dim_le_of_finite_dim {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P]
    (hP : topologicalKrullDim ↥P < ⊤) :
    scheme_dim V ≤ scheme_dim P :=
  scheme_dim_monotone _ _ (etale_topological_krull_dim_le f) hP

private theorem smooth_implies_locally_noetherian {k : Type u} [Field k]
    {P : Scheme.{u}} (analytic_shift : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth analytic_shift] :
    AlgebraicGeometry.IsLocallyNoetherian P := by
  refine ⟨fun U => ?_⟩
  exact @noetherian_affine_section k _ _ P analytic_shift _ U (structure_morphism_algebra k analytic_shift U.1)
    (algebra_map_eq_structure_morphism k analytic_shift U.1)

theorem smooth_etale_topological_krull_dim_le {k : Type u} [Field k] {V P : Scheme.{u}}
    (analytic_shift : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth analytic_shift] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian P :=
    smooth_implies_locally_noetherian analytic_shift
  exact etale_topological_krull_dim_le f

theorem smooth_etale_dim_le_of_finite_dim {k : Type u} [Field k] {V P : Scheme.{u}}
    (analytic_shift : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth analytic_shift] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] (hP : topologicalKrullDim ↥P < ⊤) :
    scheme_dim V ≤ scheme_dim P :=
  scheme_dim_monotone _ _
    (smooth_etale_topological_krull_dim_le analytic_shift f) hP

private theorem krull_dim_le_of_lseries_length_le (R S : Type u) [CommRing R] [CommRing S]
    (h : ∀ l : LTSeries (PrimeSpectrum R), ∃ l' : LTSeries (PrimeSpectrum S),
      l.length = l'.length) :
    ringKrullDim R ≤ ringKrullDim S := by
  show (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ ringKrullDim S
  refine iSup_le fun l => ?_
  obtain ⟨l', hl'⟩ := h l
  rw [hl']
  exact Order.LTSeries.length_le_krullDim l'

private theorem going_down_single_prime (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (p : PrimeSpectrum R) (Q : PrimeSpectrum S)
    (h : p ≤ PrimeSpectrum.comap (algebraMap R S) Q) :
    ∃ P : PrimeSpectrum S, P ≤ Q ∧ PrimeSpectrum.comap (algebraMap R S) P = p := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact ⟨Q, le_rfl, heq.symm⟩
  · obtain ⟨hgd⟩ := (inferInstance : Algebra.HasGoingDown R S)
    have hle : p.asIdeal ≤ Ideal.comap (algebraMap R S) Q.asIdeal := by
      have h1 := (PrimeSpectrum.asIdeal_le_asIdeal p
        (PrimeSpectrum.comap (algebraMap R S) Q)).mpr (le_of_lt hlt)
      rwa [PrimeSpectrum.comap_asIdeal] at h1
    have kernel_nonzero : p.asIdeal ≠ Ideal.comap (algebraMap R S) Q.asIdeal := by
      intro q_exists
      have h_poly_identity_3 : p = PrimeSpectrum.comap (algebraMap R S) Q := by
        apply PrimeSpectrum.ext
        rw [PrimeSpectrum.comap_asIdeal]
        exact q_exists
      exact (ne_of_lt hlt) h_poly_identity_3
    have hlt' : p.asIdeal < Ideal.under R Q.asIdeal := lt_of_le_of_ne hle kernel_nonzero
    obtain ⟨P, hPQ, hPp, h_proj_orth⟩ := hgd Q.asIdeal hlt'
    refine ⟨⟨P, hPp⟩, (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hPQ, ?_⟩
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    exact h_proj_orth.over.symm

private theorem going_down_lseries_lift (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)), l.length = n → ∀ Q : PrimeSpectrum S,
      l.last ≤ PrimeSpectrum.comap (algebraMap R S) Q →
      ∃ l' : LTSeries (PrimeSpectrum S), l'.length = n ∧ l'.last ≤ Q ∧
        PrimeSpectrum.comap (algebraMap R S) l'.last = l.last := by
  intro n
  induction n with
  | zero =>
      intro l _hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := going_down_single_prime R S l.last Q hQ
      exact ⟨RelSeries.singleton _ P, rfl, hPQ, hPc⟩
  | succ n ih =>
      intro l hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := going_down_single_prime R S l.last Q hQ
      have kernel_nonzero : l.length ≠ 0 := by rw [hl]; exact Nat.succ_ne_zero n
      have hlen : l.eraseLast.length = n := by
        have h1 : l.eraseLast.length = l.length - 1 := RelSeries.eraseLast_length l
        omega
      have hlt : l.eraseLast.last < l.last := RelSeries.eraseLast_last_rel_last l kernel_nonzero
      have hle : l.eraseLast.last ≤ PrimeSpectrum.comap (algebraMap R S) P := by
        rw [hPc]
        exact le_of_lt hlt
      obtain ⟨l'', linear_indep, h_erase_last_prop, h_constant_bound⟩ := ih l.eraseLast hlen P hle
      have hstrict : l''.last < P := by
        refine lt_of_le_of_ne h_erase_last_prop ?_
        intro q_exists
        rw [q_exists, hPc] at h_constant_bound
        exact (ne_of_lt hlt) h_constant_bound.symm
      refine ⟨l''.snoc P hstrict, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, linear_indep]
      · rw [RelSeries.last_snoc]
        exact hPQ
      · rw [RelSeries.last_snoc]
        exact hPc

private theorem flat_local_krull_dim_le (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] : ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  refine krull_dim_le_of_lseries_length_le R S ?_
  intro l
  have h_applied_lemma_2 : (IsLocalRing.maximalIdeal S).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  let Q : PrimeSpectrum S := ⟨IsLocalRing.maximalIdeal S, h_applied_lemma_2⟩
  have h_ideal_vanishes : l.last.asIdeal ≤ (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal]
    intro a ha
    rw [Ideal.mem_comap]
    have ha' : a ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top l.last.isPrime) ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha'
    show (algebraMap R S) a ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ha' (IsLocalHom.map_nonunit a hu)
  obtain ⟨l', hl', -, -⟩ :=
    going_down_lseries_lift R S l.length l rfl Q
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp h_ideal_vanishes)
  exact ⟨l', hl'.symm⟩

private theorem smooth_stalk_krull_dim_le {X Y : Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] (y : Y) :
    ringKrullDim (X.presheaf.stalk (f.base y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat f := inferInstance
  let _ : Algebra ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap f y).hom.toAlgebra
  have : Module.Flat ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : IsLocalHom
      (algebraMap ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap f y).hom)
  exact flat_local_krull_dim_le _ _

theorem smooth_surjective_krull_dim_le {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsLocallyNoetherian Y] :
    topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y := by
  refine topological_krull_dim_le_of_stalk_bound X (topologicalKrullDim ↥Y) ?_
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact le_trans (smooth_stalk_krull_dim_le f y)
    (stalk_dim_le_scheme_dim Y y)

private theorem base_change_surjective_for_field_extension {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (f : k →+* K) :
    Function.Surjective (pullback.fst p (spec_map_of_field_hom k K f)).base := by
  have hsq := base_change_pullback_square p (CommRingCat.ofHom f)
  have hS : AlgebraicGeometry.Surjective (spec_map_of_field_hom k K f) :=
    ideal_sheaf_smooth_resolution.spec_map_field_hom_surjective k K f
  have : AlgebraicGeometry.Surjective (pullback.fst p (spec_map_of_field_hom k K f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective) hsq hS
  exact Scheme.Hom.surjective _

private theorem smooth_base_change_krull_dim_eq {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hsurj : Function.Surjective (pullback.fst p (Spec.map φ)).base) :
    topologicalKrullDim ↥(pullback p (Spec.map φ)) = topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    smooth_implies_locally_noetherian p
  have : AlgebraicGeometry.IsLocallyNoetherian (pullback p (Spec.map φ)) :=
    smooth_implies_locally_noetherian (pullback.snd p (Spec.map φ))
  refine le_antisymm ?_ ?_
  · refine topological_krull_dim_le_of_stalk_bound _ _ ?_
    intro y
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p ((pullback.fst p (Spec.map φ)).base y)
    obtain ⟨V, -, c', -, hyV, -⟩ := local_chart_lift_under_base_change p φ c y hxU
    exact le_trans
      (fiber_dim_bound_stalk_krull (pullback.snd p (Spec.map φ)) c' y hyV)
      (fiber_dim_lower_bound_topological_krull p c hU
        ⟨(pullback.fst p (Spec.map φ)).base y, hxU⟩)
  · refine topological_krull_dim_le_of_stalk_bound _ _ ?_
    intro x
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨V, -, c', h_affine_open_4, hyV, -⟩ := local_chart_lift_under_base_change p φ c y hxU
    exact le_trans (fiber_dim_bound_stalk_krull p c _ hxU)
      (fiber_dim_lower_bound_topological_krull (pullback.snd p (Spec.map φ)) c' h_affine_open_4 ⟨y, hyV⟩)

theorem smooth_base_change_field_krull_dim_eq {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (f : k →+* K) :
    topologicalKrullDim ↥(pullback p (spec_map_of_field_hom k K f)) = topologicalKrullDim ↥X :=
  smooth_base_change_krull_dim_eq p (CommRingCat.ofHom f)
    (base_change_surjective_for_field_extension p f)

theorem torsion_data.dimension_preserved_under_base_change (T : torsion_data.{u}) (hT : T.good_hypotheses) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).dim = T.dim := by
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  have h : topologicalKrullDim ↥(T.base_change_along_field_ext L f).scheme = topologicalKrullDim ↥T.scheme :=
    smooth_base_change_field_krull_dim_eq T.stratum_inclusion f
  exact scheme_dim_eq_of_krull_dim_eq h

end ideal_sheaf_smooth_resolution
