import Mathlib
import Background.ideal_order_maximal_power
import Background.affine_open_neighborhoods

namespace ideal_sheaf_smooth_resolution

open AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}}

noncomputable def stalk_ideal (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)

private theorem stalk_ideal_well_defined_eq {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

open CategoryTheory in
private theorem stalk_ideal_basic_open_compat {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have germ_eq_f : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, germ_eq_f]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem stalk_ideal_independent_of_affine_open {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [stalk_ideal_basic_open_compat I x V f hxV hxf,
    stalk_ideal_basic_open_compat I x U g hxU hxg]
  exact stalk_ideal_well_defined_eq I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem stalk_ideal_eq_germ_image (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) :
    stalk_ideal I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have h : stalk_ideal I x = ⨆ V : {V : X.affineOpens // x ∈ V.1.1},
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1) := rfl
  rw [h]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨V, hxV⟩
    exact le_of_eq (stalk_ideal_independent_of_affine_open I x V U hxV hx)
  · exact le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩

theorem germ_of_section_in_stalk_ideal (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    {s : Γ(X, U.1)} (hs : s ∈ I.ideal U) :
    (X.presheaf.germ U.1 x hx).hom s ∈ stalk_ideal I x := by
  have h : Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) ≤ stalk_ideal I x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩
  exact SetLike.le_def.mp h (Ideal.mem_map_of_mem _ hs)

theorem stalk_ideal_top_is_top (x : X) : stalk_ideal (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_containing_point_v2 x
  have h1 : (1 : Γ(X, U.1)) ∈ (⊤ : X.IdealSheafData).ideal U := by simp
  have h3 : Ideal.map (X.presheaf.germ U.1 x hxU).hom ((⊤ : X.IdealSheafData).ideal U) ≤
      stalk_ideal (⊤ : X.IdealSheafData) x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom ((⊤ : X.IdealSheafData).ideal V.1)) ⟨U, hxU⟩
  have h2 := Ideal.mem_map_of_mem (X.presheaf.germ U.1 x hxU).hom h1
  rw [map_one] at h2
  exact (Ideal.eq_top_iff_one _).mpr (SetLike.le_def.mp h3 h2)

theorem ideal_sheaf_bot_stalk (x : X) : stalk_ideal (⊥ : X.IdealSheafData) x = ⊥ := by
  have h : ∀ U : X.affineOpens, (⊥ : X.IdealSheafData).ideal U = ⊥ := fun U => by simp
  simp only [stalk_ideal, h, Ideal.map_bot, iSup_bot]

theorem stalk_ideal_monotone {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    stalk_ideal I x ≤ stalk_ideal J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)) ≤
      ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1)
  exact iSup_mono fun U => Ideal.map_mono (h U.1)

private theorem germ_image_le_stalk_ideal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : {U : X.affineOpens // x ∈ U.1.1}) :
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1) ≤ stalk_ideal I x :=
  le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
    Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) U

private theorem stalk_ideal_sup_le_sup {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    stalk_ideal (I ⊔ J) x ≤ stalk_ideal I x ⊔ stalk_ideal J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
      Ideal.map (X.presheaf.germ U.1.1 x U.2).hom ((I ⊔ J).ideal U.1)) ≤
      stalk_ideal I x ⊔ stalk_ideal J x
  refine iSup_le fun U => ?_
  have h1 : (I ⊔ J).ideal U.1 = I.ideal U.1 ⊔ J.ideal U.1 := rfl
  rw [h1, Ideal.map_sup]
  exact sup_le (le_sup_of_le_left (germ_image_le_stalk_ideal I x U))
    (le_sup_of_le_right (germ_image_le_stalk_ideal J x U))

theorem stalk_map_sup (I J : X.IdealSheafData) (x : X) :
    stalk_ideal (I ⊔ J) x = stalk_ideal I x ⊔ stalk_ideal J x :=
  le_antisymm (stalk_ideal_sup_le_sup I J x)
    (sup_le (stalk_ideal_monotone le_sup_left x) (stalk_ideal_monotone le_sup_right x))

theorem stalk_map_mul (I J : X.IdealSheafData) (x : X) :
    stalk_ideal (I * J) x = stalk_ideal I x * stalk_ideal J x := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_containing_point_v2 x
  have hmul : (I * J).ideal U = I.ideal U * J.ideal U :=
    congrFun (Scheme.IdealSheafData.ideal_mul ..) U
  rw [stalk_ideal_eq_germ_image (I * J) x U hxU, stalk_ideal_eq_germ_image I x U hxU,
    stalk_ideal_eq_germ_image J x U hxU, hmul, Ideal.map_mul]

private theorem one_ideal_sheaf_eq_top {X : Scheme.{u}} :
    (1 : X.IdealSheafData) = ⊤ := rfl

theorem stalk_map_pow (I : X.IdealSheafData) (n : ℕ) (x : X) :
    stalk_ideal (I ^ n) x = stalk_ideal I x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_ideal_sheaf_eq_top, stalk_ideal_top_is_top, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pow_succ, stalk_map_mul, ih]

private theorem germ_in_maximal_ideal_iff_prime_ideal {X : Scheme.{u}} (x : X) (U : X.Opens) (hxU : x ∈ U)
    (f : Γ(X, U)) :
    (X.presheaf.germ U x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      x ∉ X.basicOpen f := by
  have h := AlgebraicGeometry.Scheme.mem_basicOpen X f x hxU
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hn hx
    exact hn (h.mp hx)
  · intro hn hu
    exact hn (h.mpr hu)

private theorem mem_support_iff_germ_in_maximal_ideal {X : Scheme.{u}}
    (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hxU : x ∈ U.1) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal U,
      (X.presheaf.germ U.1 x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hxU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact (germ_in_maximal_ideal_iff_prime_ideal x U.1 hxU f).mpr (h f hf)
  · intro h f hf
    exact (germ_in_maximal_ideal_iff_prime_ideal x U.1 hxU f).mp (h f hf)

theorem mem_support_iff_stalk_le_maximal_ideal (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ stalk_ideal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, hxu_2⟩ := X.exists_affine_open_containing_point_v2 x
  have hxU : x ∈ U.1 := hxu_2
  rw [stalk_ideal_eq_germ_image I x U hxU, Ideal.map_le_iff_le_comap,
    mem_support_iff_germ_in_maximal_ideal I x U hxU]
  constructor
  · intro h f hf
    exact h f hf
  · intro h f hf
    exact h hf

theorem mem_support_iff_stalk_ne_top (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ stalk_ideal I x ≠ ⊤ := by
  rw [mem_support_iff_stalk_le_maximal_ideal]
  refine ⟨fun h htop => ?_, fun h => IsLocalRing.le_maximalIdeal h⟩
  rw [htop, top_le_iff] at h
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h

noncomputable def ideal_sheaf_order (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  ideal_order (stalk_ideal I x)

theorem ideal_sheaf_order_def (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_order I x = ideal_order (stalk_ideal I x) := rfl

theorem le_ideal_sheaf_order_iff_pow_le_stalk (I : X.IdealSheafData) (x : X) (n : ℕ) :
    (n : ℕ∞) ≤ ideal_sheaf_order I x ↔
      stalk_ideal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n :=
  ideal_order_le_iff_contained (stalk_ideal I x) n

theorem ideal_sheaf_order_top_zero (x : X) : ideal_sheaf_order (⊤ : X.IdealSheafData) x = 0 := by
  rw [ideal_sheaf_order_def, stalk_ideal_top_is_top, ideal_order_top_is_zero]

theorem ideal_sheaf_order_bot_top (x : X) : ideal_sheaf_order (⊥ : X.IdealSheafData) x = ⊤ := by
  rw [ideal_sheaf_order_def, ideal_sheaf_bot_stalk, ideal_order_bot_is_top]

theorem ideal_sheaf_order_antitone {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    ideal_sheaf_order J x ≤ ideal_sheaf_order I x :=
  ideal_order_antitone_ideal_sheaf_smooth_resolution_2 (stalk_ideal_monotone h x)

theorem ideal_sheaf_order_sup (I J : X.IdealSheafData) (x : X) :
    ideal_sheaf_order (I ⊔ J) x = min (ideal_sheaf_order I x) (ideal_sheaf_order J x) := by
  rw [ideal_sheaf_order_def, stalk_map_sup, ideal_order_sup_min]
  rfl

theorem ideal_sheaf_order_mul_le_add (I J : X.IdealSheafData) (x : X) :
    ideal_sheaf_order I x + ideal_sheaf_order J x ≤ ideal_sheaf_order (I * J) x := by
  rw [ideal_sheaf_order_def (I * J), stalk_map_mul]
  exact ideal_order_mul_subadditive (stalk_ideal I x) (stalk_ideal J x)

theorem multiplicity_power_ideal_le_c_mul (I : X.IdealSheafData) (c : ℕ) (x : X) :
    (c : ℕ∞) * ideal_sheaf_order I x ≤ ideal_sheaf_order (I ^ c) x := by
  rw [ideal_sheaf_order_def (I ^ c), stalk_map_pow]
  exact ideal_order_pow_bound (stalk_ideal I x) c

theorem multiplicity_pos_iff_support (I : X.IdealSheafData) (x : X) :
    1 ≤ ideal_sheaf_order I x ↔ x ∈ I.support := by
  rw [ideal_sheaf_order_def, ideal_order_ge_one_iff, mem_support_iff_stalk_le_maximal_ideal]

theorem multiplicity_zero_iff_not_support (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_order I x = 0 ↔ x ∉ I.support := by
  rw [ideal_sheaf_order_def, ideal_order_eq_zero_iff,
    mem_support_iff_stalk_le_maximal_ideal]

theorem multiplicity_ne_top_of_stalk_ne_bot [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (x : X) (h : stalk_ideal I x ≠ ⊥) : ideal_sheaf_order I x ≠ ⊤ := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_containing_point_v2 x
  have h_x_in_u : x ∈ U.1 := hxU
  have infimum_bound : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let ultrafilter_germ_algebra_instance : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_x_in_u).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_x_in_u⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal.primeCompl _ infimum_bound
  rw [ideal_sheaf_order_def]
  exact ideal_order_ne_top_noetherian h

theorem multiplicity_eq_top_iff_stalk_eq_bot [IsLocallyNoetherian X] (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_order I x = ⊤ ↔ stalk_ideal I x = ⊥ := by
  constructor
  · intro h
    by_contra kernel_nonzero
    exact multiplicity_ne_top_of_stalk_ne_bot I x kernel_nonzero h
  · intro h
    rw [ideal_sheaf_order_def, h, ideal_order_bot_is_top]

theorem multiplicity_depends_on_stalk_ideal {I J : X.IdealSheafData} {x : X}
    (h : stalk_ideal I x = stalk_ideal J x) : ideal_sheaf_order I x = ideal_sheaf_order J x := by
  rw [ideal_sheaf_order_def, ideal_sheaf_order_def, h]

theorem multiplicity_eq_one_iff_maximal_not_in_square (I : X.IdealSheafData) (x : X) :
    ideal_sheaf_order I x = 1 ↔
      stalk_ideal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        ¬ stalk_ideal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  constructor
  · intro h
    constructor
    · have ha : ((1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order I x := by rw [h]; simp
      simpa using (le_ideal_sheaf_order_iff_pow_le_stalk I x 1).mp ha
    · intro hle
      have h2 := (le_ideal_sheaf_order_iff_pow_le_stalk I x 2).mpr hle
      rw [h] at h2
      have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
      omega
  · rintro ⟨ha, hb⟩
    have ha' : ((1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order I x := (le_ideal_sheaf_order_iff_pow_le_stalk I x 1).mpr (by simpa using ha)
    have hb' : ¬ ((2 : ℕ) : ℕ∞) ≤ ideal_sheaf_order I x := fun hc => hb ((le_ideal_sheaf_order_iff_pow_le_stalk I x 2).mp hc)
    rcases eq_or_ne (ideal_sheaf_order I x) ⊤ with htop | hfin
    · exact absurd (htop ▸ le_top) hb'
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hn] at ha' hb' ⊢
      have hn1 : 1 ≤ n := by exact_mod_cast ha'
      have hn2 : ¬ (2 ≤ n) := fun hc => hb' (by exact_mod_cast hc)
      have hn3 : n = 1 := by omega
      rw [hn3, Nat.cast_one]

private theorem maximal_ideal_not_in_square_of_nonzero {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ¬ IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  intro hle
  refine h (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _) ?_ ?_)
  · rw [Ideal.smul_eq_mul, ← pow_two]
    exact hle
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem multiplicity_one_of_stalk_eq_maximal [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (x : X)
    (h : stalk_ideal I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (kernel_nonzero : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥) :
    ideal_sheaf_order I x = 1 := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_containing_point_v2 x
  have h_x_in_u : x ∈ U.1 := hxU
  have infimum_bound : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let ultrafilter_germ_algebra_instance : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_x_in_u).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_x_in_u⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_x_in_u⟩).asIdeal.primeCompl _ infimum_bound
  rw [multiplicity_eq_one_iff_maximal_not_in_square]
  refine ⟨h.le, ?_⟩
  rw [h]
  exact maximal_ideal_not_in_square_of_nonzero kernel_nonzero

private theorem prime_in_closed_set_of_vanishing_ideal {R : Type*} [CommRing R]
    (W : Set (PrimeSpectrum R)) (hW : IsClosed W) (q : PrimeSpectrum R)
    (h : PrimeSpectrum.vanishingIdeal W ≤ q.asIdeal) : q ∈ W := by
  have h0 : q ∈ PrimeSpectrum.zeroLocus
      ((PrimeSpectrum.vanishingIdeal W : Ideal R) : Set R) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun y hy => h hy)
  rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.closure_eq] at h0

private theorem localization_radical_ideal_is_maximal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] (p : Ideal R) [p.IsPrime] [IsLocalization p.primeCompl S]
    (J : Ideal R) (left_kernel_of_one_minus_eps : J.IsRadical) (h_not_le_2 : J ≤ p)
    (exists_orthogonal_nilpotent_element : ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p) :
    Ideal.map (algebraMap R S) J = IsLocalRing.maximalIdeal S := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Ideal.map (algebraMap R S) p = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have comap_maximal_ideal_le : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≤ p := by
    intro r hr
    by_contra hrp
    rw [Ideal.mem_comap] at hr
    have h_lie_algebra_data : r ∈ p.primeCompl := hrp
    have hunit : IsUnit (algebraMap R S r) := IsLocalization.map_units S ⟨r, h_lie_algebra_data⟩
    have norm_sq_eq_4 := (IsLocalRing.mem_maximalIdeal _).mp hr
    rw [mem_nonunits_iff] at norm_sq_eq_4
    exact norm_sq_eq_4 hunit
  refine le_antisymm (le_trans (Ideal.map_mono h_not_le_2) (le_of_eq map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) ?_
  have hle : IsLocalRing.maximalIdeal S ≤ (Ideal.map (algebraMap R S) J).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨h_subset_span, hPprime⟩
    have : P.IsPrime := hPprime
    have prime_annihilator_max : P ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hPprime.ne_top
    have h1 : Ideal.comap (algebraMap R S) P = p := by
      refine exists_orthogonal_nilpotent_element _ (Ideal.comap_isPrime (algebraMap R S) P) ?_ ?_
      · rw [← Ideal.map_le_iff_le_comap]
        exact h_subset_span
      · exact le_trans (Ideal.comap_mono prime_annihilator_max) comap_maximal_ideal_le
    have heq : IsLocalRing.maximalIdeal S = P := by
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← h1]
      exact IsLocalization.map_under p.primeCompl S P
    exact heq.le
  refine hle.trans ?_
  rw [← IsLocalization.map_radical p.primeCompl S J]
  exact Ideal.map_mono left_kernel_of_one_minus_eps

theorem vanishing_ideal_stalk_at_generic_point (Z : TopologicalSpace.Closeds X) (ξ : X)
    (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T) :
    stalk_ideal (Scheme.IdealSheafData.vanishingIdeal Z) ξ
      = IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) := by
  obtain ⟨U, hxu_2⟩ := X.exists_affine_open_containing_point_v2 ξ
  have hxU : ξ ∈ U.1 := hxu_2
  have hU : IsAffineOpen U.1 := U.2
  have h_in_closure_2 : IsClosed (Z : Set X) := Z.2
  have hcont : Continuous (⇑(hU.fromSpec)) := (hU.fromSpec).continuous
  have h_mem_t : ξ ∈ T := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have xi_not_in_support : ξ ∈ (Z : Set X) := hT.1.2 h_mem_t
  have h_is_closed_6 : IsClosed ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
    h_in_closure_2.preimage hcont
  have def_j_eq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
      = PrimeSpectrum.vanishingIdeal (⇑hU.fromSpec ⁻¹' (Z : Set X)) := rfl
  have hfp : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) = ξ :=
    hU.fromSpec_primeIdealOf ⟨ξ, hxU⟩
  have h_mem_iff_3 : hU.primeIdealOf ⟨ξ, hxU⟩ ∈ (⇑(hU.fromSpec) ⁻¹' (Z : Set X)) := by
    show (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ∈ (Z : Set X)
    rw [hfp]
    exact xi_not_in_support
  rw [stalk_ideal_eq_germ_image _ ξ U hxU, def_j_eq]
  let ultrafilter_germ_algebra_instance : Algebra Γ(X, U.1) (X.presheaf.stalk ξ) :=
    (X.presheaf.germ U.1 ξ hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk ξ) := hU.isLocalization_stalk ⟨ξ, hxU⟩
  have halg : (X.presheaf.germ U.1 ξ hxU).hom
      = algebraMap Γ(X, U.1) (X.presheaf.stalk ξ) := rfl
  rw [halg]
  refine localization_radical_ideal_is_maximal (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal _
    (PrimeSpectrum.isRadical_vanishingIdeal _) ?_ ?_
  · intro f hf
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ h_mem_iff_3
  · intro q hq h_mem_26 hqp
    have hQW : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈
        ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
      prime_in_closed_set_of_vanishing_ideal _ h_is_closed_6 ⟨q, hq⟩ h_mem_26
    have hQP : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ hU.primeIdealOf ⟨ξ, hxU⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact fun y hy => hqp hy
    have h_maps_to_xi : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ ξ := by
      have h_submodule_map := hQP.map hcont
      rwa [hfp] at h_submodule_map
    have h_z_eq : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ (Z : Set X) := hQW
    have hirr : IsIrreducible
        (closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}) :=
      isIrreducible_singleton.closure
    have h_third_component_13 : closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} ⊆ (Z : Set X) :=
      h_in_closure_2.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_z_eq)
    have sub_mem_span : T ⊆ closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} := by
      rw [← hξ]
      exact closure_minimal
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_maps_to_xi)) isClosed_closure
    have hmax := hT.2 ⟨hirr, h_third_component_13⟩ sub_mem_span
    have hypothesis_z : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ T :=
      hmax (subset_closure (Set.mem_singleton _))
    have h_specializes : ξ ⤳ (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      specializes_iff_mem_closure.mpr (by rw [hξ]; exact hypothesis_z)
    have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
      (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
    have h3 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ⤳
        (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) := by
      rw [hfp]
      exact h_specializes
    have hPQ : hU.primeIdealOf ⟨ξ, hxU⟩ ⤳ (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      hind.specializes_iff.mp h3
    have hpq : (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal ≤ q := by
      have h2 := specializes_iff_mem_closure.mp hPQ
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
      exact fun y hy => h2 hy
    exact le_antisymm hqp hpq

theorem vanishing_ideal_value_one_on_component [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (ξ : X) (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (kernel_nonzero : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ≠ ⊥) :
    ideal_sheaf_order (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  multiplicity_one_of_stalk_eq_maximal _ ξ
    (vanishing_ideal_stalk_at_generic_point Z ξ T hT hξ) kernel_nonzero

private theorem maximal_ideal_ne_bot_of_not_field {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ¬ IsField R) : IsLocalRing.maximalIdeal R ≠ ⊥ :=
  fun hb => h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)

theorem multiplicity_vanishing_ideal_one_at_generic_point_not_field [IsLocallyNoetherian X]
    (Z : TopologicalSpace.Closeds X) (ξ : X) (T : Set X)
    (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (subfield_membership_2 : ¬ IsField (X.presheaf.stalk ξ)) :
    ideal_sheaf_order (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  vanishing_ideal_value_one_on_component Z ξ T hT hξ (maximal_ideal_ne_bot_of_not_field subfield_membership_2)

private theorem ring_equiv_maps_maximal_ideal {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Ideal.map f (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hx
    have h2 := hu.map g
    rwa [hgf] at h2
  · intro z hz
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    have h_cond : g z ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hz
      have h2 := hu.map f
      rwa [hfg] at h2
    have h3 : f (g z) ∈ Ideal.map f (IsLocalRing.maximalIdeal R) := Ideal.mem_map_of_mem _ h_cond
    rwa [hfg] at h3

private theorem radical_map_iso {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (J : Ideal R) :
    ideal_order (Ideal.map f J) = ideal_order J := by
  have hf := ring_equiv_maps_maximal_ideal f g hgf hfg
  have hg := ring_equiv_maps_maximal_ideal g f hfg hgf
  have h1 : ideal_order J ≤ ideal_order (Ideal.map f J) :=
    ideal_order_map_le f hf.le J
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have h2 : Ideal.map g (Ideal.map f J) = J := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  have h3 : ideal_order (Ideal.map f J) ≤ ideal_order (Ideal.map g (Ideal.map f J)) :=
    ideal_order_map_le g hg.le (Ideal.map f J)
  rw [h2] at h3
  exact le_antisymm h3 h1

open CategoryTheory in
private theorem comp_hom_apply_ideal_sheaf_smooth_resolution {A B C : CommRingCat} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

open CategoryTheory in
theorem ideal_sheaf_comap_open_immersion {Y : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I : X.IdealSheafData) (y : Y) :
    ideal_sheaf_order (I.comap h) y = ideal_sheaf_order I (h.base y) := by
  obtain ⟨U, affine_open⟩ := Y.exists_affine_open_containing_point_v2 y
  have hyU : y ∈ U.1 := affine_open
  have h_affine_open_4 : IsAffineOpen (h ''ᵁ U.1) := U.2.image_of_isOpenImmersion h
  have hxV : h.base y ∈ (h ''ᵁ U.1) := ⟨y, hyU, rfl⟩
  let ring_equiv : Γ(X, h ''ᵁ U.1) ≃+* Γ(Y, U.1) := (h.appIso U.1).commRingCatIsoToRingEquiv
  have fiber_product_construction : (I.comap h).ideal U
      = Ideal.map ((h.appIso U.1).hom).hom (I.ideal ⟨h ''ᵁ U.1, h_affine_open_4⟩) := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I h U]
    exact Ideal.comap_symm ring_equiv ..
  have key : (h.appIso U.1).inv ≫
        (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)
      = Y.presheaf.germ U.1 y hyU := by
    rw [← Category.assoc, Scheme.Hom.appIso_inv_app]
    exact Y.presheaf.germ_res _ y hxV
  have h_approx_10 : (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
      = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y := by
    calc (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
        = (h.appIso U.1).hom ≫ ((h.appIso U.1).inv ≫
            (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)) := by rw [key]
      _ = h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y :=
          (Scheme.Hom.germ_stalkMap h (h ''ᵁ U.1) y hxV).symm
  have hcomp : (Y.presheaf.germ U.1 y hyU).hom.comp ((h.appIso U.1).hom).hom
      = ((h.stalkMap y).hom).comp (X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV).hom := by
    have h4 := congrArg CommRingCat.Hom.hom h_approx_10
    rwa [CommRingCat.hom_comp, CommRingCat.hom_comp] at h4
  have h_inv_left : ∀ x, ((inv (h.stalkMap y)).hom) ((h.stalkMap y).hom x) = x := fun x => by
    rw [comp_hom_apply_ideal_sheaf_smooth_resolution _ _ _ (IsIso.hom_inv_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  have stalk_inv_comp_id : ∀ x, ((h.stalkMap y).hom) ((inv (h.stalkMap y)).hom x) = x := fun x => by
    rw [comp_hom_apply_ideal_sheaf_smooth_resolution _ _ _ (IsIso.inv_hom_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  rw [ideal_sheaf_order_def, ideal_sheaf_order_def,
    stalk_ideal_eq_germ_image (I.comap h) y U hyU,
    stalk_ideal_eq_germ_image I (h.base y) ⟨h ''ᵁ U.1, h_affine_open_4⟩ hxV, fiber_product_construction, Ideal.map_map, hcomp,
    ← Ideal.map_map]
  exact radical_map_iso (h.stalkMap y).hom (inv (h.stalkMap y)).hom h_inv_left stalk_inv_comp_id _

open CategoryTheory in
theorem ideal_sheaf_comap_iso_ideal_sheaf_smooth_resolution {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (J : B.IdealSheafData)
    (x : ↥A) : ideal_sheaf_order (J.comap f) x = ideal_sheaf_order J (f.base x) :=
  ideal_sheaf_comap_open_immersion f J x

noncomputable def ideal_sheaf_vanishing_set (I : X.IdealSheafData) (m : ℕ) : Set X :=
  {x : X | (m : ℕ∞) ≤ ideal_sheaf_order I x}

theorem ideal_sheaf_vanishing_set_mem (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∈ ideal_sheaf_vanishing_set I m ↔ (m : ℕ∞) ≤ ideal_sheaf_order I x := Iff.rfl

theorem ideal_sheaf_vanishing_set_mem_stalk (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    x ∈ ideal_sheaf_vanishing_set I m ↔
      stalk_ideal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m := by
  rw [ideal_sheaf_vanishing_set_mem, le_ideal_sheaf_order_iff_pow_le_stalk]

theorem ideal_sheaf_vanishing_zero (I : X.IdealSheafData) : ideal_sheaf_vanishing_set I 0 = Set.univ := by
  ext x
  simp [ideal_sheaf_vanishing_set_mem]

theorem ideal_sheaf_vanishing_one_iff_support (I : X.IdealSheafData) (x : X) :
    x ∈ ideal_sheaf_vanishing_set I 1 ↔ x ∈ I.support := by
  rw [ideal_sheaf_vanishing_set_mem, Nat.cast_one, multiplicity_pos_iff_support]

theorem ideal_sheaf_vanishing_one_eq_support (I : X.IdealSheafData) : ideal_sheaf_vanishing_set I 1 = {x : X | x ∈ I.support} := by
  ext x
  exact ideal_sheaf_vanishing_one_iff_support I x

theorem ideal_sheaf_vanishing_top_empty (m : ℕ) (hm : 1 ≤ m) :
    ideal_sheaf_vanishing_set (⊤ : X.IdealSheafData) m = ∅ := by
  ext x
  simp only [ideal_sheaf_vanishing_set_mem, Set.mem_empty_iff_false, iff_false, not_le, ideal_sheaf_order_top_zero]
  have h : 0 < m := hm
  exact_mod_cast h

theorem ideal_sheaf_vanishing_antitone (I : X.IdealSheafData) {m m' : ℕ} (h : m ≤ m') :
    ideal_sheaf_vanishing_set I m' ⊆ ideal_sheaf_vanishing_set I m := by
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem] at hx ⊢
  refine le_trans ?_ hx
  exact_mod_cast h

theorem ideal_sheaf_vanishing_antitone_ideal {I J : X.IdealSheafData} (h : I ≤ J) (m : ℕ) :
    ideal_sheaf_vanishing_set J m ⊆ ideal_sheaf_vanishing_set I m := by
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem] at hx ⊢
  exact le_trans hx (ideal_sheaf_order_antitone h x)

theorem ideal_sheaf_vanishing_mul (I J : X.IdealSheafData) (m m' : ℕ) :
    ideal_sheaf_vanishing_set I m ∩ ideal_sheaf_vanishing_set J m' ⊆ ideal_sheaf_vanishing_set (I * J) (m + m') := by
  rintro x ⟨hx, hx'⟩
  rw [ideal_sheaf_vanishing_set_mem] at hx hx' ⊢
  calc ((m + m' : ℕ) : ℕ∞) = (m : ℕ∞) + (m' : ℕ∞) := by push_cast; ring
    _ ≤ ideal_sheaf_order I x + ideal_sheaf_order J x := add_le_add hx hx'
    _ ≤ ideal_sheaf_order (I * J) x := ideal_sheaf_order_mul_le_add I                   J x

theorem ideal_sheaf_vanishing_pow (I : X.IdealSheafData) (c m : ℕ) :
    ideal_sheaf_vanishing_set I m ⊆ ideal_sheaf_vanishing_set (I ^ c) (c * m) := by
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem] at hx ⊢
  calc ((c * m : ℕ) : ℕ∞) = (c : ℕ∞) * (m : ℕ∞) := by push_cast; ring
    _ ≤ (c : ℕ∞) * ideal_sheaf_order I x := by gcongr
    _ ≤ ideal_sheaf_order (I ^ c) x := multiplicity_power_ideal_le_c_mul                   I c x

end ideal_sheaf_smooth_resolution
