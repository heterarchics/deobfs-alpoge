import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {Y : Scheme.{u}}

private theorem idealSheaf_mul_ideal {Y' : Scheme.{u}} (F G : Y'.IdealSheafData)
    (U : Y'.affineOpens) : (F * G).ideal U = F.ideal U * G.ideal U := rfl

private theorem idealSheaf_pow_ideal {Y' : Scheme.{u}} (F : Y'.IdealSheafData) (n : ℕ)
    (U : Y'.affineOpens) : (F ^ n).ideal U = F.ideal U ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, idealSheaf_mul_ideal, ih]

theorem locally_principal_ideal.pow {F : Y.IdealSheafData} (hF : locally_principal_ideal F) (n : ℕ) :
    locally_principal_ideal (F ^ n) := by
  unfold locally_principal_ideal at hF ⊢
  intro x
  obtain ⟨U, f, hxU, hf, h_main_20⟩ := hF x
  refine ⟨U, f ^ n, hxU, pow_mem hf n, ?_⟩
  rw [idealSheaf_pow_ideal, h_main_20, Ideal.span_singleton_pow]

private theorem idealSheaf_le_pointwise {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (H : ∀ U : Y.affineOpens, I.ideal U ≤ J.ideal U) : I ≤ J := H

private theorem idealSheaf_mul_le_pointwise {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) :
    F.ideal W * J.ideal W ≤ F.ideal W * J'.ideal W := h W

private theorem local_principal {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (x : Y) :
    ∃ (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens))), x ∈ (W : Y.Opens) ∧
      t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens)) ∧ F.ideal W = Ideal.span {t} := by
  unfold locally_principal_ideal at hF
  exact hF x

private theorem localization_away_cleared_denominator {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] (I : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) I) : ∃ n : ℕ, r ^ n * x ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers r) (S := S)] at hx
  obtain ⟨w, hy⟩ := hx
  rw [← map_mul] at hy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := Submonoid.powers r) (S := S)).mp hy
  obtain ⟨p, hp⟩ : ∃ p : ℕ, r ^ p = (c : R) := c.2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, r ^ q = (w.2 : R) := w.2.2
  refine ⟨p + q, ?_⟩
  have h2 : r ^ (p + q) * x = (c : R) * (w.1 : R) := by
    rw [pow_add, hp, hq, ← hc]; ring
  rw [h2]
  exact I.mul_mem_left _ w.1.2

private theorem cancel_ideal_product {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens)))
    (h_remaining_3 : F.ideal W = Ideal.span {t}) (ht : t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens))) :
    J.ideal W ≤ J'.ideal W := by
  intro b hb
  have h1 : t * b ∈ F.ideal W * J.ideal W := by
    rw [h_remaining_3]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hb
  have h2 : t * b ∈ F.ideal W * J'.ideal W := idealSheaf_mul_le_pointwise h W h1
  rw [h_remaining_3, Ideal.mem_span_singleton_mul] at h2
  obtain ⟨j, hj, poly_subst_rename⟩ := h2
  have h3 : (b - j) * t = 0 := by
    rw [sub_mul, mul_comm b t, mul_comm j t, poly_subst_rename, sub_self]
  have h4 : b = j := eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp ht).2 (b - j) h3)
  rw [h4]
  exact hj

private theorem ideal_span_top_of_basic_open_cover {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(Y, U))
    (h : ∀ x : Y, x ∈ U → ∃ f : s, x ∈ Y.basicOpen (f : Γ(Y, U))) :
    Ideal.span s = ⊤ := by
  rw [← IsAffineOpen.self_le_iSup_basicOpen_iff hU]
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr (h x hx)

theorem locally_principal_ideal.ideal_sheaf_mul_cancellation_le {F J J' : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (h : F * J ≤ F * J') : J ≤ J' := by
  refine idealSheaf_le_pointwise fun U => ?_
  intro b hb
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have hcover :
      Ideal.span {g : Γ(Y, (U : Y.Opens)) | ∃ n : ℕ, g ^ n * b ∈ J'.ideal U} = ⊤ := by
    refine ideal_span_top_of_basic_open_cover hU _ ?_
    intro x hx
    obtain ⟨V, t, hxV, h_height_pair_u_one, chi_in_weighted_set⟩ := local_principal hF x
    have h_mem_inf : x ∈ (U : Y.Opens) ⊓ (V : Y.Opens) := ⟨hx, hxV⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU V.2 x h_mem_inf
    have h_fg : Y.affineBasicOpen f = Y.affineBasicOpen g := Subtype.ext hfg
    have hcan : J.ideal (Y.affineBasicOpen f) ≤ J'.ideal (Y.affineBasicOpen f) := by
      rw [h_fg]
      refine cancel_ideal_product h (Y.affineBasicOpen g)
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom t) ?_ ?_
      · rw [← F.map_ideal_basicOpen V g, chi_in_weighted_set, Ideal.map_span, Set.image_singleton]
        rfl
      · have := V.2.isLocalization_basicOpen g
        exact IsLocalization.nonZeroDivisors_le_comap (.powers g) Γ(Y, Y.basicOpen g) h_height_pair_u_one
    have h_presheaf_map_2 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ J.ideal (Y.affineBasicOpen f) := by
      rw [← J.map_ideal_basicOpen U f]
      exact Ideal.mem_map_of_mem _ hb
    have presheaf_map_hom : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J'.ideal U) := by
      have h_can_apply := hcan h_presheaf_map_2
      rwa [← J'.map_ideal_basicOpen U f] at h_can_apply
    have := hU.isLocalization_basicOpen f
    obtain ⟨n, hn⟩ :=
      localization_away_cleared_denominator (S := Γ(Y, Y.basicOpen f)) f (J'.ideal U) b presheaf_map_hom
    exact ⟨⟨f, n, hn⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J'.ideal U) _ hcover b ?_
  intro r
  have hr : ∃ n : ℕ, (r : Γ(Y, (U : Y.Opens))) ^ n * b ∈ J'.ideal U := r.2
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem locally_principal_ideal.ideal_sheaf_mul_cancellation_eq {F J J' : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (h : F * J = F * J') : J = J' :=
  le_antisymm (hF.ideal_sheaf_mul_cancellation_le (le_of_eq h)) (hF.ideal_sheaf_mul_cancellation_le (le_of_eq h.symm))

private theorem exists_affine_open_containing_point_in (Z : Scheme.{u}) (x : Z) (W : Z.Opens)
    (hx : x ∈ W) : ∃ V : Z.affineOpens, x ∈ (V : Z.Opens) ∧ (V : Z.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem open_immersion_image_set_eq {X' Y' : Scheme.{u}} (f : X' ⟶ Y')
    [IsOpenImmersion f] (V : X'.Opens) :
    ((f ''ᵁ V : Y'.Opens) : Set Y') = f.base '' (V : Set X') := rfl

private theorem preimage_open_set_eq {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (V : Y'.Opens) :
    ((f ⁻¹ᵁ V : X'.Opens) : Set X') = f.base ⁻¹' (V : Set Y') := rfl

private theorem range_inclusion_eq_open_set {Y' : Scheme.{u}} (U : Y'.Opens) :
    Set.range U.ι.base = (U : Set Y') := U.range_ι

private theorem image_under_inclusion_le_open {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (U.ι ''ᵁ V : Y'.Opens) ≤ U := by
  intro z hz
  have hz' : z ∈ U.ι.base '' (V : Set U.toScheme) := hz
  obtain ⟨w, -, rfl⟩ := hz'
  have hr : U.ι.base w ∈ Set.range U.ι.base := Set.mem_range_self w
  rw [range_inclusion_eq_open_set] at hr
  exact hr

private theorem inclusion_image_preimage_eq {Y' : Scheme.{u}} (U : Y'.Opens) (D : Y'.Opens)
    (hD : D ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
  apply TopologicalSpace.Opens.ext
  rw [open_immersion_image_set_eq, preimage_open_set_eq, Set.image_preimage_eq_inter_range,
    range_inclusion_eq_open_set]
  exact Set.inter_eq_self_of_subset_left hD

private theorem basic_open_appLE_eq_meet {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U : Y'.Opens}
    {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y', U)) :
    X'.basicOpen ((f.appLE U V h).hom r) = V ⊓ f ⁻¹ᵁ (Y'.basicOpen r) := by
  have h1 : (f.appLE U V h).hom r
      = (X'.presheaf.map (homOfLE h).op).hom ((f.app U).hom r) := rfl
  rw [h1, Scheme.basicOpen_res, Scheme.preimage_basicOpen]

private noncomputable def sections_iso_via_inclusion {Y' : Scheme.{u}} (U : Y'.Opens)
    (V : U.toScheme.Opens) : Γ(Y', U.ι ''ᵁ V) ≅ Γ(U.toScheme, V) := U.ι.appIso V

private theorem sections_iso_via_inclusion_hom_eq {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (sections_iso_via_inclusion U V).hom
      = U.ι.appLE (U.ι ''ᵁ V) V (U.ι.preimage_image_eq V).ge :=
  Scheme.Hom.appIso_hom' U.ι V

private theorem appLE_compatibility_of_le {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U₁ U₂ : Y'.Opens}
    (e : U₁ ≤ U₂) {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U₁) (h' : V ≤ f ⁻¹ᵁ U₂) :
    Y'.presheaf.map (homOfLE e).op ≫ f.appLE U₁ V h = f.appLE U₂ V h' :=
  Scheme.Hom.map_appLE f h (homOfLE e).op

theorem locally_principal_ideal.comap_preserves_well_behaved {F : Y.IdealSheafData} (hF : locally_principal_ideal F)
    (U : Y.Opens) : locally_principal_ideal (F.comap U.ι) := by
  intro x
  obtain ⟨W, t, hy_witness, ht, h_remaining_3⟩ := hF (U.ι.base x)
  obtain ⟨V₀, v0_exists, v_bound⟩ :=
    exists_affine_open_containing_point_in U.toScheme x (U.ι ⁻¹ᵁ (W : Y.Opens)) hy_witness
  have is_affine_open_image : IsAffineOpen (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) :=
    V₀.2.image_of_isOpenImmersion U.ι
  have mem_image_open : U.ι.base x ∈ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := ⟨x, v0_exists, rfl⟩
  obtain ⟨a, b, hab, hya⟩ :=
    exists_basicOpen_le_affine_inter W.2 is_affine_open_image (U.ι.base x) ⟨hy_witness, mem_image_open⟩
  have h_basic_open_subset : Y.basicOpen a ≤ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := by
    rw [hab]
    exact Y.basicOpen_le b
  have h_mul_le_11 : Y.basicOpen a ≤ U := h_basic_open_subset.trans (image_under_inclusion_le_open U (V₀ : U.toScheme.Opens))
  have h_bound_14 : Y.basicOpen a ≤ (W : Y.Opens) := Y.basicOpen_le a
  have preimage_basic_open_le : U.ι ⁻¹ᵁ (Y.basicOpen a) ≤ (V₀ : U.toScheme.Opens) := by
    intro z hz
    have h2 : z ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) := h_basic_open_subset hz
    rwa [U.ι.preimage_image_eq] at h2
  have h_v_eq_subst : U.toScheme.basicOpen
      ((U.ι.appLE (W : Y.Opens) (V₀ : U.toScheme.Opens) v_bound).hom a)
      = U.ι ⁻¹ᵁ (Y.basicOpen a) := by
    rw [basic_open_appLE_eq_meet]
    exact inf_eq_right.mpr preimage_basic_open_le
  have is_affine_open : IsAffineOpen (U.ι ⁻¹ᵁ (Y.basicOpen a)) := by
    rw [← h_v_eq_subst]
    exact V₀.2.basicOpen _
  have h_zero_locus_prop : U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a)) = Y.basicOpen a :=
    inclusion_image_preimage_eq U (Y.basicOpen a) h_mul_le_11
  have h_image_le_open : (U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a))) ≤ (W : Y.Opens) := by
    rw [h_zero_locus_prop]
    exact h_bound_14
  have h_preimage_le : (U.ι ⁻¹ᵁ (Y.basicOpen a)) ≤ U.ι ⁻¹ᵁ (W : Y.Opens) := fun z hz => h_bound_14 hz
  refine ⟨⟨U.ι ⁻¹ᵁ (Y.basicOpen a), is_affine_open⟩,
    (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_preimage_le).hom t, hya, ?_, ?_⟩
  · have := W.2.isLocalization_basicOpen a
    have ht' : (Y.presheaf.map (homOfLE h_bound_14).op).hom t
        ∈ nonZeroDivisors Γ(Y, Y.basicOpen a) :=
      IsLocalization.nonZeroDivisors_le_comap (.powers a) Γ(Y, Y.basicOpen a) ht
    have centralizer_adjoin_approx : Y.presheaf.map (homOfLE h_bound_14).op ≫ Y.presheaf.map (eqToHom h_zero_locus_prop).op ≫
        (sections_iso_via_inclusion U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom
        = U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_preimage_le := by
      rw [sections_iso_via_inclusion_hom_eq, ← Category.assoc, ← Functor.map_comp]
      have h3 : eqToHom h_zero_locus_prop ≫ homOfLE h_bound_14 = homOfLE h_image_le_open := Subsingleton.elim _ _
      have h_g3_fixed : (homOfLE h_bound_14).op ≫ (eqToHom h_zero_locus_prop).op = (homOfLE h_image_le_open).op := by
        rw [← op_comp, h3]
      rw [h_g3_fixed]
      exact appLE_compatibility_of_le U.ι h_image_le_open _ h_preimage_le
    have hfin : (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_preimage_le).hom t
        = (sections_iso_via_inclusion U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom.hom
            ((Y.presheaf.map (eqToHom h_zero_locus_prop).op).hom
              ((Y.presheaf.map (homOfLE h_bound_14).op).hom t)) := by
      rw [← centralizer_adjoin_approx]
      rfl
    rw [hfin]
    exact ring_iso_preserves_nonzero_divisors
      (Y.presheaf.mapIso (eqToIso h_zero_locus_prop).op ≪≫ sections_iso_via_inclusion U (U.ι ⁻¹ᵁ (Y.basicOpen a))) ht'
  · rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict F U.ι W
      ⟨U.ι ⁻¹ᵁ (Y.basicOpen a), is_affine_open⟩ h_preimage_le, h_remaining_3, Ideal.map_span, Set.image_singleton]

theorem locally_principal_ideal.comap_ideal_sheaf_mul_cancellation_le {F : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J ≤ F.comap U.ι * J') : J ≤ J' :=
  (hF.comap_preserves_well_behaved U).ideal_sheaf_mul_cancellation_le h

theorem locally_principal_ideal.comap_ideal_sheaf_mul_cancellation_eq {F : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J = F.comap U.ι * J') : J = J' :=
  (hF.comap_preserves_well_behaved U).ideal_sheaf_mul_cancellation_eq h

private theorem colon_mem_of_mul_mem_span {R : Type*} [CommRing R] (I : Ideal R) (s : Set R)
    (x : R) (h : ∀ g ∈ s, x * g ∈ I) : x ∈ I.colon (Submodule.span R s) := by
  refine Submodule.mem_colon.2 ?_
  intro p hp
  rw [smul_eq_mul]
  induction hp using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rw [mul_zero]; exact zero_mem I
  | add y z _ _ ihy ihz => rw [mul_add]; exact add_mem ihy ihz
  | smul c y _ ih =>
    rw [smul_eq_mul, ← mul_assoc, mul_comm x c, mul_assoc]
    exact I.mul_mem_left c ih

private theorem colon_map_localization_away {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (I J : Ideal R) (left_kernel_of_one_minus_eps : J.FG) :
    Ideal.map (algebraMap R S) (I.colon J) =
      (Ideal.map (algebraMap R S) I).colon (Ideal.map (algebraMap R S) J) := by
  refine le_antisymm ?_ ?_
  · have hsub : Ideal.map (algebraMap R S) (I.colon J) * Ideal.map (algebraMap R S) J ≤
        Ideal.map (algebraMap R S) I := by
      rw [← Ideal.map_mul]
      refine Ideal.map_mono (Ideal.mul_le.2 ?_)
      intro a ha b hb
      have ha' := Submodule.mem_colon.mp ha b hb
      rwa [smul_eq_mul] at ha'
    intro z hz
    refine Submodule.mem_colon.2 ?_
    intro p hp
    rw [smul_eq_mul]
    exact hsub (Ideal.mul_mem_mul hz hp)
  · intro b hb
    obtain ⟨s, hs⟩ := left_kernel_of_one_minus_eps
    obtain ⟨w, hab⟩ := IsLocalization.surj (M := Submonoid.powers r) b
    have key : ∀ g ∈ (s : Set R), ∃ n : ℕ, r ^ n * (w.1 * g) ∈ I := by
      intro g hg
      have gj_nonneg : g ∈ J := by
        rw [← hs]; exact Submodule.subset_span hg
      have h1 := Submodule.mem_colon.mp hb (algebraMap R S g) (Ideal.mem_map_of_mem _ gj_nonneg)
      rw [smul_eq_mul] at h1
      have h2 : algebraMap R S (w.1 * g) ∈ Ideal.map (algebraMap R S) I := by
        have heq : algebraMap R S (w.1 * g) =
            b * algebraMap R S g * algebraMap R S (w.2 : R) := by
          rw [map_mul, ← hab]; ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ h1
      exact localization_away_cleared_denominator r I (w.1 * g) h2
    choose! n hn using key
    have norm_eq_a : r ^ (s.sup n) * w.1 ∈ I.colon J := by
      rw [← hs]
      refine colon_mem_of_mul_mem_span I (↑s) (r ^ (s.sup n) * w.1) ?_
      intro g hg
      have hle : n g ≤ s.sup n := Finset.le_sup (Finset.mem_coe.mp hg)
      have hg' := hn g hg
      have house_pow_le_pow_house : r ^ (s.sup n - n g) * r ^ (n g) = r ^ (s.sup n) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hasFDeriv_re_of_hasDerivAt : r ^ (s.sup n) * w.1 * g = r ^ (s.sup n - n g) * (r ^ (n g) * (w.1 * g)) := by
        rw [← house_pow_le_pow_house]; ring
      rw [hasFDeriv_re_of_hasDerivAt]
      exact I.mul_mem_left _ hg'
    have hmem : r ^ (s.sup n) * (w.2 : R) ∈ Submonoid.powers r :=
      mul_mem (pow_mem (Submonoid.mem_powers r) _) w.2.2
    have hunit : IsUnit (algebraMap R S (r ^ (s.sup n) * (w.2 : R))) :=
      IsLocalization.map_units (M := Submonoid.powers r) S
        ⟨r ^ (s.sup n) * (w.2 : R), hmem⟩
    obtain ⟨v, ratio_le_sum_cross⟩ := hunit.exists_right_inv
    have hb2 : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) ∈
        Ideal.map (algebraMap R S) (I.colon J) := by
      have heq : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) =
          algebraMap R S (r ^ (s.sup n) * w.1) := by
        rw [map_mul, map_mul, ← hab]; ring
      rw [heq]
      exact Ideal.mem_map_of_mem _ norm_eq_a
    have hbv := Ideal.mul_mem_right v (Ideal.map (algebraMap R S) (I.colon J)) hb2
    rw [mul_assoc, ratio_le_sum_cross, mul_one] at hbv
    exact hbv

theorem colon_ideal_sheaf_basic_open_compat [IsLocallyNoetherian Y]
    (I' F : Y.IdealSheafData) (U : Y.affineOpens) (f : Γ(Y, U)) :
    Ideal.map (CommRingCat.Hom.hom (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op))
        ((I'.ideal U).colon (F.ideal U)) =
      (I'.ideal (Y.affineBasicOpen f)).colon (F.ideal (Y.affineBasicOpen f)) := by
  have := IsLocallyNoetherian.component_noetherian U
  have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := U.2.isLocalization_basicOpen f
  have key := colon_map_localization_away (S := Γ(Y, Y.basicOpen f)) f (I'.ideal U) (F.ideal U)
    (IsNoetherian.noetherian (F.ideal U))
  rw [← I'.map_ideal_basicOpen U f, ← F.map_ideal_basicOpen U f]
  exact key

def ideal_sheaf_colon [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := (I'.ideal U).colon (F.ideal U)
  map_ideal_basicOpen := colon_ideal_sheaf_basic_open_compat I' F

@[simp]
theorem ideal_sheaf_colon_apply [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData)
    (U : Y.affineOpens) :
    (ideal_sheaf_colon I' F).ideal U = (I'.ideal U).colon (F.ideal U) :=
  rfl

private theorem principal_ideal_mul_colon_eq_self {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : ∃ f : R, P = Ideal.span {f}) (left_kernel_of_one_minus_eps : J ≤ P) : P * J.colon P = J := by
  obtain ⟨f, rfl⟩ := hP
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (left_kernel_of_one_minus_eps hy)
    have hc : c ∈ J.colon (Ideal.span {f}) := by
      refine Submodule.mem_colon.2 ?_
      intro p hp
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [smul_eq_mul]
      have hasFDeriv_re_of_hasDerivAt : c * (d * f) = d * (c * f) := by ring
      rw [hasFDeriv_re_of_hasDerivAt]
      exact J.mul_mem_left d hy
    have hmem := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hc
    rwa [mul_comm f c] at hmem

private theorem principal_ideal_transport_across_eq {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    {W W' : Y'.affineOpens} (hW : W = W')
    (h : ∃ f : Γ(Y', W'), F.ideal W' = Ideal.span {f}) :
    ∃ f : Γ(Y', W), F.ideal W = Ideal.span {f} := by
  subst hW
  exact h

private theorem locally_principal_cover {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    (hF : locally_principal_ideal F) (U : Y'.affineOpens) (y : Y')
    (hy : y ∈ (U : Y'.Opens)) :
    ∃ g : Γ(Y', U), y ∈ Y'.basicOpen g ∧
      ∃ f : Γ(Y', Y'.affineBasicOpen g), F.ideal (Y'.affineBasicOpen g) = Ideal.span {f} := by
  obtain ⟨V, perm_invariant_family_pointwise, hyV, h_f_property, h_height_bound_34⟩ := hF y
  obtain ⟨g, h, heq, hyg⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hy, hyV⟩
  refine ⟨g, hyg, ?_⟩
  have h_affine_basic_eq : Y'.affineBasicOpen g = Y'.affineBasicOpen h := Subtype.ext heq
  refine principal_ideal_transport_across_eq F h_affine_basic_eq ?_
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := F.map_ideal_basicOpen V h
  rw [h_height_bound_34, Ideal.map_span, Set.image_singleton] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  exact ⟨_, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm⟩

private theorem basic_open_cover_implies_span_top {Y' : Scheme.{u}} (U : Y'.affineOpens)
    (T : Set Γ(Y', U))
    (hcov : ∀ y : Y', y ∈ (U : Y'.Opens) → ∃ g ∈ T, y ∈ Y'.basicOpen g) :
    Ideal.span T = ⊤ := by
  refine ideal_span_top_of_basic_open_cover U.2 T ?_
  intro y hy
  obtain ⟨g, h_cutoff_estimate, hyg⟩ := hcov y hy
  exact ⟨⟨g, h_cutoff_estimate⟩, hyg⟩

private theorem power_mul_mem_colon_mul_colon {Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (F I' : Y'.IdealSheafData) (h_choose_witness_3 : ∀ U : Y'.affineOpens, I'.ideal U ≤ F.ideal U)
    (U : Y'.affineOpens) (x : Γ(Y', U)) (hx : x ∈ I'.ideal U) (g : Γ(Y', U))
    (f : Γ(Y', Y'.affineBasicOpen g))
    (hf : F.ideal (Y'.affineBasicOpen g) = Ideal.span {f}) :
    ∃ n : ℕ, g ^ n * x ∈ F.ideal U * (I'.ideal U).colon (F.ideal U) := by
  have : IsLocalization.Away g Γ(Y', Y'.basicOpen g) := U.2.isLocalization_basicOpen g
  have h1 : Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
      (F.ideal U * (I'.ideal U).colon (F.ideal U)) = I'.ideal (Y'.affineBasicOpen g) := by
    rw [Ideal.map_mul, F.map_ideal_basicOpen U g,
      colon_ideal_sheaf_basic_open_compat I' F U g]
    exact principal_ideal_mul_colon_eq_self ⟨f, hf⟩ (h_choose_witness_3 (Y'.affineBasicOpen g))
  have h2 : (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op)) x ∈
      Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := by
    rw [h1, ← I'.map_ideal_basicOpen U g]
    exact Ideal.mem_map_of_mem _ hx
  have h3 : algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g) x ∈
      Ideal.map (algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := h2
  exact localization_away_cleared_denominator g _ x h3

theorem locally_principal_ideal.locally_principal_colon_mul_eq [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : locally_principal_ideal F) (hI : I' ≤ F) :
    F * ideal_sheaf_colon I' F = I' := by
  have h_choose_witness_3 : ∀ U : Y.affineOpens, I'.ideal U ≤ F.ideal U := fun U => hI U
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [idealSheaf_mul_ideal, ideal_sheaf_colon_apply]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro x hx
    have h_deformation : Ideal.span {g : Γ(Y, U) | ∃ f : Γ(Y, Y.affineBasicOpen g),
        F.ideal (Y.affineBasicOpen g) = Ideal.span {f}} = ⊤ := by
      refine basic_open_cover_implies_span_top U _ ?_
      intro y hy
      obtain ⟨g, hyg, hfg⟩ := locally_principal_cover F hF U y hy
      exact ⟨g, hfg, hyg⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ h_deformation x ?_
    intro r
    have hr : ∃ f : Γ(Y, Y.affineBasicOpen (r : Γ(Y, U))),
        F.ideal (Y.affineBasicOpen (r : Γ(Y, U))) = Ideal.span {f} := r.2
    obtain ⟨f, hf⟩ := hr
    obtain ⟨n, hn⟩ := power_mul_mem_colon_mul_colon F I' h_choose_witness_3 U x hx (r : Γ(Y, U)) f hf
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem locally_principal_ideal.field_closure_element_factorization [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : locally_principal_ideal F) (hI : I' ≤ F) :
    ∃ J : Y.IdealSheafData, F * J = I' :=
  ⟨ideal_sheaf_colon I' F, hF.locally_principal_colon_mul_eq hI⟩

theorem locally_principal_ideal.locally_principal_factorization_unique [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : locally_principal_ideal F) (hI : I' ≤ F) :
    ∃! J : Y.IdealSheafData, F * J = I' := by
  refine ⟨ideal_sheaf_colon I' F, hF.locally_principal_colon_mul_eq hI, ?_⟩
  intro J left_kernel_of_one_minus_eps
  exact hF.ideal_sheaf_mul_cancellation_eq (left_kernel_of_one_minus_eps.trans (hF.locally_principal_colon_mul_eq hI).symm)

variable {X X₁ : Scheme.{u}}

theorem comap_power_le_pullback_power (π : X₁ ⟶ X) {Z I : X.IdealSheafData} {n : ℕ}
    (hI : I ≤ Z ^ n) : I.comap π ≤ ideal_sheaf_data_comap π Z ^ n := by
  rw [ideal_sheaf_data_comap_eq, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
  exact hI

theorem comap_factorization_exists_unique_pullback_principal [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (morphism_evaluation_at_points : locally_principal_ideal (ideal_sheaf_data_comap π Z))
    (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, ideal_sheaf_data_comap π Z ^ n * J = I.comap π :=
  (morphism_evaluation_at_points.pow n).locally_principal_factorization_unique (comap_power_le_pullback_power π hI)

theorem comap_factorization_exists_unique_flat [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : normalized_blowup π Z) (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, ideal_sheaf_data_comap π Z ^ n * J = I.comap π := by
  have morphism_evaluation_at_points : locally_principal_ideal (ideal_sheaf_data_comap π Z) := by
    rw [ideal_sheaf_data_comap_eq]
    exact hπ.1
  exact comap_factorization_exists_unique_pullback_principal π Z I n morphism_evaluation_at_points hI

def integral_closure_ideal_ideal_sheaf_smooth_resolution [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z I : X.IdealSheafData)
    (n : ℕ) (h_blowup : normalized_blowup π Z) (_hI : I ≤ Z ^ n) : X₁.IdealSheafData :=
  ideal_sheaf_colon (I.comap π) (ideal_sheaf_data_comap π Z ^ n)

theorem integral_closure_mul_eq_comap [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : normalized_blowup π Z) (hI : I ≤ Z ^ n) :
    ideal_sheaf_data_comap π Z ^ n * integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I n hπ hI = I.comap π := by
  have morphism_evaluation_at_points : locally_principal_ideal (ideal_sheaf_data_comap π Z) := by
    rw [ideal_sheaf_data_comap_eq]
    exact hπ.1
  have hle : I.comap π ≤ ideal_sheaf_data_comap π Z ^ n := comap_power_le_pullback_power π hI
  exact (morphism_evaluation_at_points.pow n).locally_principal_colon_mul_eq hle

theorem integral_closure_unique [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : normalized_blowup π Z) (hI : I ≤ Z ^ n)
    (J : X₁.IdealSheafData) (left_kernel_of_one_minus_eps : ideal_sheaf_data_comap π Z ^ n * J = I.comap π) :
    J = integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I n hπ hI :=
  (comap_factorization_exists_unique_flat π Z I n hπ hI).unique left_kernel_of_one_minus_eps
    (integral_closure_mul_eq_comap π Z I n hπ hI)

theorem integral_closure_satisfies_condition [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : normalized_blowup π Z) (hI : I ≤ Z) :
    ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution π Z I (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I 1 hπ (by simpa using hI)) := by
  have h := integral_closure_mul_eq_comap π Z I 1 hπ (by simpa using hI)
  rw [pow_one] at h
  exact h

theorem integral_closure_exists_unique [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : normalized_blowup π Z) (hI : I ≤ Z) :
    ∃! J : X₁.IdealSheafData, ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution π Z I J := by
  have hI1 : I ≤ Z ^ 1 := by
    rw [pow_one]
    exact hI
  have h := comap_factorization_exists_unique_flat π Z I 1 hπ hI1
  rw [pow_one] at h
  exact h

end ideal_sheaf_smooth_resolution

end
