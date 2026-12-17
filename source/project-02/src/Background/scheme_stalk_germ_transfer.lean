import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.etale_pullback_scheme
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.ideal_sheaf_localization_4
import Background.differential_ideal_closure
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.truncated_taylor_sum
import Background.truncated_exp_approximation
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_localization_2

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem local_hom_kernel_in_maximal_ideal {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section chart_data_matrix_quadratic_forms

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem top_iso_preserves_coordinates (c : tale_chart_data p U m) (j : Fin m) :
    U.topIso.hom.hom (c.chart_section_from_coord j) = c.mv_polynomial_var_image j :=
  rfl

private theorem appLE_top_iso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq ..

private theorem germ_maximal_ideal_transfer_along_open {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : open_subscheme_coe V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (open_subscheme_coe V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (open_subscheme_coe V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : open_subscheme_coe V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have norm_sq_eq_3 : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (appLE_top_iso_inv V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (open_subscheme_coe V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (open_subscheme_coe V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (open_subscheme_coe V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (open_subscheme_coe V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (open_subscheme_coe V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply norm_sq_eq_3
  have hmem : open_subscheme_coe V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (open_subscheme_coe V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem germ_agrees_on_maximal_ideal {n : ℕ} (c₁ c₂ : tale_chart_data p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (hypothesis_name : ∀ i : Fin n, i ≠ j → c₁.mv_polynomial_var_image i = c₂.mv_polynomial_var_image i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    residue_field_maps_agree c₁ c₂ x hx := by
  refine coincidence_on_open_subscheme c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.mv_polynomial_var_image j) = c₁.chart_section_from_coord j :=
      Iso.hom_inv_id_apply U.topIso (c₁.chart_section_from_coord j)
    have e2 : U.topIso.inv.hom (c₂.mv_polynomial_var_image j) = c₂.chart_section_from_coord j :=
      Iso.hom_inv_id_apply U.topIso (c₂.chart_section_from_coord j)
    have h1 := germ_maximal_ideal_transfer_along_open U x hx (by trivial) (c₁.mv_polynomial_var_image j) hg₁
    have h2 := germ_maximal_ideal_transfer_along_open U x hx (by trivial) (c₂.mv_polynomial_var_image j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := hypothesis_name i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.chart_section_from_coord i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.chart_section_from_coord i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.chart_section_from_coord i = c₂.chart_section_from_coord i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.chart_section_from_coord i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.chart_section_from_coord i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem section_agreement_on_finset {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : tale_chart_data p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.mv_polynomial_var_image i = c₂.mv_polynomial_var_image i) :
    c₁.pullback_ideal S = c₂.pullback_ideal S := by
  have h_affine_open_5 : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.chart_section_from_coord i = c₂.chart_section_from_coord i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.chart_section_from_coord i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.chart_section_from_coord i)))
    exact key
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3,
    Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map, Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end chart_data_matrix_quadratic_forms

private theorem ring_hom_to_nontrivial_kills_maximal_ideal {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem stalk_map_eq_of_eq_morphism {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem ideal_map_stalk_transport {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (stalk_ideal I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (stalk_ideal I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem stalk_map_commutes_with_germ {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem stalk_map_preserves_maximal_ideal_ideal_sheaf_smooth_resolution {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem appLE_top_iso_compat {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have embed_extended_into_augmented : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq ..
  have map_id_eq_x : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [embed_extended_into_augmented, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [map_id_eq_x]
    exact Category.comp_id _
  rw [hcomp, appLE_top_iso_inv U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem formally_etale_local_congruence (ceil_t_pow : Type u) [Field ceil_t_pow] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra ceil_t_pow R] [Algebra (MvPolynomial ι ceil_t_pow) R] [IsScalarTower ceil_t_pow (MvPolynomial ι ceil_t_pow) R]
    [Algebra.FormallyEtale (MvPolynomial ι ceil_t_pow) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : ceil_t_pow, φ (algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.C c)))
    (kernel_nonzero : ∀ i : ι, i ≠ j → φ (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R i)
      = φ' (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R i))
    (hj : φ (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R j) + φ b
      = φ' (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * derivation_closure_ideal ceil_t_pow J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ independent_family_construction : Ideal B, φ b ∈ independent_family_construction → ∀ f : R, φ f - φ' f ∈ independent_family_construction) := by
  classical
  have hD1 : (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R j) = 1 :=
    integral_closure_kahler_differential.kaehler_differential_derivation_diagonal ceil_t_pow ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R i) = 0 :=
    fun i hi => integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal ceil_t_pow ι R j i (Ne.symm hi)
  have h_irred_poly : ∀ c : ceil_t_pow, (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j)
      (algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.C c)) = 0 := by
    intro c
    have is_unit_preserved_under_ring_map : algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.C c) = algebraMap ceil_t_pow R c := by
      rw [IsScalarTower.algebraMap_apply ceil_t_pow (MvPolynomial ι ceil_t_pow) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [is_unit_preserved_under_ring_map]
    exact Derivation.map_algebraMap _ c
  have h_homogeneous_4 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      graded_valuation_witt_vectors.truncated_taylor_sum φ (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) (φ b) N
          (algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have co_intertwining : algebraMap (MvPolynomial ι ceil_t_pow) R (MvPolynomial.X i)
        = integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [co_intertwining, truncated_exp_at_one,   pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R i)
            - φ' (integral_closure_kahler_differential.mv_polynomial_var_image ceil_t_pow ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [kernel_nonzero i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [co_intertwining, truncated_exp_second_order φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [co_intertwining, truncated_exp_second_order φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          kernel_nonzero i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := approximation_on_polynomial_generators (k := ceil_t_pow) (ι := ι) φ φ'
    (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) (φ b) hβ hconst h_irred_poly h_homogeneous_4
  have : Algebra.FormallyUnramified (MvPolynomial ι ceil_t_pow) R := inferInstance
  refine ⟨fun M J bm_def h_main_3 => ?_, fun independent_family_construction h_b_in_ideal f => ?_⟩
  · exact map_ideal_le_map_ideal_via_deriv (MvPolynomial ι ceil_t_pow) φ φ'
      (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) (φ b) b J hcong hβ hrep rfl
      (derivation_ideal_stability ceil_t_pow M J (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) b h_main_3 bm_def)
  · exact diff_in_ideal_containing_beta (MvPolynomial ι ceil_t_pow) φ φ'
      (integral_closure_kahler_differential.kaehler_differential_derivation ceil_t_pow ι R j) (φ b) hcong hβ hrep independent_family_construction h_b_in_ideal f

private theorem smooth_local_congruence (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : tale_chart_data p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = stalk_ring_hom_from_spec k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (stalk_ring_hom_from_spec k p x a) = φ' (stalk_ring_hom_from_spec k p x a))
    (kernel_nonzero : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.mv_polynomial_var_image i))
      = φ' ((X.presheaf.germ U x hx).hom (c.mv_polynomial_var_image i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.mv_polynomial_var_image j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.mv_polynomial_var_image j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * derivation_closure_ideal k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ independent_family_construction : Ideal B, φ b ∈ independent_family_construction → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ independent_family_construction) := by
  classical
  let algebra_instance_15 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.away_localization_ring_hom)
  have h_scalar_tower_16 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show stalk_ring_hom_from_spec k p x a
      = (X.presheaf.germ U x hx).hom (c.away_localization_ring_hom (MvPolynomial.C a))
    rw [tale_chart_data.eval_ring_hom_C_pointwise, germ_comp_spec_map_apply]
  have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let poly_algebra_inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let stalk_algebra_4 : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.chart_algebra_formally_etale hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.mv_polynomial_var_image i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.away_localization_ring_hom (MvPolynomial.X (ULift.up i))) = _
    rw [tale_chart_data.eval_ring_hom_X_maps_to_coord]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = stalk_ring_hom_from_spec k p x a := by
      show (X.presheaf.germ U x hx).hom (c.away_localization_ring_hom (MvPolynomial.C a)) = _
      rw [tale_chart_data.eval_ring_hom_C_pointwise, germ_comp_spec_map_apply]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact kernel_nonzero i hij
  have hj' : φ (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact formally_etale_local_congruence k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem blowup_stalk_homomorphism_properties (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : tale_chart_data p U n) (x : X) (hx : x ∈ U)
    (h : residue_field_maps_agree c₁ c₂ x hx) :
    (∀ i : Fin n,
        (stalk_map_via_first_path c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image i))
          = (stalk_map_via_second_path c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i)))
      ∧ (∀ a : k, (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_ring_hom_from_spec k p x a)
          = (stalk_map_via_second_path c₁ c₂ x hx h).hom (stalk_ring_hom_from_spec k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (stalk_map_via_second_path c₁ c₂ x hx h).hom a - (stalk_map_via_first_path c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h))) := by
  have hfb : (pullback_fst_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h) = x :=
    first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h
  have quadratic_form_bound_by_rank : (pullback_snd_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h) = x :=
    second_map_base_sends_pullback_point_to_p c₁ c₂ x hx h
  have e₁ : (⊤ : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).Opens) ≤ (pullback_fst_to_P c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).Opens) ≤ (pullback_snd_to_P c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have weighted_summable_submodule : ∀ i : Fin n,
      (stalk_map_via_first_path c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image i))
        = (stalk_map_via_second_path c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i)) := by
    intro i
    rw [stalk_map_first_path_unfold, stalk_map_second_path_unfold,
      stalk_map_commutes_with_germ (pullback_fst_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.mv_polynomial_var_image i),
      stalk_map_commutes_with_germ (pullback_snd_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x quadratic_form_bound_by_rank U hx ⊤
        trivial e₂ (c₂.mv_polynomial_var_image i)]
    have hc₁ : c₁.mv_polynomial_var_image i = U.topIso.hom.hom (c₁.chart_section_from_coord i) := rfl
    have hc₂ : c₂.mv_polynomial_var_image i = U.topIso.hom.hom (c₂.chart_section_from_coord i) := rfl
    rw [hc₁, hc₂,
      appLE_top_iso_compat U (pullback_fst_to_P c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.chart_section_from_coord i),
      appLE_top_iso_compat U (pullback_snd_to_P c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.chart_section_from_coord i)]
    exact congrArg _ (pullback_fst_snd_agree_on_sections c₁ c₂ i)
  have parameter_bundle_sections : ∀ a : k,
      (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_ring_hom_from_spec k p x a)
        = (stalk_map_via_second_path c₁ c₂ x hx h).hom (stalk_ring_hom_from_spec k p x a) := by
    intro a
    rw [← germ_comp_spec_map_apply k p U x hx a, stalk_map_first_path_unfold,
      stalk_map_second_path_unfold,
      stalk_map_commutes_with_germ (pullback_fst_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (structure_morphism_ring_hom k p U a),
      stalk_map_commutes_with_germ (pullback_snd_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x quadratic_form_bound_by_rank U hx ⊤
        trivial e₂ (structure_morphism_ring_hom k p U a),
      appLE_element_wise_compatibility k p (pullback_fst_to_P c₁ c₂) U ⊤ e₁ a,
      appLE_element_wise_compatibility k p (pullback_snd_to_P c₁ c₂) U ⊤ e₂ a,
      equalizer_maps_agree_after_composition c₁ c₂]
  refine ⟨weighted_summable_submodule, parameter_bundle_sections, ?_⟩
  have centralizer_adjoin_approx : lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_fst_to_P c₁ c₂
      = lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_snd_to_P c₁ c₂ := by
    show lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [lift_fst_then_map_simp, lift_snd_then_map_simp]
  have hbf : (lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_fst_to_P c₁ c₂).base
      (point_to_spec_residue_field (open_subscheme_coe U x hx)) = x := hfb
  have hbs : (lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_snd_to_P c₁ c₂).base
      (point_to_spec_residue_field (open_subscheme_coe U x hx)) = x := quadratic_form_bound_by_rank
  have h_stalk_map_eq := stalk_map_eq_of_eq_morphism (lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_fst_to_P c₁ c₂)
    (lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_snd_to_P c₁ c₂) centralizer_adjoin_approx
    (point_to_spec_residue_field (open_subscheme_coe U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (open_subscheme_coe U x hx))).presheaf.stalk
        (point_to_spec_residue_field (open_subscheme_coe U x hx)),
      σ = (lift_to_pullback_at_residue_field c₁ c₂ x hx h).stalkMap (point_to_spec_residue_field (open_subscheme_coe U x hx)) :=
    ⟨_, rfl⟩
  have h_stalk_map : (lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_fst_to_P c₁ c₂).stalkMap
        (point_to_spec_residue_field (open_subscheme_coe U x hx))
      = (pullback_fst_to_P c₁ c₂).stalkMap (point_in_pullback_fiber c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have h_stalk_map_2 : (lift_to_pullback_at_residue_field c₁ c₂ x hx h ≫ pullback_snd_to_P c₁ c₂).stalkMap
        (point_to_spec_residue_field (open_subscheme_coe U x hx))
      = (pullback_snd_to_P c₁ c₂).stalkMap (point_in_pullback_fiber c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have v_le_bound_expr : stalk_map_via_first_path c₁ c₂ x hx h ≫ σ
      = stalk_map_via_second_path c₁ c₂ x hx h ≫ σ := by
    rw [stalk_map_first_path_unfold, stalk_map_second_path_unfold, Category.assoc, Category.assoc,
      ← h_stalk_map, ← h_stalk_map_2]
    exact h_stalk_map_eq
  intro a
  have hc := congrArg CommRingCat.Hom.hom v_le_bound_expr
  have h0 : σ.hom ((stalk_map_via_first_path c₁ c₂ x hx h).hom a)
      = σ.hom ((stalk_map_via_second_path c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine ring_hom_to_nontrivial_kills_maximal_ideal σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem comap_ideal_equality_at_blowup_point
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : ideal_sheaf_convergence_condition k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : tale_chart_data p U n) (j : Fin n)
    (hypothesis_name : ∀ i : Fin n, i ≠ j → c₁.mv_polynomial_var_image i = c₂.mv_polynomial_var_image i)
    (x : X) (hx : x ∈ U)
    (h_mem_witness_2 : c₁.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
    (h_submodule_mem : c₂.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂)]
    (h : residue_field_maps_agree c₁ c₂ x hx) :
    stalk_ideal (I.comap (pullback_fst_to_P c₁ c₂)) (point_in_pullback_fiber c₁ c₂ x hx h) =
      stalk_ideal (I.comap (pullback_snd_to_P c₁ c₂)) (point_in_pullback_fiber c₁ c₂ x hx h) := by
  classical
  obtain ⟨weighted_summable_submodule, parameter_bundle_sections, blowup_stalk_hom_prop⟩ := blowup_stalk_homomorphism_properties k p c₁ c₂ x hx h
  have stalk_property : ∀ a : ↥(X.presheaf.stalk x),
      (stalk_map_via_first_path c₁ c₂ x hx h).hom a - (stalk_map_via_second_path c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (blowup_stalk_hom_prop a)
    rwa [neg_sub] at hneg
  have hfb : (pullback_fst_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h) = x :=
    first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h
  have quadratic_form_bound_by_rank : (pullback_snd_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h) = x :=
    second_map_base_sends_pullback_point_to_p c₁ c₂ x hx h
  let stalk_algebra : Algebra k ↥(X.presheaf.stalk x) := stalk_algebra_from_spec k p x
  have h_noetherian : IsNoetherianRing
      ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) := inferInstance
  let stalk_algebra_2 : Algebra ℚ ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((stalk_ring_hom_from_spec k (pullback_fst_to_P c₁ c₂ ≫ p) (point_in_pullback_fiber c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : iterate_ideal_sheaf_op k p I m * ideal_sheaf_integral_closure k p I ≤ I := hinv
  have h_main_3 : stalk_ideal (iterate_ideal_sheaf_op k p I m) x * derivation_closure_ideal k (stalk_ideal I x)
      ≤ stalk_ideal I x := by
    have h0 := stalk_ideal_monotone hinv' x
    rw [stalk_map_mul, ideal_transform_commutes_with_stalk_map k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)
      ∈ stalk_ideal (iterate_ideal_sheaf_op k p I m) x :=
    germ_of_section_in_stalk_ideal (iterate_ideal_sheaf_op k p I m) x ⟨U, hU⟩ hx h_mem_witness_2
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j)
      ∈ stalk_ideal (iterate_ideal_sheaf_op k p I m) x :=
    germ_of_section_in_stalk_ideal (iterate_ideal_sheaf_op k p I m) x ⟨U, hU⟩ hx h_submodule_mem
  have zmod_two_2 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image i) = (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i) :=
    fun i hi => congrArg _ (hypothesis_name i hi)
  have h12 : Ideal.map (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_ideal I x)
      ≤ Ideal.map (stalk_map_via_second_path c₁ c₂ x hx h).hom (stalk_ideal I x) := by
    have kernel_nonzero : ∀ i : Fin n, i ≠ j →
        (stalk_map_via_second_path c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image i))
          = (stalk_map_via_first_path c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image i)) := by
      intro i hi
      rw [zmod_two_2 i hi, ← weighted_summable_submodule i, zmod_two_2 i hi]
    have hj' : (stalk_map_via_second_path c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j))
        + (stalk_map_via_second_path c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j)
              - (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j))
        = (stalk_map_via_first_path c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)) := by
      rw [map_sub, weighted_summable_submodule j]
      ring
    have hβ : (stalk_map_via_second_path c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j)
          - (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j))
        ∈ IsLocalRing.maximalIdeal
            ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) :=
      stalk_map_preserves_maximal_ideal_ideal_sheaf_smooth_resolution (pullback_snd_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x
        quadratic_form_bound_by_rank (Submodule.sub_mem _ hg₂ hg₁)
    exact (smooth_local_congruence k p hU c₁ j x hx (fun _ => rfl)
      (stalk_map_via_second_path c₁ c₂ x hx h).hom (stalk_map_via_first_path c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j) - (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j))
      blowup_stalk_hom_prop hβ (fun a => (parameter_bundle_sections a).symm) kernel_nonzero hj').1
      (stalk_ideal (iterate_ideal_sheaf_op k p I m) x) (stalk_ideal I x)
      (Submodule.sub_mem _ hM₂ hM₁) h_main_3
  have h21 : Ideal.map (stalk_map_via_second_path c₁ c₂ x hx h).hom (stalk_ideal I x)
      ≤ Ideal.map (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_ideal I x) := by
    have kernel_nonzero : ∀ i : Fin n, i ≠ j →
        (stalk_map_via_first_path c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i))
          = (stalk_map_via_second_path c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i)) := by
      intro i hi
      rw [← zmod_two_2 i hi, weighted_summable_submodule i, zmod_two_2 i hi]
    have hj' : (stalk_map_via_first_path c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
        + (stalk_map_via_first_path c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)
              - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
        = (stalk_map_via_second_path c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j)) := by
      rw [map_sub, ← weighted_summable_submodule j]
      ring
    have hβ : (stalk_map_via_first_path c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)
          - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
        ∈ IsLocalRing.maximalIdeal
            ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) :=
      stalk_map_preserves_maximal_ideal_ideal_sheaf_smooth_resolution (pullback_fst_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (smooth_local_congruence k p hU c₂ j x hx (fun _ => rfl)
      (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_map_via_second_path c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
      stalk_property hβ parameter_bundle_sections kernel_nonzero hj').1
      (stalk_ideal (iterate_ideal_sheaf_op k p I m) x) (stalk_ideal I x)
      (Submodule.sub_mem _ hM₁ hM₂) h_main_3
  have key : Ideal.map (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_ideal I x)
      = Ideal.map (stalk_map_via_second_path c₁ c₂ x hx h).hom (stalk_ideal I x) :=
    le_antisymm h12 h21
  rw [ideal_sheaf_comap_stalk_eq, ideal_sheaf_comap_stalk_eq,
    ideal_map_stalk_transport (pullback_fst_to_P c₁ c₂) I (point_in_pullback_fiber c₁ c₂ x hx h) x hfb,
    ideal_map_stalk_transport (pullback_snd_to_P c₁ c₂) I (point_in_pullback_fiber c₁ c₂ x hx h) x quadratic_form_bound_by_rank]
  exact key

private theorem spec_map_fromSpecStalk_compat {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem fromSpecStalk_composition_equality {X Y Z : Scheme.{u}} (h_morphism : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : h_morphism.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ h_morphism.stalkMap z)
    (existence_of_differentiable_determinant_function : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ h_morphism ≫ f = Z.fromSpecStalk z ≫ h_morphism ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have h_stalk_ideal_eq : f.stalkMap (h_morphism.base z) ≫ h_morphism.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (h_morphism.base z) ≫ h_morphism.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := existence_of_differentiable_determinant_function a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := spec_map_fromSpecStalk_compat (X := X) z hg.symm
    (f.stalkMap (h_morphism.base z) ≫ h_morphism.stalkMap z) (g.stalkMap (h_morphism.base z) ≫ h_morphism.stalkMap z) h_stalk_ideal_eq
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ h_morphism ≫ u
      = Spec.map (u.stalkMap (h_morphism.base z) ≫ h_morphism.stalkMap z)
        ≫ X.fromSpecStalk (u.base (h_morphism.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk h_morphism (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := h_morphism.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem subscheme_ideal_section_vanishes {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have existence_of_differentiable_determinant_function : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [existence_of_differentiable_determinant_function]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem comap_subscheme_stalk_vanishes {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (eval_at_point_derivation_wronskian_galois_invariance : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [stalk_map_commutes_with_germ f w x hf U hxU V hwV eval_at_point_derivation_wronskian_galois_invariance s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [stalk_map_commutes_with_germ (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V eval_at_point_derivation_wronskian_galois_invariance).hom s)]
  have h3 : (f.appLE U V eval_at_point_derivation_wronskian_galois_invariance).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ideal_elem_maps_to_comap_ideal M f ⟨U, hU⟩ ⟨V, hV⟩ eval_at_point_derivation_wronskian_galois_invariance hs
  rw [subscheme_ideal_section_vanishes (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem germ_map_equality_under_vanishing
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : tale_chart_data p U n) (j : Fin n)
    (hypothesis_name : ∀ i : Fin n, i ≠ j → c₁.mv_polynomial_var_image i = c₂.mv_polynomial_var_image i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂)]
    (h : residue_field_maps_agree c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((stalk_map_via_first_path c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j))) = 0)
    (hv₂ : ρ.hom ((stalk_map_via_first_path c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((stalk_map_via_first_path c₁ c₂ x hx h).hom a)
        = ρ.hom ((stalk_map_via_second_path c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨weighted_summable_submodule, parameter_bundle_sections, blowup_stalk_hom_prop⟩ := blowup_stalk_homomorphism_properties k p c₁ c₂ x hx h
  have stalk_property : ∀ a : ↥(X.presheaf.stalk x),
      (stalk_map_via_first_path c₁ c₂ x hx h).hom a - (stalk_map_via_second_path c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (blowup_stalk_hom_prop a)
    rwa [neg_sub] at hneg
  have hfb : (pullback_fst_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h) = x :=
    first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h
  have zmod_two_2 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image i) = (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i) :=
    fun i hi => congrArg _ (hypothesis_name i hi)
  let stalk_algebra : Algebra k ↥(X.presheaf.stalk x) := stalk_algebra_from_spec k p x
  have h_noetherian : IsNoetherianRing
      ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) := inferInstance
  let stalk_algebra_2 : Algebra ℚ ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((stalk_ring_hom_from_spec k (pullback_fst_to_P c₁ c₂ ≫ p) (point_in_pullback_fiber c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have kernel_nonzero : ∀ i : Fin n, i ≠ j →
      (stalk_map_via_first_path c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i))
        = (stalk_map_via_second_path c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image i)) := by
    intro i hi
    rw [← zmod_two_2 i hi, weighted_summable_submodule i, zmod_two_2 i hi]
  have hj' : (stalk_map_via_first_path c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
      + (stalk_map_via_first_path c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)
            - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
      = (stalk_map_via_second_path c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j)) := by
    rw [map_sub, ← weighted_summable_submodule j]
    ring
  have hβ : (stalk_map_via_first_path c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)
        - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
      ∈ IsLocalRing.maximalIdeal
          ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ x hx h)) :=
    stalk_map_preserves_maximal_ideal_ideal_sheaf_smooth_resolution (pullback_fst_to_P c₁ c₂) (point_in_pullback_fiber c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have h_b_in_ideal : (stalk_map_via_first_path c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j)
        - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (smooth_local_congruence k p hU c₂ j x hx (fun _ => rfl)
    (stalk_map_via_first_path c₁ c₂ x hx h).hom (stalk_map_via_second_path c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) - (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j))
    stalk_property hβ parameter_bundle_sections kernel_nonzero hj').2 (RingHom.ker ρ.hom) h_b_in_ideal
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem subscheme_composition_equality
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (ideal_sheaf_data_6 : ideal_sheaf_convergence_condition k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : tale_chart_data p U n) (j : Fin n)
    (hypothesis_name : ∀ i : Fin n, i ≠ j → c₁.mv_polynomial_var_image i = c₂.mv_polynomial_var_image i)
    (x : X) (hx : x ∈ U)
    (h_mem_witness_2 : c₁.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
    (h_submodule_mem : c₂.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (h_in_support_7 : x ∈ (iterate_ideal_sheaf_op k p I m).support)
    [IsLocallyNoetherian (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂)]
    [IsLocallyNoetherian ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subscheme]
    (h : residue_field_maps_agree c₁ c₂ x hx)
    (z : ↥(((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subscheme))
    (hz : ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι.base z =
      point_in_pullback_fiber c₁ c₂ x hx h) :
    (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫
          pullback_fst_to_P c₁ c₂ =
      (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫
          pullback_snd_to_P c₁ c₂ := by
  classical
  obtain ⟨V₀, h_v_zero_exists, v_bound⟩ :=
    AlgebraicGeometry.Scheme.exists_affine_open_containing_point_basic (point_in_pullback_fiber c₁ c₂ x hx h)
  have h_w_in_open : point_in_pullback_fiber c₁ c₂ x hx h ∈ (pullback_fst_to_P c₁ c₂) ⁻¹ᵁ U := by
    show (pullback_fst_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h) ∈ U
    rw [first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, h_div_le_self_2, hwt⟩ := v_bound.exists_basicOpen_le
    (V := (V₀ ⊓ ((pullback_fst_to_P c₁ c₂) ⁻¹ᵁ U) : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).Opens))
    ⟨point_in_pullback_fiber c₁ c₂ x hx h, ⟨h_v_zero_exists, h_w_in_open⟩⟩ h_v_zero_exists
  have h_affine_open_4 : IsAffineOpen ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen t) := v_bound.basicOpen t
  have h_approx_bound_11 : ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen t) ≤ (pullback_fst_to_P c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (h_div_le_self_2 hy).2
  refine fromSpecStalk_composition_equality
    ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι
    (pullback_fst_to_P c₁ c₂) (pullback_snd_to_P c₁ c₂) z (point_in_pullback_fiber c₁ c₂ x hx h) hz x
    (first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h) (second_map_base_sends_pullback_point_to_p c₁ c₂ x hx h)
    (stalk_map_via_first_path c₁ c₂ x hx h) (stalk_map_via_second_path c₁ c₂ x hx h)
    (stalk_map_first_path_unfold c₁ c₂ x hx h) (stalk_map_second_path_unfold c₁ c₂ x hx h) _ rfl ?_
  refine germ_map_equality_under_vanishing k p hU c₁ c₂ j hypothesis_name x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact comap_subscheme_stalk_vanishes (pullback_fst_to_P c₁ c₂) (iterate_ideal_sheaf_op k p I m) z
      (point_in_pullback_fiber c₁ c₂ x hx h) hz x (first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h) U hU hx
      ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen t) h_affine_open_4 hwt h_approx_bound_11 (c₁.mv_polynomial_var_image j) h_mem_witness_2
  · exact comap_subscheme_stalk_vanishes (pullback_fst_to_P c₁ c₂) (iterate_ideal_sheaf_op k p I m) z
      (point_in_pullback_fiber c₁ c₂ x hx h) hz x (first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h) U hU hx
      ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen t) h_affine_open_4 hwt h_approx_bound_11 (c₂.mv_polynomial_var_image j) h_submodule_mem

private theorem closed_immersion_open_preimage_surjective {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, h_intro_20⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext h_intro_20⟩

private theorem morphism_agreement_on_smaller_open {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem local_agreement_with_ideal_comap
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : ideal_sheaf_convergence_condition k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : tale_chart_data p U n) (j : Fin n)
    (hypothesis_name : ∀ i : Fin n, i ≠ j → c₁.mv_polynomial_var_image i = c₂.mv_polynomial_var_image i)
    (x : X) (hx : x ∈ U)
    (h_mem_witness_2 : c₁.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
    (h_submodule_mem : c₂.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.mv_polynomial_var_image j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (iterate_ideal_sheaf_op k p I m).support)
    [IsLocallyNoetherian (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂)]
    [IsLocallyNoetherian ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subscheme] :
    ∃ h : residue_field_maps_agree c₁ c₂ x hx,
      ∃ W : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).Opens, point_in_pullback_fiber c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂), y ∈ W →
            stalk_ideal (I.comap (pullback_fst_to_P c₁ c₂)) y =
              stalk_ideal (I.comap (pullback_snd_to_P c₁ c₂)) y) ∧
        ideal_sheaf_data_restrict (I.comap (pullback_fst_to_P c₁ c₂)) W =
          ideal_sheaf_data_restrict (I.comap (pullback_snd_to_P c₁ c₂)) W ∧
        ((((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫
                pullback_fst_to_P c₁ c₂ =
            (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫
                pullback_snd_to_P c₁ c₂) ∧
        ((c₁.pullback_ideal {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.pullback_ideal {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.pullback_ideal S = c₂.pullback_ideal S := by
  classical
  have h_log_height_bound_14 : residue_field_maps_agree c₁ c₂ x hx :=
    germ_agrees_on_maximal_ideal c₁ c₂ j x hx hypothesis_name hg₁ hg₂
  have hst : stalk_ideal (I.comap (pullback_fst_to_P c₁ c₂)) (point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14) =
      stalk_ideal (I.comap (pullback_snd_to_P c₁ c₂)) (point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14) :=
    comap_ideal_equality_at_blowup_point k p I hm hinv hU c₁ c₂ j hypothesis_name x hx h_mem_witness_2 h_submodule_mem hg₁ hg₂
      h_log_height_bound_14
  obtain ⟨W₁, w_one_witness, hW₁⟩ :=
    ideal_sheaf_local_agreement (I.comap (pullback_fst_to_P c₁ c₂)) (I.comap (pullback_snd_to_P c₁ c₂))
      (point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14) hst
  have support_subset_insert : point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14 ∈
      ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).support := by
    have hz : (pullback_fst_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14) ∈
        (iterate_ideal_sheaf_op k p I m).support := by
      rw [first_map_base_sends_pullback_point_to_p c₁ c₂ x hx h_log_height_bound_14]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14 ∈
      Set.range (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact support_subset_insert
  obtain ⟨z, hz⟩ := hrange
  have centralizer_adjoin_approx := subscheme_composition_equality k p I hm hinv hU c₁ c₂ j hypothesis_name x hx
    h_mem_witness_2 h_submodule_mem hg₁ hg₂ hsupp h_log_height_bound_14 z hz
  obtain ⟨W', h_w_prime, hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫ pullback_fst_to_P c₁ c₂)
      (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫ pullback_snd_to_P c₁ c₂)
      centralizer_adjoin_approx
  obtain ⟨V, hV⟩ :=
    closed_immersion_open_preimage_surjective ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι W'
  have h_v : point_in_pullback_fiber c₁ c₂ x hx h_log_height_bound_14 ∈ V := by
    have h1 : z ∈ ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact h_w_prime
    have h2 : ((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have h_stalk_ideal_eq : ∀ y : ↥(pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂), y ∈ W₁ ⊓ V →
      stalk_ideal (I.comap (pullback_fst_to_P c₁ c₂)) y =
        stalk_ideal (I.comap (pullback_snd_to_P c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((iterate_ideal_sheaf_op k p I m).comap (pullback_fst_to_P c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨h_log_height_bound_14, W₁ ⊓ V, ⟨w_one_witness, h_v⟩, h_stalk_ideal_eq,
    ideal_sheaf_data_eq_of_stalk_eq_on_open _ _ (W₁ ⊓ V) h_stalk_ideal_eq,
    morphism_agreement_on_smaller_open hle hW',
    comap_sections_agree_via_pullback c₁ c₂ {j},
    fun S hS => section_agreement_on_finset hU c₁ c₂ S (by
      intro i hi
      refine hypothesis_name i ?_
      rintro rfl
      exact hS hi)⟩

end ideal_sheaf_smooth_resolution
