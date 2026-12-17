import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.comap_iso_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem bottom_ideal_comap_subscheme_is_iso {X X' : Scheme.{u}} (π : X' ⟶ X) :
    IsIso ((⊥ : X.IdealSheafData).comap π).subschemeι := by
  rw [show (⊥ : X.IdealSheafData).comap π = ⊥ from by simp]
  infer_instance

theorem iso_preimage_ker_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : Y.Opens) :
    ((f ⁻¹ᵁ U).ι ≫ f).ker = U.ι.ker := by
  have : IsIso (AlgebraicGeometry.morphismRestrict f U) := inferInstance
  rw [← (isPullback_morphismRestrict f U).w]
  exact Scheme.Hom.ker_comp_of_isIso ..

theorem section_vanishing_locally_implies_zero {X : Scheme.{u}} (U : X.Opens)
    (s : X.presheaf.obj (op U))
    (h : ∀ x ∈ U, ∃ V : X.Opens, ∃ hV : V ≤ U, x ∈ V ∧
      X.presheaf.map (homOfLE hV).op s = 0) :
    s = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf U
  intro x hx
  obtain ⟨V, hV, hxV, hs⟩ := h x hx
  have h1 : X.presheaf.germ V x hxV (X.presheaf.map (homOfLE hV).op s)
      = X.presheaf.germ U x hx s := X.presheaf.germ_res_apply (homOfLE hV) x hxV s
  rw [hs, map_zero] at h1
  show X.presheaf.germ U x hx s = X.presheaf.germ U x hx 0
  rw [map_zero]
  exact h1.symm

private theorem presheaf_map_composition_le {X : Scheme.{u}} {V V' V'' : X.Opens} (h1 : V' ≤ V) (h2 : V'' ≤ V')
    (s : Γ(X, V)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op s)
      = X.presheaf.map (homOfLE (h2.trans h1)).op s := by
  have hcomp : X.presheaf.map (homOfLE h1).op ≫ X.presheaf.map (homOfLE h2).op
      = X.presheaf.map (homOfLE (h2.trans h1)).op := by
    rw [← Functor.map_comp]
    rfl
  exact congrArg (fun φ : Γ(X, V) ⟶ Γ(X, V'') => (ConcreteCategory.hom φ) s) hcomp

private theorem section_zero_via_covering {X : Scheme.{u}} (W V V' : X.Opens) (s : Γ(X, V))
    (hs : (W.ι.app V).hom s = 0) (h1 : V' ≤ V) (h2 : ∀ y : ↥X, y ∈ V' → y ∈ W) :
    X.presheaf.map (homOfLE h1).op s = 0 := by
  have hT : W.ι ''ᵁ W.ι ⁻¹ᵁ V ≤ V := by
    rintro y ⟨z, hz, rfl⟩
    exact hz
  have hle : V' ≤ W.ι ''ᵁ W.ι ⁻¹ᵁ V := by
    intro y hy
    exact ⟨⟨y, h2 y hy⟩, h1 hy, rfl⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : X.presheaf.map (homOfLE hT).op s = 0 := by
    rw [Scheme.Opens.ι_app] at hs
    exact hs
  rw [← presheaf_map_composition_le hT hle s, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

private theorem algebra_map_basic_open_eq_presheaf_map {X : Scheme.{u}} {U : X.Opens} (f : Γ(X, U)) (t : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(X, X.basicOpen f) t
      = X.presheaf.map (homOfLE (X.basicOpen_le f)).op t := rfl

private theorem basic_open_avoids_ideal_support {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (f : Γ(X, U.1)) (hf : f ∈ I.ideal U) (y : ↥X) (hy : y ∈ X.basicOpen f) :
    y ∉ I.support := by
  intro hmem
  have h1 : y ∈ I.supportSet := hmem
  rw [Scheme.IdealSheafData.mem_supportSet_iff] at h1
  have h2 := h1 U
  rw [Scheme.mem_zeroLocus_iff] at h2
  exact h2 f hf hy

private theorem section_zero_via_nonzero_divisor_cover {X : Scheme.{u}} (W V U₀ : X.Opens)
    (hU₀ : IsAffineOpen U₀)
    (s : Γ(X, V)) (hs : (W.ι.app V).hom s = 0)
    (f : Γ(X, U₀)) (hf : f ∈ nonZeroDivisors Γ(X, U₀))
    (h_sign_zmod2 : ∀ y : ↥X, y ∈ X.basicOpen f → y ∈ W)
    (b : Γ(X, U₀)) (le_valuation_subring : X.basicOpen b ≤ V) :
    X.presheaf.map (homOfLE le_valuation_subring).op s = 0 := by
  have h_is_affine : IsAffineOpen (X.basicOpen b) := hU₀.basicOpen b
  have := hU₀.isLocalization_basicOpen b
  have h_aux_bound_2 : X.basicOpen b ≤ U₀ := X.basicOpen_le b
  have term_cwagak : X.presheaf.map (homOfLE h_aux_bound_2).op f ∈ nonZeroDivisors Γ(X, X.basicOpen b) := by
    have hq : X.presheaf.map (homOfLE h_aux_bound_2).op f
        = algebraMap Γ(X, U₀) Γ(X, X.basicOpen b) f := rfl
    rw [hq]
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers b) Γ(X, X.basicOpen b) hf
  have hbg : X.basicOpen (X.presheaf.map (homOfLE h_aux_bound_2).op f)
      = X.basicOpen b ⊓ X.basicOpen f := by
    rw [Scheme.basicOpen_res]
  have hgV : X.basicOpen (X.presheaf.map (homOfLE h_aux_bound_2).op f) ≤ V :=
    (X.basicOpen_le _).trans le_valuation_subring
  have hres : X.presheaf.map (homOfLE hgV).op s = 0 := by
    refine section_zero_via_covering W V _ s hs hgV ?_
    intro y hy
    rw [hbg] at hy
    exact h_sign_zmod2 y hy.2
  have := h_is_affine.isLocalization_basicOpen (X.presheaf.map (homOfLE h_aux_bound_2).op f)
  have h_residue_eq : algebraMap Γ(X, X.basicOpen b)
      Γ(X, X.basicOpen (X.presheaf.map (homOfLE h_aux_bound_2).op f))
      (X.presheaf.map (homOfLE le_valuation_subring).op s) = 0 := by
    rw [algebra_map_basic_open_eq_presheaf_map, presheaf_map_composition_le]
    exact hres
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (X.presheaf.map (homOfLE h_aux_bound_2).op f))
    Γ(X, X.basicOpen (X.presheaf.map (homOfLE h_aux_bound_2).op f))
    (X.presheaf.map (homOfLE le_valuation_subring).op s)).mp h_residue_eq
  obtain ⟨n, hn⟩ := m.2
  have hmem : (m : Γ(X, X.basicOpen b)) ∈ nonZeroDivisors Γ(X, X.basicOpen b) := by
    rw [← hn]
    exact pow_mem term_cwagak n
  refine (mem_nonZeroDivisors_iff.mp hmem).1 (X.presheaf.map (homOfLE le_valuation_subring).op s) ?_
  exact hm

theorem locally_principal_ideal.support_compl_inclusion_ker_is_bot {X : Scheme.{u}} {I : X.IdealSheafData}
    (h : locally_principal_ideal I) :
    (Scheme.Opens.ι (X := X) I.support.compl).ker = ⊥ := by
  refine le_antisymm (fun U => ?_) bot_le
  intro s hs
  have hs' : s ∈ RingHom.ker ((Scheme.Opens.ι (X := X) I.support.compl).app U.1).hom :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U hs
  rw [show (⊥ : X.IdealSheafData).ideal U = ⊥ from by simp, Ideal.mem_bot]
  refine section_vanishing_locally_implies_zero U.1 s ?_
  intro x hx
  obtain ⟨U₀, f, h_neighborhood_2, h_exists_27, hIf⟩ := h x
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter U.2 U₀.2 x ⟨hx, h_neighborhood_2⟩
  have le_valuation_subring : X.basicOpen b ≤ U.1 := hab ▸ X.basicOpen_le a
  refine ⟨X.basicOpen b, le_valuation_subring, hab ▸ hxa, ?_⟩
  refine section_zero_via_nonzero_divisor_cover I.support.compl U.1 U₀.1 U₀.2 s
    (RingHom.mem_ker.mp hs') f h_exists_27 ?_ b le_valuation_subring
  intro y hy
  show y ∉ I.support
  refine basic_open_avoids_ideal_support I U₀ f ?_ y hy
  rw [hIf]
  exact Ideal.mem_span_singleton_self f

theorem comap_bottom_ideal_is_bottom {X X' : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : normalized_blowup π I) :
    ideal_sheaf_data_ker_of_morphism π I (⊥ : X.IdealSheafData) = (⊥ : X'.IdealSheafData) := by
  have := bottom_ideal_comap_subscheme_is_iso π
  rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq, ideal_sheaf_data_complement_support_eq]
  exact (iso_preimage_ker_eq _ _).trans h.1.support_compl_inclusion_ker_is_bot

theorem filtration_descends_along_closed_immersion.iso_closed_immersion_implies_condition {X' X : Scheme.{u}} (φ : X' ⟶ X)
    [IsIso φ] [IsClosedImmersion φ] {B' : blowup_sequence X'} {B : blowup_sequence X}
    (h : morphism_respects_complexes φ B' B) : filtration_descends_along_closed_immersion φ B' B := by
  obtain ⟨hlen, σ, h_sigma_exists_2, hsq, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ B'.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hz : σ 0 hi = B'.isoZero.hom ≫ φ ≫ B.isoZero.inv := by
          rw [← Category.assoc, ← h_sigma_exists_2]
          simp
        rw [hz]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < B'.length := hi
        have := ih hn.le
        exact (hsq n hn).isIso_fst_of_isIso
  refine ⟨hlen, σ, ?_, h_sigma_exists_2, fun i hi => (hsq i hi).w, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    infer_instance
  · intro i hi
    have := hiso i hi.le
    rw [hc i hi, comap_iso_roundtrip_ideal_sheaf_smooth_resolution_2]
  · intro i hi
    have hi' : i < B.length := hlen ▸ hi
    have := hiso i hi.le
    have := hiso (i + 1) hi
    rw [Scheme.Hom.ker_eq_bot_of_isIso, Scheme.Hom.ker_eq_bot_of_isIso,
      comap_bottom_ideal_is_bottom (B.cosimplicial_object_succ_center_commutative i hi')]

end ideal_sheaf_smooth_resolution
