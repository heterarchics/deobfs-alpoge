import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_iso_eq_ker_of_subscheme {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    I.comap f = (I.subschemeι ≫ inv f).ker := by
  have : IsIso (Limits.pullback.snd f I.subschemeι) :=
    (IsPullback.of_hasPullback f I.subschemeι).flip.isIso_fst_of_isIso
  have hw : Limits.pullback.fst f I.subschemeι
      = Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ inv f := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  unfold AlgebraicGeometry.Scheme.IdealSheafData.comap
  rw [hw, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem eq_comap_inv_iso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    pushforward_ideal f J = J.comap (inv f) := by
  rw [pushforward_ideal_unfold, comap_iso_eq_ker_of_subscheme (inv f) J, IsIso.inv_inv]

theorem comap_iso_roundtrip_ideal_sheaf_smooth_resolution_2 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    pushforward_ideal f (I.comap f) = I := by
  rw [eq_comap_inv_iso, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem comap_ker_closed_immersion_id {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (pushforward_ideal f J).comap f = J := by
  rw [eq_comap_inv_iso, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.hom_inv_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem ker_compose_eq {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = pushforward_ideal w g.ker := by
  rw [pushforward_ideal_unfold, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.Hom.ker_comp, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

private theorem comap_iso_subscheme_iso {A B : Scheme.{u}} (w : A ⟶ B) [IsIso w]
    (I : B.IdealSheafData) :
    ∃ θ : (I.comap w).subscheme ≅ I.subscheme,
      θ.hom ≫ I.subschemeι = (I.comap w).subschemeι ≫ w := by
  have e1 : ((I.comap w).subschemeι ≫ w).ker = I := by
    rw [ker_compose_eq, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      comap_iso_roundtrip_ideal_sheaf_smooth_resolution_2]
  have e2 : (I.subschemeι ≫ inv w).ker = I.comap w := by
    rw [ker_compose_eq, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      eq_comap_inv_iso, IsIso.inv_inv]
  have h1 : I.subschemeι.ker ≤ ((I.comap w).subschemeι ≫ w).ker :=
    le_of_eq (by rw [e1, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  have h2 : (I.comap w).subschemeι.ker ≤ (I.subschemeι ≫ inv w).ker :=
    le_of_eq (by rw [e2, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨⟨IsClosedImmersion.lift I.subschemeι ((I.comap w).subschemeι ≫ w) h1,
    IsClosedImmersion.lift (I.comap w).subschemeι (I.subschemeι ≫ inv w) h2, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (I.comap w).subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  · exact IsClosedImmersion.lift_fac ..

theorem compose_comap_iso {A B C : Scheme.{u}} (w : A ⟶ B) [IsIso w] (g : B ⟶ C)
    (I : B.IdealSheafData) :
    pushforward_ideal (w ≫ g) (I.comap w) = pushforward_ideal g I := by
  obtain ⟨θ, hθ⟩ := comap_iso_subscheme_iso w I
  rw [pushforward_ideal_unfold (w ≫ g) (I.comap w), pushforward_ideal_unfold g I, ← Category.assoc, ← hθ,
    Category.assoc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

private theorem comap_support_compl_eq_opens_map {A B : Scheme.{u}} (v : A ⟶ B) (I : B.IdealSheafData) :
    (I.comap v).support.compl = (TopologicalSpace.Opens.map v.base).obj I.support.compl := by
  ext x
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem opens_map_compose {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) :
    (TopologicalSpace.Opens.map (f ≫ g).base).obj U
      = (TopologicalSpace.Opens.map f.base).obj ((TopologicalSpace.Opens.map g.base).obj U) := by
  ext x
  simp

private theorem opens_map_identity {B : Scheme.{u}} (W : B.Opens) :
    (TopologicalSpace.Opens.map (𝟙 B : B ⟶ B).base).obj W = W := by
  ext x
  exact Iff.rfl

private theorem iso_induced_open_iso {A B : Scheme.{u}} (θ : A ≅ B) (V' : A.Opens) (V : B.Opens)
    (submodule_setup : V' = (TopologicalSpace.Opens.map θ.hom.base).obj V) :
    ∃ c : (↑V' : Scheme.{u}) ≅ (↑V : Scheme.{u}), c.hom ≫ V.ι = V'.ι ≫ θ.hom := by
  have hcomp : (TopologicalSpace.Opens.map θ.inv.base).obj V'
      = (TopologicalSpace.Opens.map (θ.inv ≫ θ.hom).base).obj V := by
    rw [submodule_setup, opens_map_compose]
  have hle : V ≤ (TopologicalSpace.Opens.map θ.inv.base).obj V' :=
    le_of_eq (by rw [hcomp, Iso.inv_hom_id, opens_map_identity])
  refine ⟨⟨Scheme.Hom.resLE θ.hom V V' (le_of_eq submodule_setup),
    Scheme.Hom.resLE θ.inv V' V hle, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono V'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · exact Scheme.Hom.resLE_comp_ι ..

private theorem ker_eq_under_iso {P Q T : Scheme.{u}} (c : Q ≅ P) (h₁ : P ⟶ T) (h₂ : Q ⟶ T)
    (hc : c.hom ≫ h₁ = h₂) : h₁.ker = h₂.ker := by
  rw [← hc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem ideal_sheaf_data_iso_compat {X X₁ Y Y₁ : Scheme.{u}}
    (φ : X₁ ⟶ X) (ψ : Y₁ ⟶ Y) (u : X ⟶ Y) (u₁ : X₁ ⟶ Y₁) [IsIso u] [IsIso u₁]
    (hsq : u₁ ≫ ψ = φ ≫ u) (Z D : X.IdealSheafData) :
    pushforward_ideal u₁ (ideal_sheaf_data_ker_of_morphism φ Z D)
      = ideal_sheaf_data_ker_of_morphism ψ (pushforward_ideal u Z) (pushforward_ideal u D) := by
  have hψ : ψ = inv u₁ ≫ φ ≫ u := by
    rw [← hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hmaps : ψ ≫ inv u = inv u₁ ≫ φ := by
    rw [hψ, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have homogeneous_component_mul_of_homogeneous : ∀ I : X.IdealSheafData,
      (pushforward_ideal u I).comap ψ = (I.comap φ).comap (inv u₁) := by
    intro I
    rw [eq_comap_inv_iso,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hmaps]
  obtain ⟨θ, hθ⟩ := comap_iso_subscheme_iso (inv u₁) (D.comap φ)
  have submodule_setup : (TopologicalSpace.Opens.map ((D.comap φ).comap (inv u₁)).subschemeι.base).obj
        ((Z.comap φ).comap (inv u₁)).support.compl
      = (TopologicalSpace.Opens.map θ.hom.base).obj
        ((TopologicalSpace.Opens.map (D.comap φ).subschemeι.base).obj
          (Z.comap φ).support.compl) := by
    rw [comap_support_compl_eq_opens_map, ← opens_map_compose, ← opens_map_compose, hθ]
  obtain ⟨c, hc⟩ := iso_induced_open_iso θ _ _ submodule_setup
  rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq,
    ideal_sheaf_data_complement_support_morphism_eq, ideal_sheaf_data_complement_support_eq, ideal_sheaf_data_complement_support_eq,
    homogeneous_component_mul_of_homogeneous Z, homogeneous_component_mul_of_homogeneous D, ← ker_compose_eq]
  refine ker_eq_under_iso c _ _ ?_
  simp only [Category.assoc]
  rw [← Category.assoc c.hom, hc, Category.assoc, reassoc_of% hθ]
  simp

namespace filtration_descends_along_closed_immersion

theorem lift_equiv_trans {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {existence_of_special_jets : blowup_sequence S} {B B' : blowup_sequence X}
    (h : filtration_descends_along_closed_immersion j existence_of_special_jets B) (he : B.filtration_isomorphic B') :
    filtration_descends_along_closed_immersion j existence_of_special_jets B' := by
  obtain ⟨hlen, σ, hci, h0, reduce_polynomial_identity_to_S, commute_bound, existence_of_differentiable_determinant_function⟩ := h
  obtain ⟨h_drop_len, e, he0, h_factor_2, h_last_obtain_2⟩ := he
  have h_index_bound_8 : ∀ (i : ℕ) (hp : i + 1 ≤ B.length) (hq : i ≤ B.length),
      (e (i + 1) hp).hom ≫ B'.blowup_sequence_step i = B.blowup_sequence_step i ≫ (e i hq).hom :=
    fun i hp _ => h_factor_2 i hp
  have h_forall_i_lt_b : ∀ (i : ℕ) (hp : i < B.length) (hq : i ≤ B.length),
      (B'.center i).comap (e i hq).hom = B.center i := fun i hp _ => h_last_obtain_2 i hp
  refine ⟨by omega, fun i hi => σ i hi ≫ (e i (by omega)).hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hci i hi
    infer_instance
  · have hgoal : (σ 0 (Nat.zero_le _) ≫ (e 0 (Nat.zero_le _)).hom) ≫ B'.isoZero.hom
        = existence_of_special_jets.isoZero.hom ≫ j := by
      rw [Category.assoc, he0, h0]
    exact hgoal
  · intro i hi
    have teichmuller_le_b : i < B.length := by omega
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) teichmuller_le_b).hom) ≫ B'.blowup_sequence_step i
        = existence_of_special_jets.blowup_sequence_step i ≫ (σ i hi.le ≫ (e i teichmuller_le_b.le).hom) := by
      rw [Category.assoc, h_index_bound_8 i teichmuller_le_b teichmuller_le_b.le, ← Category.assoc, reduce_polynomial_identity_to_S i hi, Category.assoc]
    exact hgoal
  · intro i hi
    have teichmuller_le_b : i < B.length := by omega
    have hgoal : pushforward_ideal (σ i hi.le ≫ (e i teichmuller_le_b.le).hom) (existence_of_special_jets.center i) = B'.center i := by
      rw [pushforward_ideal_composition, ← commute_bound i hi, ← h_forall_i_lt_b i teichmuller_le_b teichmuller_le_b.le,
        comap_iso_roundtrip_ideal_sheaf_smooth_resolution_2]
    exact hgoal.symm
  · intro i hi
    have teichmuller_le_b : i < B.length := by omega
    have center_eq_comap_3 : pushforward_ideal (e i teichmuller_le_b.le).hom (B.center i) = B'.center i := by
      rw [← h_forall_i_lt_b i teichmuller_le_b teichmuller_le_b.le, comap_iso_roundtrip_ideal_sheaf_smooth_resolution_2]
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) teichmuller_le_b).hom).ker
        = ideal_sheaf_data_ker_of_morphism (B'.blowup_sequence_step i) (B'.center i)
            ((σ i hi.le ≫ (e i teichmuller_le_b.le).hom).ker) := by
      rw [ker_compose_eq, existence_of_differentiable_determinant_function i hi,
        ideal_sheaf_data_iso_compat (B.blowup_sequence_step i) (B'.blowup_sequence_step i)
          (e i teichmuller_le_b.le).hom (e (i + 1) teichmuller_le_b).hom (h_index_bound_8 i teichmuller_le_b teichmuller_le_b.le) (B.center i)
          ((σ i hi.le).ker),
        center_eq_comap_3, ker_compose_eq]
    exact hgoal

theorem admissible_composed_with_iso {S' S X : Scheme.{u}} (e : S' ⟶ S) [IsIso e]
    (j : S ⟶ X) [IsClosedImmersion j] (j' : S' ⟶ X) [IsClosedImmersion j']
    (hj : j' = e ≫ j)
    {h_blowup_seq_2 : blowup_sequence S'} {existence_of_special_jets : blowup_sequence S} {B : blowup_sequence X}
    (hpb : morphism_respects_complexes e h_blowup_seq_2 existence_of_special_jets) (h : filtration_descends_along_closed_immersion j existence_of_special_jets B) :
    filtration_descends_along_closed_immersion j' h_blowup_seq_2 B := by
  obtain ⟨h_drop_len, τ, g_nonzero_tau, h_tau_bound, h_pb_last⟩ := hpb
  obtain ⟨hlen, σ, hci, h0, reduce_polynomial_identity_to_S, commute_bound, existence_of_differentiable_determinant_function⟩ := h
  have tau_nonneg : ∀ hp : (0 : ℕ) ≤ h_blowup_seq_2.length,
      τ 0 hp ≫ existence_of_special_jets.isoZero.hom = h_blowup_seq_2.isoZero.hom ≫ e := fun _ => g_nonzero_tau
  have hiso : ∀ (i : ℕ) (hi : i ≤ h_blowup_seq_2.length), IsIso (τ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have z_decomposition : τ 0 hi = h_blowup_seq_2.isoZero.hom ≫ e ≫ existence_of_special_jets.isoZero.inv := by
          rw [← Category.assoc, ← tau_nonneg hi]
          simp
        rw [z_decomposition]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < h_blowup_seq_2.length := by omega
        have := ih (by omega)
        exact (h_tau_bound n hn).isIso_fst_of_isIso
  refine ⟨by omega, fun i hi => τ i hi ≫ σ i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    have := hci i (by omega)
    infer_instance
  · have hgoal : (τ 0 (Nat.zero_le _) ≫ σ 0 (Nat.zero_le _)) ≫ B.isoZero.hom
        = h_blowup_seq_2.isoZero.hom ≫ j' := by
      rw [hj, Category.assoc, h0, ← Category.assoc, g_nonzero_tau, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < existence_of_special_jets.length := by omega
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS) ≫ B.blowup_sequence_step i
        = h_blowup_seq_2.blowup_sequence_step i ≫ (τ i hi.le ≫ σ i hiS.le) := by
      rw [Category.assoc, reduce_polynomial_identity_to_S i hiS, ← Category.assoc, (h_tau_bound i hi).w, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < existence_of_special_jets.length := by omega
    have := hiso i hi.le
    have hgoal : pushforward_ideal (τ i hi.le ≫ σ i hiS.le) (h_blowup_seq_2.center i) = B.center i := by
      rw [h_pb_last i hi, commute_bound i hiS]
      exact compose_comap_iso (τ i hi.le) (σ i hiS.le) (existence_of_special_jets.center i)
    exact hgoal.symm
  · intro i hi
    have hiS : i < existence_of_special_jets.length := by omega
    have := hiso (i + 1) hi
    have := hiso i hi.le
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS).ker
        = ideal_sheaf_data_ker_of_morphism (B.blowup_sequence_step i) (B.center i) ((τ i hi.le ≫ σ i hiS.le).ker) := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso,
        AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]
      exact existence_of_differentiable_determinant_function i hiS
    exact hgoal

theorem cohen_macaulay_zero_length {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (existence_of_special_jets : blowup_sequence S) (B : blowup_sequence X)
    (hS : existence_of_special_jets.length = 0) (hX : B.length = 0) :
    filtration_descends_along_closed_immersion j existence_of_special_jets B := by
  have key : ∀ i : ℕ, i ≤ existence_of_special_jets.length → i = 0 := fun i hi => by omega
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg existence_of_special_jets.blowup_sequence_term (key i hi)) ≫ existence_of_special_jets.isoZero.hom ≫ j ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.blowup_sequence_term (key i hi).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem cohen_macaulay_closed_immersion_eq_target {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {existence_of_special_jets : blowup_sequence S} {B B' : blowup_sequence X}
    (he : B.filtration_isomorphic B') (h : filtration_descends_along_closed_immersion j existence_of_special_jets B) :
    filtration_descends_along_closed_immersion j existence_of_special_jets B' :=
  lift_equiv_trans j h he

end filtration_descends_along_closed_immersion

end ideal_sheaf_smooth_resolution
