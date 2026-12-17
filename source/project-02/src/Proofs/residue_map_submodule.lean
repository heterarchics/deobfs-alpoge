import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace residue_map_fin_fun

variable {O : Type} [CommRing O] [IsLocalRing O] {N : ℕ}

abbrev subgroup_map (N : ℕ) : (Fin N → O) →+* (Fin N → IsLocalRing.ResidueField O) :=
  (IsLocalRing.residue O).compLeft (Fin N)

lemma valuation_smul_module (a : O) (v : Fin N → O) :
    subgroup_map N (a • v) = IsLocalRing.residue O a • subgroup_map N v := by
  funext i
  change IsLocalRing.residue O (a * v i) = IsLocalRing.residue O a * IsLocalRing.residue O (v i)
  exact map_mul _ _ _

lemma residue_map_fin_fun_surjective (x : Fin N → IsLocalRing.ResidueField O) : ∃ v : Fin N → O, subgroup_map N v = x :=
  ⟨fun i => (IsLocalRing.residue_surjective (x i)).choose,
    funext fun i => (IsLocalRing.residue_surjective (x i)).choose_spec⟩

def mapped_sub (Λ : Submodule O (Fin N → O)) :
    Submodule (IsLocalRing.ResidueField O) (Fin N → IsLocalRing.ResidueField O) where
  carrier := {x | ∃ l ∈ Λ, subgroup_map N l = x}
  add_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨l + m, Λ.add_mem hl hm, map_add _ _ _⟩
  zero_mem' := ⟨0, Λ.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨l, hl, rfl⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨a • l, Λ.smul_mem a hl, valuation_smul_module a l⟩

lemma mem_reduction_map_iff (Λ : Submodule O (Fin N → O)) (x : Fin N → IsLocalRing.ResidueField O) :
    x ∈ mapped_sub Λ ↔ ∃ l ∈ Λ, subgroup_map N l = x := Iff.rfl

lemma reduction_quotient_finrank_bound (ν : ℕ) (Λ : Submodule O (Fin N → O))
    (hΛ : ∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧
      ∑ k, a k • h k ∈ Λ) :
    finrank (IsLocalRing.ResidueField O)
      ((Fin N → IsLocalRing.ResidueField O) ⧸ mapped_sub Λ) ≤ ν := by
  by_contra hlt
  rw [not_le] at hlt
  let b := Module.finBasis (IsLocalRing.ResidueField O)
    ((Fin N → IsLocalRing.ResidueField O) ⧸ mapped_sub Λ)
  let g := fun k : Fin (ν + 1) => b (Fin.castLE hlt k)
  have hg : LinearIndependent (IsLocalRing.ResidueField O) g :=
    b.linearIndependent.comp _ (Fin.castLE_injective hlt)
  choose y hy using fun k => Submodule.Quotient.mk_surjective (mapped_sub Λ) (g k)
  choose h hh using fun k => residue_map_fin_fun_surjective (O := O) (y k)
  obtain ⟨a, ⟨k, hk⟩, hmem⟩ := hΛ h
  have hm : subgroup_map N (∑ k, a k • h k) ∈ mapped_sub Λ := ⟨_, hmem, rfl⟩
  have hm' : (mapped_sub Λ).mkQ (subgroup_map N (∑ k, a k • h k)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hm
  simp only [map_sum, valuation_smul_module, hh, map_smul, Submodule.mkQ_apply, hy] at hm'
  have h0 := Fintype.linearIndependent_iff.1 hg _ hm' k
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  exact (IsLocalRing.mem_maximalIdeal _).1 h0 hk

lemma h_vanishes_on_U (ν r : ℕ) (Λ : Submodule O (Fin (ν + r) → O))
    (hΛ : ∀ h : Fin (ν + 1) → Fin (ν + r) → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧
      ∑ k, a k • h k ∈ Λ) :
    ∃ γ : Matrix (Fin (ν + r)) (Fin (ν + r)) O, IsUnit γ.det ∧
      ∀ j : Fin (ν + r), ν ≤ j → γ j ∈ Λ := by
  have hq := reduction_quotient_finrank_bound ν Λ hΛ
  have hsum := Submodule.finrank_quotient_add_finrank (mapped_sub Λ)
  rw [Module.finrank_fin_fun] at hsum
  have hr : r ≤ finrank (IsLocalRing.ResidueField O) (mapped_sub Λ) := by omega
  let bV := Module.finBasis (IsLocalRing.ResidueField O) (mapped_sub Λ)
  let w : Fin r → Fin (ν + r) → IsLocalRing.ResidueField O :=
    fun k => (bV (Fin.castLE hr k) : Fin (ν + r) → IsLocalRing.ResidueField O)
  have hw : LinearIndependent (IsLocalRing.ResidueField O) w :=
    LinearIndependent.map' (bV.linearIndependent.comp _ (Fin.castLE_injective hr))
      (mapped_sub Λ).subtype (Submodule.ker_subtype _)
  have h_transfer_surj : ∀ k, ∃ l ∈ Λ, subgroup_map (ν + r) l = w k := fun k => (mem_reduction_map_iff Λ _).1 (bV (Fin.castLE hr k)).2
  choose l hl h_log_height_10 using h_transfer_surj
  let W := Submodule.span (IsLocalRing.ResidueField O) (Set.range w)
  have hW : finrank (IsLocalRing.ResidueField O)
      ((Fin (ν + r) → IsLocalRing.ResidueField O) ⧸ W) = ν := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, finrank_span_eq_card hw, Fintype.card_fin] at h1
    omega
  let c := Module.finBasisOfFinrankEq (IsLocalRing.ResidueField O) _ hW
  choose u hu using fun k => Submodule.Quotient.mk_surjective W (c k)
  choose m hm using fun k => residue_map_fin_fun_surjective (O := O) (u k)
  refine ⟨Matrix.of (Fin.append m l), ?_, ?_⟩
  · apply isUnit_of_map_unit (IsLocalRing.residue O)
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    have hrows : ((IsLocalRing.residue O).mapMatrix (Matrix.of (Fin.append m l))).row =
        Fin.append u w := by
      funext i
      refine Fin.addCases (motive := fun i => _ = Fin.append u w i) (fun i => ?_) (fun i => ?_) i
      · funext j
        change IsLocalRing.residue O (Fin.append m l (Fin.castAdd r i) j) =
          Fin.append u w (Fin.castAdd r i) j
        rw [Fin.append_left, Fin.append_left, ← hm i]; rfl
      · funext j
        change IsLocalRing.residue O (Fin.append m l (Fin.natAdd ν i) j) =
          Fin.append u w (Fin.natAdd ν i) j
        rw [Fin.append_right, Fin.append_right, ← h_log_height_10 i]; rfl
    rw [hrows, Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hw0 : ∀ k, (Submodule.Quotient.mk (w k) : _ ⧸ W) = 0 := fun k =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨k, rfl⟩)
    have hc : ∀ i, g (Fin.castAdd r i) = 0 := by
      have h2 := congrArg W.mkQ hg
      simp only [map_add, map_sum, map_zero, map_smul, Submodule.mkQ_apply, hw0, hu, smul_zero,
        Finset.sum_const_zero, add_zero] at h2
      exact Fintype.linearIndependent_iff.1 c.linearIndependent _ h2
    simp only [hc, zero_smul, Finset.sum_const_zero, zero_add] at hg
    have hd := Fintype.linearIndependent_iff.1 hw _ hg
    intro i
    exact Fin.addCases (motive := fun i => g i = 0) hc hd i
  · intro j hj
    refine Fin.addCases (motive := fun j => ν ≤ (j : ℕ) → Matrix.of (Fin.append m l) j ∈ Λ)
      (fun i hi => ?_) (fun i _ => ?_) j hj
    · simp only [Fin.val_castAdd] at hi
      exact absurd i.2 (by omega)
    · show Fin.append m l (Fin.natAdd ν i) ∈ Λ
      rw [Fin.append_right]
      exact hl i

end residue_map_fin_fun

theorem residue_map_fin_fun : scheme_eigenbasis_span_condition := by
  intro O _ _ N ν Λ hΛ
  rcases le_or_gt N ν with hN | hN
  · refine ⟨1, by simp, fun j hj => ?_⟩
    have := j.2
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN.le
    exact residue_map_fin_fun.h_vanishes_on_U ν r Λ hΛ

end bounded_height_framework.scheme_height_bounds.Scheme
