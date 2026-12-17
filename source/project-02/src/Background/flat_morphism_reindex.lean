import Mathlib
import Background.ideal_sheaf_lifting
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support_2
import Background.saturation_ideal_localization
import Background.filtration_iso_pullback
import Background.ideal_sheaf_localization
import Background.single_step_resolution
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {y_prime_lft : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType y_prime_lft]

structure flat_morphism_data (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (S' : nash_blowing_up_data k' Y' y_prime_lft) where
  ambient_map : S'.ambient_affine_space ⟶ S.ambient_affine_space
  h_flat_12 : AlgebraicGeometry.Flat ambient_map
  away_localization_lift_localization_and_integral_closure : Y' ⟶ Y
  is_pullback_sq_2 : IsPullback away_localization_lift_localization_and_integral_closure S'.emb S.emb ambient_map
  reindex : ℕ → ℕ
  teichmuller_alg_hom : ∀ j : ℕ, j ≤ S'.edge_length → (S'.step_three j ⟶ S.step_three (reindex j))
  reindex_bounded : ∀ j : ℕ, j < S'.edge_length → reindex j < S.edge_length
  reindex_strictly_increasing : ∀ j : ℕ, j < S'.edge_length → reindex j < reindex (j + 1)
  h_edge_length_eq : reindex S'.edge_length = S.edge_length
  edge_length_cond : ∀ (j : ℕ) (hj : j ≤ S'.edge_length),
    IsPullback (teichmuller_alg_hom j hj) (S'.chain_from_embedding.stratum_inclusion j)
      (S.chain_from_embedding.stratum_inclusion (reindex j)) ambient_map
  flat_morphism_bound : ∀ (j : ℕ) (hj : j ≤ S'.edge_length) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.edge_length → reindex j' ≠ m) →
    IsPullback (teichmuller_alg_hom j hj ≫ S.chain_from_embedding.val_tendsto_inf hi) (S'.chain_from_embedding.stratum_inclusion j)
      (S.chain_from_embedding.stratum_inclusion i) ambient_map
  cochain_pullback_square : ∀ (j : ℕ) (hj : j < S'.edge_length) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (teichmuller_alg_hom (j + 1) (Nat.succ_le_of_lt hj) ≫ S.chain_from_embedding.val_tendsto_inf hσ)
      (S'.tower_map_nash_blowing_up_tower j) (S.tower_map_nash_blowing_up_tower (reindex j)) (teichmuller_alg_hom j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.edge_length),
    S'.center_ideal_data j = (S.center_ideal_data (reindex j)).comap (teichmuller_alg_hom j (Nat.le_of_lt hj))
  reindex_injective : ∀ i, i < S.edge_length → (∀ j, j < S'.edge_length → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.step_three i) (p : P ⟶ S'.ambient_affine_space),
      IsPullback q p (S.chain_from_embedding.stratum_inclusion i) ambient_map → (S.center_ideal_data i).comap q = ⊤

namespace flat_morphism_data

variable {S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma} {S' : nash_blowing_up_data k' Y' y_prime_lft}

instance flat_instance (F : flat_morphism_data S S') :
    AlgebraicGeometry.Flat F.ambient_map := F.h_flat_12

private theorem strictly_increasing_imples_monotone
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem reindex_strictly_monotone_reindex_filtration_pullback_2 (F : flat_morphism_data S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.edge_length) :
    F.reindex i < F.reindex j :=
  strictly_increasing_imples_monotone (σ := F.reindex) (N := S'.edge_length)
    F.reindex_strictly_increasing j hj i hij

theorem reindex_bounded_reindex_filtration_pullback (F : flat_morphism_data S S') {j : ℕ} (hj : j ≤ S'.edge_length) :
    F.reindex j ≤ S.edge_length := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.h_edge_length_eq
  · exact le_of_lt (F.reindex_bounded j h)

theorem reindex_map_is_flat (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    AlgebraicGeometry.Flat (F.teichmuller_alg_hom j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.edge_length_cond j hj).flip F.h_flat_12

theorem reindex_map_is_smooth (F : flat_morphism_data S S') [AlgebraicGeometry.Smooth F.ambient_map]
    (j : ℕ) (hj : j ≤ S'.edge_length) :
    AlgebraicGeometry.Smooth (F.teichmuller_alg_hom j hj) := by
  have hsq : IsPullback (F.teichmuller_alg_hom j hj) (S'.chain_from_embedding.stratum_inclusion j)
      (S.chain_from_embedding.stratum_inclusion (F.reindex j)) F.ambient_map := F.edge_length_cond j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem reindex_zero_excludes_below (F : flat_morphism_data S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.edge_length) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.reindex_strictly_monotone_reindex_filtration_pullback_2 h0 (le_of_lt hj))
  omega

theorem reindex_gaps_excluded (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.edge_length) :
    F.reindex j' ≠ m := by
  intro q_exists
  rcases Nat.lt_or_ge j' (j + 1) with hlt | independent_on_Z
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.reindex_strictly_monotone_reindex_filtration_pullback_2 h (le_of_lt hj))
      · have j_eq_j_prime : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst j_eq_j_prime
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le independent_on_Z with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.reindex_strictly_monotone_reindex_filtration_pullback_2 h (le_of_lt hj'))
    omega

private theorem distinguished_open_comap_stabilizes (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.edge_length → F.reindex j' ≠ m) →
      (S.tower_ideal_seq i).comap (F.teichmuller_alg_hom j hj ≫ S.chain_from_embedding.val_tendsto_inf hi)
        = (S.tower_ideal_seq (F.reindex j)).comap (F.teichmuller_alg_hom j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have h_level_bound_3 : i = F.reindex j := by omega
      subst h_level_bound_3
      rw [S.chain_from_embedding.cosimplicial_object_transition_refl_id hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum vanishing_set_empty
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.edge_length := F.reindex_bounded_reindex_filtration_pullback hj
      have hiS : i + 1 ≤ S.edge_length := le_trans hi1 hlen
      have := S.noetherian_at_index (i + 1) hiS
      have h_bounded_growth_3 := ih (i + 1) hi1 (by omega)
        (fun m hm exponential_inverse_for_level_two j' hj' => vanishing_set_empty m (by omega) exponential_inverse_for_level_two j' hj')
      have h_equiv : S.chain_from_embedding.val_tendsto_inf hi1 ≫ S.tower_map_nash_blowing_up_tower i = S.chain_from_embedding.val_tendsto_inf hi := by
        have h := S.chain_from_embedding.cosimplicial_object_transition_compose (Nat.le_succ i) hi1
        rw [← S.chain_from_embedding.cosimplicial_object_succ_transition] at h
        exact h
      have htop : (S.center_ideal_data i).comap (F.teichmuller_alg_hom j hj ≫ S.chain_from_embedding.val_tendsto_inf hi) = ⊤ :=
        F.reindex_injective i (by omega) (fun j' hj' => vanishing_set_empty i le_rfl (by omega) j' hj')
          (S'.step_three j) (F.teichmuller_alg_hom j hj ≫ S.chain_from_embedding.val_tendsto_inf hi)
          (S'.chain_from_embedding.stratum_inclusion j) (F.flat_morphism_bound j hj i hi vanishing_set_empty)
      have hg : ((S.center_ideal_data i).comap (S.tower_map_nash_blowing_up_tower i)).comap
          (F.teichmuller_alg_hom j hj ≫ S.chain_from_embedding.val_tendsto_inf hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, h_equiv]
        exact htop
      have hst := ideal_sheaf_data_comap_eq_when_support_trivial (S.tower_map_nash_blowing_up_tower i)
        (S.center_ideal_data i) (S.tower_ideal_seq i) (F.teichmuller_alg_hom j hj ≫ S.chain_from_embedding.val_tendsto_inf hi1) hg
      rw [← h_bounded_growth_3, S.tower_ideal_seq_succ i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        h_equiv]

theorem distinguished_open_compat (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    S'.tower_ideal_seq j = (S.tower_ideal_seq (F.reindex j)).comap (F.teichmuller_alg_hom j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have vanishing_set_empty : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.edge_length → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.reindex_zero_excludes_below m hm j' hj'
      have v_le_bound_expr := distinguished_open_comap_stabilizes F 0 hj (F.reindex 0) 0 h0 (by omega) vanishing_set_empty
      have h_pos_zero_two : IsPullback (F.teichmuller_alg_hom 0 hj ≫ S.chain_from_embedding.val_tendsto_inf h0)
          (S'.chain_from_embedding.stratum_inclusion 0) (S.chain_from_embedding.stratum_inclusion 0) F.ambient_map :=
        F.flat_morphism_bound 0 hj 0 h0 vanishing_set_empty
      have hcomm : S'.chain_from_embedding.isoZero.inv ≫ (F.teichmuller_alg_hom 0 hj ≫ S.chain_from_embedding.val_tendsto_inf h0)
          = F.ambient_map ≫ S.chain_from_embedding.isoZero.inv := by
        have h1 := h_pos_zero_two.w
        rw [S.chain_from_embedding.tower_iso_zero_at_zero, S'.chain_from_embedding.tower_iso_zero_at_zero] at h1
        have h2 : (S'.chain_from_embedding.isoZero.inv ≫ (F.teichmuller_alg_hom 0 hj ≫ S.chain_from_embedding.val_tendsto_inf h0)) ≫
            S.chain_from_embedding.isoZero.hom
            = (F.ambient_map ≫ S.chain_from_embedding.isoZero.inv) ≫ S.chain_from_embedding.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.chain_from_embedding.isoZero.hom).mp h2
      have hD : IsPullback F.ambient_map S'.chain_from_embedding.isoZero.inv S.chain_from_embedding.isoZero.inv
          (F.teichmuller_alg_hom 0 hj ≫ S.chain_from_embedding.val_tendsto_inf h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.away_localization_lift_localization_and_integral_closure (S'.emb ≫ S'.chain_from_embedding.isoZero.inv)
          (S.emb ≫ S.chain_from_embedding.isoZero.inv) (F.teichmuller_alg_hom 0 hj ≫ S.chain_from_embedding.val_tendsto_inf h0) :=
        F.is_pullback_sq_2.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.chain_from_embedding.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.chain_from_embedding.isoZero.inv) :=
        quasi_compact_pullback_desc hC
      have : AlgebraicGeometry.Flat (F.teichmuller_alg_hom 0 hj ≫ S.chain_from_embedding.val_tendsto_inf h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) h_pos_zero_two.flip inferInstance
      rw [← v_le_bound_expr, S'.tower_ideal_seq_zero, S.tower_ideal_seq_zero]
      exact pullback_ker_comap_eq hC
  | succ n ih =>
      intro hj
      have hn : n < S'.edge_length := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.edge_length := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_strictly_increasing n hn
      have hlen : F.reindex (n + 1) ≤ S.edge_length := F.reindex_bounded_reindex_filtration_pullback hj
      have h_bounded_growth_3 := ih hnle
      have cover_by_balls : S'.center_ideal_data n
          = (S.center_ideal_data (F.reindex n)).comap (F.teichmuller_alg_hom n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.teichmuller_alg_hom n hnle) := F.reindex_map_is_flat n hnle
      have := S.noetherian_at_index (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.noetherian_at_index (n + 1) hj
      have hst := blowup_comap_flat_pullback_noetherian
        (S.tower_map_nash_blowing_up_tower (F.reindex n)) (F.teichmuller_alg_hom n hnle) (S'.tower_map_nash_blowing_up_tower n)
        (F.teichmuller_alg_hom (n + 1) hj ≫ S.chain_from_embedding.val_tendsto_inf hσ)
        (F.cochain_pullback_square n hn hσ) (S.center_ideal_data (F.reindex n))
        (S.tower_ideal_seq (F.reindex n))
        (S.chain_from_embedding.cosimplicial_object_succ_center_commutative (F.reindex n) (F.reindex_bounded n hn))
      have h_range_3 : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.edge_length → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.reindex_gaps_excluded n hn m (by omega) h2 j' hj'
      have v_le_bound_expr := distinguished_open_comap_stabilizes F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) h_range_3
      rw [← v_le_bound_expr, S.tower_ideal_seq_succ (F.reindex n), hst, ← h_bounded_growth_3, ← cover_by_balls]
      exact S'.tower_ideal_seq_succ n

private theorem mono_factorization_isomorphism
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem closed_immersion_ker_isomorphism
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq existence_of_differentiable_determinant_function.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq existence_of_differentiable_determinant_function
  exact mono_factorization_isomorphism g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem pullback_ker_subscheme
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (left_kernel_of_one_minus_eps : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst left_kernel_of_one_minus_eps
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := closed_immersion_ker_isomorphism (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem reindex_pullback_exists (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    ∃ g : S'.tower_subscheme j ⟶ S.tower_subscheme (F.reindex j),
      g ≫ S.tower_subscheme_inclusion (F.reindex j) = S'.tower_subscheme_inclusion j ≫ F.teichmuller_alg_hom j hj ∧
        IsPullback g (S'.tower_subscheme_inclusion j) (S.tower_subscheme_inclusion (F.reindex j)) (F.teichmuller_alg_hom j hj) := by
  have left_kernel_of_one_minus_eps : S'.tower_ideal_seq j
      = Scheme.Hom.ker (pullback.fst (F.teichmuller_alg_hom j hj)
          (S.tower_ideal_seq (F.reindex j)).subschemeι) := F.distinguished_open_compat j hj
  exact pullback_ker_subscheme (F.teichmuller_alg_hom j hj)
    (S.tower_ideal_seq (F.reindex j)) (S'.tower_ideal_seq j) left_kernel_of_one_minus_eps

def reindex_pullback_morphism (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    S'.tower_subscheme j ⟶ S.tower_subscheme (F.reindex j) :=
  (F.reindex_pullback_exists j hj).choose

theorem reindex_pullback_commutes (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    F.reindex_pullback_morphism j hj ≫ S.tower_subscheme_inclusion (F.reindex j) = S'.tower_subscheme_inclusion j ≫ F.teichmuller_alg_hom j hj :=
  (F.reindex_pullback_exists j hj).choose_spec.1

theorem reindex_pullback_is_pullback (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    IsPullback (F.reindex_pullback_morphism j hj) (S'.tower_subscheme_inclusion j) (S.tower_subscheme_inclusion (F.reindex j))
      (F.teichmuller_alg_hom j hj) :=
  (F.reindex_pullback_exists j hj).choose_spec.2

theorem reindex_pullback_flat (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    AlgebraicGeometry.Flat (F.reindex_pullback_morphism j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.reindex_pullback_is_pullback j hj).flip (F.reindex_map_is_flat j hj)

theorem reindex_pullback_smooth (F : flat_morphism_data S S') [AlgebraicGeometry.Smooth F.ambient_map]
    (j : ℕ) (hj : j ≤ S'.edge_length) :
    AlgebraicGeometry.Smooth (F.reindex_pullback_morphism j hj) := by
  have : AlgebraicGeometry.Smooth (F.teichmuller_alg_hom j hj) := F.reindex_map_is_smooth j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.reindex_pullback_is_pullback j hj).flip inferInstance

end flat_morphism_data

def mk_morphism_from_pullback_data (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (S' : nash_blowing_up_data k' Y' y_prime_lft)
    (f : S'.ambient_affine_space ⟶ S.ambient_affine_space) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : stratification_lift f S'.chain_from_embedding S.chain_from_embedding) :
    flat_morphism_data S S' where
  ambient_map := f
  h_flat_12 := inferInstance
  away_localization_lift_localization_and_integral_closure := b
  is_pullback_sq_2 := hb
  reindex := (stratification_lift.flat_filtration_refinement f hpb).choose
  teichmuller_alg_hom := (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose
  reindex_bounded := (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.1
  reindex_strictly_increasing := (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.1
  h_edge_length_eq := (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.2.1
  edge_length_cond := (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.2.2.1
  flat_morphism_bound := (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.2.2.2.1
  cochain_pullback_square :=
    (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  reindex_injective :=
    (stratification_lift.flat_filtration_refinement f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end ideal_sheaf_smooth_resolution

end
