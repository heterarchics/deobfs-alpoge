import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.flat_morphism_reindex
import Background.scheme_stratum_pullback
import Background.bool_indexed_schemes
import Background.single_step_resolution
import Background.nash_blowing_up_tower
import Background.transition_morphism_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

namespace nash_blowing_up_data

theorem simplicial_object_transitivity (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.coprod_morphism_from_index s a hsa ≫ S.coprod_left_inclusion a ≫ S.transition_morphism_nash_blowing_up_tower hab =
      S.coprod_morphism_from_index s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.face_map_decomposition s a hsa, S.inclusion_composed_with_transition]

theorem simplicial_succ_to_b_factorization (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.coprod_right_inclusion a ≫ S.transition_morphism_nash_blowing_up_tower hab =
      S.coprod_morphism_from_index a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.top_face_map_is_inclusion a, S.inclusion_composed_with_transition]

def coprod_inclusion_to_target (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) (i : ℕ) :
    S.partial_sup_colimit i ⟶ Y :=
  (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫ (S.mk_tower_structure h).stratum_inclusion i

theorem coprod_inclusion_compatibility (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) (s i : ℕ)
    (hs : s < i) :
    S.coprod_morphism_from_index s i hs ≫ S.coprod_inclusion_to_target h i = S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.stage_map_to_Y_nash_blowing_up_tower s :=
  commutation_inr_with_projection S h s i hs

theorem coprod_desc_identity (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) (i : ℕ) :
    coprod.desc (S.stage_map_to_Y_nash_blowing_up_tower i) (S.coprod_inclusion_to_target h i) = (S.mk_tower_structure h).stratum_inclusion i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (commutation_inl_with_projection S h i).symm
  · rw [coprod.inr_desc]
    rfl

end nash_blowing_up_data

namespace flat_morphism_data

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {y_prime_lft : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType y_prime_lft]
  {S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma} {S' : nash_blowing_up_data k' Y' y_prime_lft}

theorem flat_morphism_from_structure (F : flat_morphism_data S S') : AlgebraicGeometry.Flat F.away_localization_lift_localization_and_integral_closure := by
  have hg : AlgebraicGeometry.Flat F.ambient_map := F.h_flat_12
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.is_pullback_sq_2.flip hg

theorem reindex_monotone_growth (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.reindex_strictly_increasing j hj

theorem reindex_strictly_monotone_reindex_filtration_pullback_3 (F : flat_morphism_data S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.edge_length) : F.reindex s < F.reindex j :=
  F.reindex_strictly_monotone_reindex_filtration_pullback_2 hsj hj

private theorem reindex_monotone (F : flat_morphism_data S S') (j : ℕ) (hj : j + 1 ≤ S'.edge_length) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.reindex_strictly_increasing j (by omega)).le

private theorem reindex_strictly_increasing_step (F : flat_morphism_data S S') (j : ℕ) (hj : j + 1 ≤ S'.edge_length) :
    F.reindex j < F.reindex (j + 1) :=
  F.reindex_strictly_increasing j (by omega)

theorem reindex_commutes_with_open_cover (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    F.reindex_pullback_morphism j hj ≫ S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j) = S'.stage_map_to_Y_nash_blowing_up_tower j ≫ F.away_localization_lift_localization_and_integral_closure := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.reindex_pullback_morphism j hj ≫ S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j)) ≫ S.emb
      = (S'.stage_map_to_Y_nash_blowing_up_tower j ≫ F.away_localization_lift_localization_and_integral_closure) ≫ S.emb := by
    calc (F.reindex_pullback_morphism j hj ≫ S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j)) ≫ S.emb
        = F.reindex_pullback_morphism j hj ≫ (S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.reindex_pullback_morphism j hj ≫
            (S.tower_subscheme_inclusion (F.reindex j) ≫ S.chain_from_embedding.stratum_inclusion (F.reindex j)) := by
            rw [S.stage_map_commutes_with_emb (F.reindex j)]
      _ = (F.reindex_pullback_morphism j hj ≫ S.tower_subscheme_inclusion (F.reindex j)) ≫
            S.chain_from_embedding.stratum_inclusion (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.tower_subscheme_inclusion j ≫ F.scaled_period_map j hj) ≫ S.chain_from_embedding.stratum_inclusion (F.reindex j) := by
            rw [F.reindex_pullback_commutes j hj]
      _ = S'.tower_subscheme_inclusion j ≫ (F.scaled_period_map j hj ≫ S.chain_from_embedding.stratum_inclusion (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.tower_subscheme_inclusion j ≫ (S'.chain_from_embedding.stratum_inclusion j ≫ F.ambient_map) := by
            rw [(F.edge_length_cond j hj).w]
      _ = (S'.tower_subscheme_inclusion j ≫ S'.chain_from_embedding.stratum_inclusion j) ≫ F.ambient_map :=
            (Category.assoc _ _ _).symm
      _ = (S'.stage_map_to_Y_nash_blowing_up_tower j ≫ S'.emb) ≫ F.ambient_map := by rw [S'.stage_map_commutes_with_emb j]
      _ = S'.stage_map_to_Y_nash_blowing_up_tower j ≫ (S'.emb ≫ F.ambient_map) := Category.assoc _ _ _
      _ = S'.stage_map_to_Y_nash_blowing_up_tower j ≫ (F.away_localization_lift_localization_and_integral_closure ≫ S.emb) := by rw [F.is_pullback_sq_2.w]
      _ = (S'.stage_map_to_Y_nash_blowing_up_tower j ≫ F.away_localization_lift_localization_and_integral_closure) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem reindex_is_pullback (F : flat_morphism_data S S') (j : ℕ) (hj : j ≤ S'.edge_length) :
    IsPullback (F.reindex_pullback_morphism j hj) (S'.stage_map_to_Y_nash_blowing_up_tower j) (S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j))
      F.away_localization_lift_localization_and_integral_closure := by
  have h1 := (F.reindex_pullback_is_pullback j hj).paste_vert (F.edge_length_cond j hj)
  have h2 : IsPullback (F.reindex_pullback_morphism j hj) (S'.stage_map_to_Y_nash_blowing_up_tower j ≫ S'.emb)
      (S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j) ≫ S.emb) F.ambient_map := by
    rw [S'.stage_map_commutes_with_emb j, S.stage_map_commutes_with_emb (F.reindex j)]
    exact h1
  exact h2.of_bot (F.reindex_commutes_with_open_cover j hj) F.is_pullback_sq_2

theorem no_lift_through_uncovered_point (F : flat_morphism_data S S') (s : ℕ) (hs : s < S.edge_length)
    (vanishing_set_empty : ∀ j, j < S'.edge_length → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.vanishing_subscheme_nash_blowing_up_tower s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.stage_map_to_Y_nash_blowing_up_tower s = p ≫ F.away_localization_lift_localization_and_integral_closure) :
    IsEmpty ↥Q := by
  refine F.empty_if_no_matching_index s hs vanishing_set_empty Q q (p ≫ S'.emb) ?_
  calc q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.tower_subscheme_inclusion s ≫ S.chain_from_embedding.stratum_inclusion s
      = q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.stage_map_to_Y_nash_blowing_up_tower s ≫ S.emb := by rw [S.stage_map_commutes_with_emb s]
    _ = (q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.stage_map_to_Y_nash_blowing_up_tower s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.away_localization_lift_localization_and_integral_closure) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.away_localization_lift_localization_and_integral_closure ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.ambient_map) := by rw [F.is_pullback_sq_2.w]
    _ = (p ≫ S'.emb) ≫ F.ambient_map := (Category.assoc _ _ _).symm

private theorem empty_scheme_is_empty {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem truncation_succ_decomposition (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (hT : T.tower_center_condition) (i : ℕ) :
    T.coprod_inclusion_to_target hT (i + 1) =
      coprod.desc (T.coprod_inclusion_to_target hT i) (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ T.stage_map_to_Y_nash_blowing_up_tower i) := by
  have hl : T.coprod_left_inclusion i ≫ T.coprod_inclusion_to_target hT (i + 1) = T.coprod_inclusion_to_target hT i := by
    refine T.coproduct_epimality_S i ?_
    intro s hs
    calc T.coprod_morphism_from_index s i hs ≫ T.coprod_left_inclusion i ≫ T.coprod_inclusion_to_target hT (i + 1)
        = (T.coprod_morphism_from_index s i hs ≫ T.coprod_left_inclusion i) ≫ T.coprod_inclusion_to_target hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.coprod_morphism_from_index s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.coprod_inclusion_to_target hT (i + 1) := by
          rw [T.face_map_decomposition s i hs]
      _ = T.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ T.stage_map_to_Y_nash_blowing_up_tower s :=
          T.coprod_inclusion_compatibility hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.coprod_morphism_from_index s i hs ≫ T.coprod_inclusion_to_target hT i :=
          (T.coprod_inclusion_compatibility hT s i hs).symm
  have hr : T.coprod_right_inclusion i ≫ T.coprod_inclusion_to_target hT (i + 1) = T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ T.stage_map_to_Y_nash_blowing_up_tower i := by
    calc T.coprod_right_inclusion i ≫ T.coprod_inclusion_to_target hT (i + 1)
        = T.coprod_morphism_from_index i (i + 1) (Nat.lt_succ_self i) ≫ T.coprod_inclusion_to_target hT (i + 1) := by
          rw [T.top_face_map_is_inclusion i]
      _ = T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ T.stage_map_to_Y_nash_blowing_up_tower i :=
          T.coprod_inclusion_compatibility hT i (i + 1) (Nat.lt_succ_self i)
  refine T.coproduct_epimality_at_succ i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem no_lift_through_uncovered_prefix (F : flat_morphism_data S S')
    (h : S.tower_center_condition) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.edge_length) →
      (∀ s, s < i → ∀ j, j < S'.edge_length → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.partial_sup_colimit i) (p : P ⟶ Y'),
        q ≫ S.coprod_inclusion_to_target h i = p ≫ F.away_localization_lift_localization_and_integral_closure → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact empty_scheme_is_empty q
  | succ n ih =>
      intro hlt vanishing_set_empty P q p hcomm
      have h1 : IsPullback (initial.to (S.partial_sup_colimit n)) (initial.to Y')
          (S.coprod_inclusion_to_target h n) F.away_localization_lift_localization_and_integral_closure :=
        pullback_from_empty_fibers (S.coprod_inclusion_to_target h n) F.away_localization_lift_localization_and_integral_closure
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => vanishing_set_empty s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.vanishing_subscheme_nash_blowing_up_tower n)) (initial.to Y')
          (S.vanishing_subscheme_inclusion_nash_blowing_up_tower n ≫ S.stage_map_to_Y_nash_blowing_up_tower n) F.away_localization_lift_localization_and_integral_closure :=
        pullback_from_empty_fibers (S.vanishing_subscheme_inclusion_nash_blowing_up_tower n ≫ S.stage_map_to_Y_nash_blowing_up_tower n) F.away_localization_lift_localization_and_integral_closure
          (fun Q c d hcd =>
            F.no_lift_through_uncovered_point n (hlt n (Nat.lt_succ_self n))
              (vanishing_set_empty n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := coproduct_pullback_map_desc (initial.to (S.partial_sup_colimit n))
        (initial.to (S.vanishing_subscheme_nash_blowing_up_tower n)) (initial.to Y') (initial.to Y')
        (S.coprod_inclusion_to_target h n) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower n ≫ S.stage_map_to_Y_nash_blowing_up_tower n) F.away_localization_lift_localization_and_integral_closure h1 h2
      have hcomm' : q ≫ coprod.desc (S.coprod_inclusion_to_target h n) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower n ≫ S.stage_map_to_Y_nash_blowing_up_tower n)
          = p ≫ F.away_localization_lift_localization_and_integral_closure :=
        (congrArg (fun t : S.partial_sup_colimit (n + 1) ⟶ Y => q ≫ t)
          (truncation_succ_decomposition S h n)).symm.trans hcomm
      exact empty_scheme_is_empty
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem no_lift_through_uncovered_prefix_public (F : flat_morphism_data S S') (h : S.tower_center_condition)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.edge_length)
    (vanishing_set_empty : ∀ s, s < i → ∀ j, j < S'.edge_length → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.partial_sup_colimit i) (p : P ⟶ Y')
    (hcomm : q ≫ S.coprod_inclusion_to_target h i = p ≫ F.away_localization_lift_localization_and_integral_closure) : IsEmpty ↥P :=
  no_lift_through_uncovered_prefix F h i hlt vanishing_set_empty P q p hcomm

theorem pullback_truncation_extension (F : flat_morphism_data S S') (h : S.tower_center_condition)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.edge_length)
    (vanishing_set_empty : ∀ s, a ≤ s → s < b → ∀ j, j < S'.edge_length → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.partial_sup_colimit a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.coprod_inclusion_to_target h a) F.away_localization_lift_localization_and_integral_closure) :
    IsPullback (q ≫ S.transition_morphism_nash_blowing_up_tower hab) p (S.coprod_inclusion_to_target h b) F.away_localization_lift_localization_and_integral_closure := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.edge_length) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.edge_length → F.reindex j ≠ s) →
      IsPullback (q ≫ S.transition_morphism_nash_blowing_up_tower hac) p (S.coprod_inclusion_to_target h c) F.away_localization_lift_localization_and_integral_closure := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have homogeneous_component_id : S.transition_morphism_nash_blowing_up_tower (Nat.le_refl a) = 𝟙 (S.partial_sup_colimit a) := S.transition_morphism_refl a
        have h_is_pullback_4 : IsPullback (q ≫ S.transition_morphism_nash_blowing_up_tower (Nat.le_refl a)) p
            (S.coprod_inclusion_to_target h a) F.away_localization_lift_localization_and_integral_closure := by
          rw [homogeneous_component_id, Category.comp_id]
          exact hsq
        exact h_is_pullback_4
    | succ c hac ih =>
        intro h_valuation_bound_13 h_intro_44
        have ih' := ih (fun s h1 h2 => h_valuation_bound_13 s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => h_intro_44 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.edge_length := h_valuation_bound_13 c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.edge_length → F.reindex j ≠ c := h_intro_44 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.vanishing_subscheme_nash_blowing_up_tower c) (d : Q ⟶ Y'),
            cc ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower c ≫ S.stage_map_to_Y_nash_blowing_up_tower c = d ≫ F.away_localization_lift_localization_and_integral_closure → IsEmpty Q :=
          fun Q cc d hcomm => F.no_lift_through_uncovered_point c hc hsk Q cc d hcomm
        have hinl : S.coprod_left_inclusion c ≫ S.coprod_inclusion_to_target h (c + 1) = S.coprod_inclusion_to_target h c := by
          show S.coprod_left_inclusion c ≫ (coprod.inr : S.partial_sup_colimit (c + 1) ⟶ S.tower_step (c + 1)) ≫
              (S.mk_tower_structure h).stratum_inclusion (c + 1) = S.coprod_inclusion_to_target h c
          rw [blowup_sequence.cosimplicial_object_succ_zeroth_map, component_zero_eq]
          exact S.coprod_left_right_commutes_postcompose c ((S.mk_tower_structure h).stratum_inclusion c)
        have hinr : S.coprod_right_inclusion c ≫ S.coprod_inclusion_to_target h (c + 1) =
            S.vanishing_subscheme_inclusion_nash_blowing_up_tower c ≫ S.stage_map_to_Y_nash_blowing_up_tower c := by
          have v_le_bound_expr := S.coprod_inclusion_compatibility h c (c + 1) (Nat.lt_succ_self c)
          rw [S.top_face_map_is_inclusion c] at v_le_bound_expr
          exact v_le_bound_expr
        have hdesc : (coprod.desc (S.coprod_inclusion_to_target h c) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower c ≫ S.stage_map_to_Y_nash_blowing_up_tower c) :
            S.partial_sup_colimit c ⨿ S.vanishing_subscheme_nash_blowing_up_tower c ⟶ Y) = S.coprod_inclusion_to_target h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have cross_product_proportionality : IsPullback ((q ≫ S.transition_morphism_nash_blowing_up_tower hac) ≫ S.coprod_left_inclusion c) p
            (S.coprod_inclusion_to_target h (c + 1)) F.away_localization_lift_localization_and_integral_closure := by
          have chart_map_fderiv_chain_rule := coproduct_pullback_left_injection (q ≫ S.transition_morphism_nash_blowing_up_tower hac) p
            (S.coprod_inclusion_to_target h c) F.away_localization_lift_localization_and_integral_closure (S.vanishing_subscheme_inclusion_nash_blowing_up_tower c ≫ S.stage_map_to_Y_nash_blowing_up_tower c) ih' hF
          rw [hdesc] at chart_map_fderiv_chain_rule
          exact chart_map_fderiv_chain_rule
        have homogeneous_poly_norm_bound_variety_ideal_tools : S.transition_morphism_nash_blowing_up_tower (Nat.le_succ_of_le hac) = S.transition_morphism_nash_blowing_up_tower hac ≫ S.coprod_left_inclusion c :=
          S.transition_morphism_succ hac
        have final : IsPullback (q ≫ S.transition_morphism_nash_blowing_up_tower (Nat.le_succ_of_le hac)) p
            (S.coprod_inclusion_to_target h (c + 1)) F.away_localization_lift_localization_and_integral_closure := by
          rw [homogeneous_poly_norm_bound_variety_ideal_tools, ← Category.assoc]
          exact cross_product_proportionality
        exact final
  exact main b hab hlt vanishing_set_empty

theorem reduced_is_pullback_transition (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) :
    IsPullback (F.pullback_morphism j hj) (S'.vanishing_subscheme_inclusion_nash_blowing_up_tower j ≫ S'.stage_map_to_Y_nash_blowing_up_tower j)
      (S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex j) ≫ S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j)) F.away_localization_lift_localization_and_integral_closure :=
  (F.pullback_morphism_is_pullback j hj).paste_vert (F.reindex_is_pullback j hj.le)

def truncation_morphism (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.edge_length → (S'.partial_sup_colimit j ⟶ S.partial_sup_colimit (F.reindex j))
  | 0, _ => eqToHom S'.cover_zero_is_empty ≫ initial.to (S.partial_sup_colimit (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.cover_succ_is_coproduct j) ≫
        coprod.desc
          (truncation_morphism F j (Nat.le_of_succ_le hj) ≫ S.transition_morphism_nash_blowing_up_tower (F.reindex_monotone j hj))
          (F.pullback_morphism j (by omega) ≫
            S.coprod_morphism_from_index (F.reindex j) (F.reindex (j + 1)) (F.reindex_strictly_increasing_step j hj))

private theorem truncation_morphism_succ_eq (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.edge_length) :
    F.truncation_morphism (n + 1) hj =
      coprod.desc
        (F.truncation_morphism n (Nat.le_of_succ_le hj) ≫ S.transition_morphism_nash_blowing_up_tower (F.reindex_monotone n hj))
        (F.pullback_morphism n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.coprod_morphism_from_index (F.reindex n) (F.reindex (n + 1)) (F.reindex_strictly_increasing_step n hj)) := by
  have h0 : F.truncation_morphism (n + 1) hj =
      eqToHom (S'.cover_succ_is_coproduct n) ≫
        coprod.desc
          (F.truncation_morphism n (Nat.le_of_succ_le hj) ≫ S.transition_morphism_nash_blowing_up_tower (F.reindex_monotone n hj))
          (F.pullback_morphism n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.coprod_morphism_from_index (F.reindex n) (F.reindex (n + 1)) (F.reindex_strictly_increasing_step n hj)) := rfl
  have fiber_product_construction : eqToHom (S'.cover_succ_is_coproduct n) = 𝟙 (S'.partial_sup_colimit (n + 1)) := eqToHom_refl _ _
  rw [h0, fiber_product_construction]
  exact Category.id_comp _

private theorem truncation_morphism_first_component (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.edge_length) :
    S'.coprod_left_inclusion n ≫ F.truncation_morphism (n + 1) hj =
      F.truncation_morphism n (Nat.le_of_succ_le hj) ≫ S.transition_morphism_nash_blowing_up_tower (F.reindex_monotone n hj) := by
  rw [truncation_morphism_succ_eq F n hj]
  exact coprod.inl_desc _ _

private theorem truncation_morphism_second_component (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.edge_length) :
    S'.coprod_right_inclusion n ≫ F.truncation_morphism (n + 1) hj =
      F.pullback_morphism n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.coprod_morphism_from_index (F.reindex n) (F.reindex (n + 1)) (F.reindex_strictly_increasing_step n hj) := by
  rw [truncation_morphism_succ_eq F n hj]
  exact coprod.inr_desc _ _

private theorem transition_map_commute_private (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.edge_length) (s : ℕ) (hs : s < j),
      S'.coprod_morphism_from_index s j hs ≫ F.truncation_morphism j hj =
        F.pullback_morphism s (lt_of_lt_of_le hs hj) ≫
          S.coprod_morphism_from_index (F.reindex s) (F.reindex j) (F.reindex_strictly_monotone_reindex_filtration_pullback_3 hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.face_map_decomposition s n hlt, Category.assoc,
          truncation_morphism_first_component F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.inclusion_composed_with_transition]
      · subst heq
        rw [S'.top_face_map_is_inclusion s, truncation_morphism_second_component F s hj]

theorem transition_map_commute (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.edge_length)
    (s : ℕ) (hs : s < j) :
    S'.coprod_morphism_from_index s j hs ≫ F.truncation_morphism j hj =
      F.pullback_morphism s (lt_of_lt_of_le hs hj) ≫
        S.coprod_morphism_from_index (F.reindex s) (F.reindex j) (F.reindex_strictly_monotone_reindex_filtration_pullback_3 hs hj) :=
  transition_map_commute_private F j hj s hs

private theorem coprod_inl_compose_transition (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.partial_sup_colimit c ⟶ T.partial_sup_colimit c ⨿ T.vanishing_subscheme_nash_blowing_up_tower c) ≫ T.transition_morphism_nash_blowing_up_tower hcb =
      T.transition_morphism_nash_blowing_up_tower (Nat.le_of_succ_le hcb) := by
  refine T.coproduct_epimality_S c (fun s hs => ?_)
  have h1 := T.simplicial_object_transitivity s c b hs hcb
  have h2 := T.inclusion_composed_with_transition hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem coprod_inr_compose_transition (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.vanishing_subscheme_nash_blowing_up_tower c ⟶ T.partial_sup_colimit c ⨿ T.vanishing_subscheme_nash_blowing_up_tower c) ≫ T.transition_morphism_nash_blowing_up_tower hcb =
      T.coprod_morphism_from_index c b hcb :=
  T.simplicial_succ_to_b_factorization c b hcb

private theorem isPullback_of_eq_left {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem isPullback_of_eq_both {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem isPullback_of_eq_right {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem transition_square_is_pullback (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.tower_center_condition) (h' : S'.tower_center_condition) (j : ℕ) (hj : j ≤ S'.edge_length) :
    IsPullback (F.truncation_morphism j hj) (S'.coprod_inclusion_to_target h' j)
      (S.coprod_inclusion_to_target h (F.reindex j)) F.away_localization_lift_localization_and_integral_closure := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.edge_length),
      IsPullback (F.truncation_morphism m hm) (S'.coprod_inclusion_to_target h' m)
        (S.coprod_inclusion_to_target h (F.reindex m)) F.away_localization_lift_localization_and_integral_closure := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.partial_sup_colimit 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.edge_length := F.reindex_bounded_reindex_filtration_pullback (Nat.zero_le S'.edge_length)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.partial_sup_colimit (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.coprod_inclusion_to_target h (F.reindex 0) = b ≫ F.away_localization_lift_localization_and_integral_closure → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.no_lift_through_uncovered_prefix_public h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.reindex_zero_excludes_below s hs j' hj') P a b hcomm
        have hpb :=
          pullback_from_empty_fibers (S.coprod_inclusion_to_target h (F.reindex 0)) F.away_localization_lift_localization_and_integral_closure hempty
        have e1 : F.truncation_morphism 0 hm = initial.to (S.partial_sup_colimit (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.coprod_inclusion_to_target h' 0 = initial.to Y' := hI.hom_ext _ _
        exact isPullback_of_eq_both e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.edge_length := Nat.le_of_succ_le hm
        have hnlt : n < S'.edge_length := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_strictly_increasing n hnlt
        have hlen : F.reindex (n + 1) ≤ S.edge_length := F.reindex_bounded_reindex_filtration_pullback hm
        have hcop := coproduct_pullback_map_desc (F.truncation_morphism n hn)
          (F.pullback_morphism n hnlt) (S'.coprod_inclusion_to_target h' n) (S'.vanishing_subscheme_inclusion_nash_blowing_up_tower n ≫ S'.stage_map_to_Y_nash_blowing_up_tower n)
          (S.coprod_inclusion_to_target h (F.reindex n))
          (S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex n) ≫ S.stage_map_to_Y_nash_blowing_up_tower (F.reindex n)) F.away_localization_lift_localization_and_integral_closure (ih hn)
          (F.reduced_is_pullback_transition n hnlt)
        have coprime_squares : IsPullback
            (coprod.map (F.truncation_morphism n hn) (F.pullback_morphism n hnlt))
            (S'.coprod_inclusion_to_target h' (n + 1)) (S.coprod_inclusion_to_target h (F.reindex n + 1)) F.away_localization_lift_localization_and_integral_closure :=
          isPullback_of_eq_right (truncation_succ_decomposition S' h' n)
            (truncation_succ_decomposition S h (F.reindex n)) hcop
        have reduce_polynomial_identity_to_S := F.pullback_truncation_extension h hab
          (fun s _ pfaffian_as_determinant_of_submatrix => lt_of_lt_of_le pfaffian_as_determinant_of_submatrix hlen)
          (fun s hs1 pfaffian_as_determinant_of_submatrix j' hj' => F.reindex_gaps_excluded n hnlt s (by omega) pfaffian_as_determinant_of_submatrix j' hj')
          (coprod.map (F.truncation_morphism n hn) (F.pullback_morphism n hnlt))
          (S'.coprod_inclusion_to_target h' (n + 1)) coprime_squares
        have hE : F.truncation_morphism (n + 1) hm =
            coprod.map (F.truncation_morphism n hn) (F.pullback_morphism n hnlt) ≫
              S.transition_morphism_nash_blowing_up_tower hab := by
          refine S'.coproduct_epimality_at_succ n ?_ ?_
          · exact (truncation_morphism_first_component F n hm).trans
              ((coprod.inl_map_assoc (F.truncation_morphism n hn)
                  (F.pullback_morphism n hnlt) (S.transition_morphism_nash_blowing_up_tower hab)).trans
                (congrArg
                  (fun t : (S.partial_sup_colimit (F.reindex n) ⟶ S.partial_sup_colimit (F.reindex (n + 1))) =>
                    F.truncation_morphism n hn ≫ t)
                  (coprod_inl_compose_transition S hab))).symm
          · exact (truncation_morphism_second_component F n hm).trans
              ((coprod.inr_map_assoc (F.truncation_morphism n hn)
                  (F.pullback_morphism n hnlt) (S.transition_morphism_nash_blowing_up_tower hab)).trans
                (congrArg
                  (fun t : (S.vanishing_subscheme_nash_blowing_up_tower (F.reindex n) ⟶ S.partial_sup_colimit (F.reindex (n + 1))) =>
                    F.pullback_morphism n hnlt ≫ t)
                  (coprod_inr_compose_transition S hab))).symm
        exact isPullback_of_eq_left hE reduce_polynomial_identity_to_S
  exact main j hj

def coprod_map_def (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.edge_length) :
    S'.tower_step j ⟶ S.tower_step (F.reindex j) :=
  coprod.map (F.reindex_pullback_morphism j hj) (F.truncation_morphism j hj)

theorem coprod_map_unfold (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.edge_length) :
    F.coprod_map_def j hj = coprod.map (F.reindex_pullback_morphism j hj) (F.truncation_morphism j hj) := rfl

theorem coprod_map_inl_compat (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.edge_length) :
    (coprod.inl : S'.tower_subscheme j ⟶ S'.tower_step j) ≫ F.coprod_map_def j hj =
      F.reindex_pullback_morphism j hj ≫
        (coprod.inl : S.tower_subscheme (F.reindex j) ⟶ S.tower_step (F.reindex j)) := by
  simp [flat_morphism_data.coprod_map_def]

theorem coprod_map_inr_compat (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.edge_length)
    (s : ℕ) (hs : s < j) :
    S'.coprod_morphism_from_index s j hs ≫ (coprod.inr : S'.partial_sup_colimit j ⟶ S'.tower_step j) ≫
        F.coprod_map_def j hj =
      F.pullback_morphism s (lt_of_lt_of_le hs hj) ≫
        S.coprod_morphism_from_index (F.reindex s) (F.reindex j) (F.reindex_strictly_monotone_reindex_filtration_pullback_3 hs hj) ≫
          (coprod.inr : S.partial_sup_colimit (F.reindex j) ⟶ S.tower_step (F.reindex j)) := by
  rw [F.coprod_map_unfold j hj, coprod.inr_map, ← Category.assoc,
    F.transition_map_commute j hj s hs, Category.assoc]

theorem coprod_map_is_flat (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.tower_center_condition) (h' : S'.tower_center_condition)
    (j : ℕ) (hj : j ≤ S'.edge_length) : AlgebraicGeometry.Flat (F.coprod_map_def j hj) := by
  have hsq := coproduct_pullback_map_desc (F.reindex_pullback_morphism j hj) (F.truncation_morphism j hj)
    (S'.stage_map_to_Y_nash_blowing_up_tower j) (S'.coprod_inclusion_to_target h' j) (S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j))
    (S.coprod_inclusion_to_target h (F.reindex j)) F.away_localization_lift_localization_and_integral_closure (F.reindex_is_pullback j hj)
    (F.transition_square_is_pullback h h' j hj)
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat F.away_localization_lift_localization_and_integral_closure := F.flat_morphism_from_structure
  rw [F.coprod_map_unfold j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip homogeneous_lift_valuation_coefficient_matrix_encoding

theorem coprod_map_transition_pullback (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.tower_center_condition) (h' : S'.tower_center_condition)
    (j : ℕ) (hj : j ≤ S'.edge_length) :
    IsPullback (F.coprod_map_def j hj) ((S'.mk_tower_structure h').stratum_inclusion j)
      ((S.mk_tower_structure h).stratum_inclusion (F.reindex j)) F.away_localization_lift_localization_and_integral_closure := by
  have key := coproduct_pullback_map_desc (F.reindex_pullback_morphism j hj)
    (F.truncation_morphism j hj) (S'.stage_map_to_Y_nash_blowing_up_tower j) (S'.coprod_inclusion_to_target h' j)
    (S.stage_map_to_Y_nash_blowing_up_tower (F.reindex j)) (S.coprod_inclusion_to_target h (F.reindex j)) F.away_localization_lift_localization_and_integral_closure
    (F.reindex_is_pullback j hj) (F.transition_square_is_pullback h h' j hj)
  rw [S'.coprod_desc_identity h' j, S.coprod_desc_identity h (F.reindex j)] at key
  rw [F.coprod_map_unfold j hj]
  exact key

end flat_morphism_data

end ideal_sheaf_smooth_resolution

end
