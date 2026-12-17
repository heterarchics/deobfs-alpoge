import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.ideal_sheaf_resolution_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.divisor_cover_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem list_take_succ_cons_decompose {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem list_take_succ_eq_get_eq {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ h_intro_140 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (list_take_succ_cons_decompose 0 a b t₁ t₂ h_intro_140).1
  | succ j ih =>
    intro l₁ l₂ h_intro_140 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (list_take_succ_cons_decompose (j + 1) a b t₁ t₂ h_intro_140).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem list_take_succ_eq_get_eq_public {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (h_intro_140 : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  list_take_succ_eq_get_eq j l₁ l₂ h_intro_140 h₁ h₂

private theorem comap_map_reduce_commute {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    torsion_data.filter_non_top (l.map fun D => D.comap f) =
      torsion_data.filter_non_top ((torsion_data.filter_non_top l).map fun D => D.comap f) := by
  unfold torsion_data.filter_non_top
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem torsion_data.equivalent_non_top.reindex_T {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : torsion_data.equivalent_non_top E E') :
    torsion_data.equivalent_non_top (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [torsion_data.equivalent_non_top_iff] at h ⊢
  rw [comap_map_reduce_commute f E, comap_map_reduce_commute f E', h]

private theorem cons_preserves_equivalence {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : torsion_data.filter_non_top s = torsion_data.filter_non_top t) :
    torsion_data.filter_non_top (a :: s) = torsion_data.filter_non_top (a :: t) := by
  simp only [torsion_data.filter_non_top] at h
  simp only [torsion_data.filter_non_top]
  rw [List.filter_cons, List.filter_cons, h]

private theorem cons_cancels_equivalence {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : torsion_data.filter_non_top (a :: s) = torsion_data.filter_non_top (a :: t)) :
    torsion_data.filter_non_top s = torsion_data.filter_non_top t := by
  simp only [torsion_data.filter_non_top] at h
  simp only [torsion_data.filter_non_top]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem eraseIdx_preserves_equivalence {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      torsion_data.filter_non_top E = torsion_data.filter_non_top E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      torsion_data.filter_non_top (E.eraseIdx j) = torsion_data.filter_non_top (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h h_intro_140
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_intro_140
    | cons a s =>
      cases E' with
      | nil => simp at h_intro_140
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_intro_140
        obtain ⟨hab, -⟩ := h_intro_140
        subst hab
        exact cons_cancels_equivalence h
  | succ j ih =>
    intro E E' h h_intro_140
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_intro_140
    | cons a s =>
      cases E' with
      | nil => simp at h_intro_140
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_intro_140
        obtain ⟨hab, main_result_with_hypotheses_padic_matrix_lie_algebra⟩ := h_intro_140
        subst hab
        exact cons_preserves_equivalence (ih s t (cons_cancels_equivalence h) main_result_with_hypotheses_padic_matrix_lie_algebra)

theorem torsion_data.equivalent_non_top.eraseIdx_respects_relation {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top E E') (j : ℕ)
    (h_intro_140 : List.take (j + 1) E = List.take (j + 1) E') :
    torsion_data.equivalent_non_top (E.eraseIdx j) (E'.eraseIdx j) :=
  (torsion_data.equivalent_non_top_iff _ _).2
    (eraseIdx_preserves_equivalence j E E' ((torsion_data.equivalent_non_top_iff _ _).1 h) h_intro_140)

theorem surjective_of_pullback {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace ideal_sheaf_boundary_tower

private theorem comap_ker_inequality {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem comap_subscheme_morphism_exists {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (comap_ker_inequality h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (comap_ker_inequality h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def comap_subscheme_morphism {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (comap_subscheme_morphism_exists h D D' hD).choose

theorem comap_subscheme_morphism_commutes {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    comap_subscheme_morphism h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (comap_subscheme_morphism_exists h D D' hD).choose_spec.1

theorem comap_subscheme_morphism_comap_compat {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (comap_subscheme_morphism h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (comap_subscheme_morphism_exists h D D' hD).choose_spec.2 I₀

private theorem comap_list_map_commute {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (comap_subscheme_morphism h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [comap_subscheme_morphism_comap_compat h D D' hD I, ih]

theorem comap_preserves_relation {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : torsion_data.equivalent_non_top M' (M.map fun I => I.comap h)) :
    torsion_data.equivalent_non_top (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (comap_subscheme_morphism h D D' hD)) := by
  rw [← comap_list_map_commute h D D' hD M]
  exact hM.reindex_T D'.subschemeι

def boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' ideal_sheaf_vanishing_set I m})
    (Classical.propDecidable _)
    (fun base_result_concludes_main_package =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' ideal_sheaf_vanishing_set I m},
                is_open' := base_result_concludes_main_package } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem boundary_step_equals_boundary_ideal (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3
  split_ifs with h
  · exact boundary_ideal_sheaf_open_case T j hj h
  · exact boundary_ideal_sheaf_not_open_case T j hj h

structure resolution_inductive_hypotheses : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  smooth_comap_ideal_sheaf_sing_locus_pullback : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      ∀ m : ℕ, ideal_sheaf_vanishing_set (T.ideal.comap h) m = ⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal m
  subscheme_comap_is_pullback : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (comap_subscheme_morphism h D D' hD) D'.subschemeι D.subschemeι h
  smooth_pullback_base_change : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  good_hypotheses_3 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
          ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
          T.multiplicity_bound_torsion_data_pullback_tower →
          boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h →
            restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
              (restricted_ideal_at_boundary_j T j hj).comap h
  good_hypotheses_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
          ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
          T.multiplicity_bound_torsion_data_pullback_tower →
          boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h →
            torsion_data.equivalent_non_top
              (List.take (E'.length - 1)
                ((restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j)))
  good_hypotheses_4 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
          ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
            boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h

def boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (substitute_boundary_subscheme T j hj I₀ E₀).scheme :=
  comap_subscheme_morphism h (T.boundary.get ⟨j, hj⟩) D' hD

theorem boundary_pullback_is_pullback (hbc : resolution_inductive_hypotheses.{u}) (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.subscheme_comap_is_pullback _ _ h _ D' hD

theorem boundary_get_eq_comap (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_j_le_e : j < E'.length)
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary) :
    E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.pullback_structure Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    torsion_data.pullback_boundary T Y q h
  have h_take_eq : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [h_intro_140, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [list_take_succ_eq_get_eq_public E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j h_take_eq h_j_le_e hlen]
  simp

private theorem congr_arg_2 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 I m D = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 I m D' := by
  rw [hD]

theorem pullback_eq (T : torsion_data.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_j_le_e : j < E'.length) (hj' : j < (T.pullback_structure Y q h).boundary.length)
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
      boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.pullback_structure Y q h) j hj' := by
  have exists_index_x : E'.get ⟨j, h_j_le_e⟩ = ((T.pullback_structure Y q h).boundary).get ⟨j, hj'⟩ :=
    list_take_succ_eq_get_eq_public E' ((T.pullback_structure Y q h).boundary) j h_intro_140 h_j_le_e hj'
  rw [boundary_step_equals_boundary_ideal ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e,
    boundary_step_equals_boundary_ideal (T.pullback_structure Y q h) j hj']
  exact congr_arg_2 _ _ exists_index_x

theorem comap_ne_top_of_surjective (hbc : resolution_inductive_hypotheses.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (morphism_evaluation_at_points : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z morphism_evaluation_at_points

theorem ideal_pullback_eq_preimage (hbc : resolution_inductive_hypotheses.{u}) (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal m = ⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal m :=
  hbc.smooth_comap_ideal_sheaf_sing_locus_pullback T hV Y q h hq m

theorem pullback_eq_comap (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E') = (ideal_comap_identity T).comap h := by
  have h1 : ((T.pullback_structure Y q h).set_boundary E').ideal = (T.pullback_structure Y q h).ideal :=
    torsion_data.extend_ideal_eq (T.pullback_structure Y q h) E'
  have h2 : (T.pullback_structure Y q h).ideal = T.ideal.comap h :=
    torsion_data.pullback_ideal_2 T Y q h
  simp [ideal_comap_identity, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem eraseIdx_take_self {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem boundary_erase_preserved (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
    (h_j_le_e : j < E'.length) :
    torsion_data.equivalent_non_top
      (List.take (E'.length - 1)
        ((boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.pullback_structure Y q h).boundary : List Y.IdealSheafData) :=
    (torsion_data.pullback_boundary T Y q h).symm
  have h_equiv_non_top_4 : torsion_data.equivalent_non_top
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (torsion_data.equivalent_non_top_iff _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => torsion_data.filter_non_top l) hpb).trans
        ((torsion_data.equivalent_non_top_iff _ _).1 h_sup_le_sup))
  have h_take_eq : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    h_intro_140.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : torsion_data.filter_non_top (E'.eraseIdx j)
      = torsion_data.filter_non_top
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (torsion_data.equivalent_non_top_iff _ _).1 (h_equiv_non_top_4.symm.eraseIdx_respects_relation j h_take_eq)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have h_poly_coeff_nonneg : ((boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E')) : List Y.IdealSheafData)
      = E' :=
    (boundary_comap_identity_eq_self ((T.pullback_structure Y q h).set_boundary E')).trans
      (torsion_data.extend_boundary_eq (T.pullback_structure Y q h) E')
  have h_comap_eq_2 : List.take (E'.length - 1)
        (((boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) h_poly_coeff_nonneg).trans
      (eraseIdx_take_self E' j h_j_le_e)
  have h_complexity_eq : List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (boundary_comap_identity_eq_self T)).trans
      (eraseIdx_take_self T.boundary j hj)
  exact (torsion_data.equivalent_non_top_iff _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => torsion_data.filter_non_top l) h_comap_eq_2).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => torsion_data.filter_non_top l) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          torsion_data.filter_non_top
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) h_complexity_eq.symm))

theorem pullback_comap_eq (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists) (j : ℕ)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length)
    (hj' : j < (T.pullback_structure Y q h).boundary.length) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h :=
  (pullback_eq T j Y q h E' h_j_le_e hj' h_intro_140).trans
    (second_deriv_bound.good_hypotheses_implies T hV Y q h hq hV' j hj hj')

theorem of_comap_boundary (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists) (j : ℕ)
    (T : torsion_data.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses) (hj : j < T.boundary.length)
    (h_j_le_e : j < E'.length)
    (heq : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h) :
    normalized_blowup (𝟙 Y) ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h) := by
  rw [← heq]
  exact second_deriv_bound.boundary_divisor_property_ideal_sheaf_smooth_resolution_3 _ hV' j h_j_le_e

private theorem to_heq_of_eq (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) {S₁ S₂ : torsion_data.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).toblowup_sequence (L S₂).toblowup_sequence := by
  cases hS
  exact HEq.refl _

private theorem heq_congr_x {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : blowup_sequence X)
    {B₁ B₂ : blowup_sequence X'} (hB : HEq B₁ B₂) (h : morphism_respects_complexes φ B₁ B) :
    morphism_respects_complexes φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem top_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists) (n : ℕ)
    (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ)
    (hbc : resolution_inductive_hypotheses.{u}) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (hj : j < T.boundary.length) (hcs : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
    (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
    (dim_formula : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_25 : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length)
    (hcs' : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty)
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (hZ' : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = ⊤) :
    morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩)
        (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
      (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
      (L (boundary_step_default T j hj)).toblowup_sequence := by
  have hD : E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140
  have hpb : IsPullback
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      (E'.get ⟨j, h_j_le_e⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    boundary_pullback_is_pullback hbc T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
      (E'.get ⟨j, h_j_le_e⟩) hD
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD) :=
    hbc.smooth_pullback_base_change T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_j_le_e⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_j_le_e⟩).subschemeι h
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD) :=
    surjective_of_pullback (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      hpb.flip
  have hq₀ : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD) ≫ (boundary_step_default T j hj).stratum_inclusion
      = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q := by
    have key : comap_subscheme_morphism h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
          = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q := by
      rw [← Category.assoc, comap_subscheme_morphism_commutes, Category.assoc, hq]
    exact key
  have h_ideal_vanishes : ((boundary_step_default T j hj).ideal).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      = (ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E')).comap
          (E'.get ⟨j, h_j_le_e⟩).subschemeι := by
    rw [pullback_eq_comap T Y q h E']
    exact comap_subscheme_morphism_comap_compat h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD (ideal_comap_identity T)
  have h_pullback_struct : ((boundary_step_default T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        ((boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)
      = boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q) J
        ((boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)) h_ideal_vanishes
  have h_equiv_non_top_2 : torsion_data.equivalent_non_top
      (((boundary_step_default T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
          ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
          (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
            (E'.get ⟨j, h_j_le_e⟩) hD)).boundary)
      ((boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary) := by
    rw [torsion_data.pullback_boundary]
    exact (comap_preserves_relation h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD
      (List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j))
      (List.take (E'.length - 1)
        ((boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E')).eraseIdx j))
      (boundary_erase_preserved T j hj Y q h E' h_sup_le_sup h_intro_140 h_j_le_e)).symm
  have h_pullback_subscheme : (((boundary_step_default T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        ((boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)).good_hypotheses := by
    rw [h_pullback_struct]
    exact second_deriv_bound.multiplicity_bound_3 ((T.pullback_structure Y q h).set_boundary E') hV' h_comap_bound h_remainder_25 j h_j_le_e hZ'
  have pullback_boundary_2 : (((boundary_step_default T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        ((boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)).dim < n := by
    rw [h_pullback_struct]
    exact lt_of_lt_of_le
      (second_deriv_bound.recursive_step_dim_drops ((T.pullback_structure Y q h).set_boundary E') hV' hcs' j h_j_le_e
        (ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
        (boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E'))) dim_formula
  have log_bound := hL.h_inductive_step_4 (boundary_step_default T j hj)
    (second_deriv_bound.multiplicity_bound_3 T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
    (lt_of_lt_of_le (second_deriv_bound.recursive_step_dim_drops T hV hcs j hj (ideal_comap_identity T) (boundary_comap_identity T))
      hdim)
    (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩) hD)
    hq₀ ((boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary) h_equiv_non_top_2 h_pullback_subscheme pullback_boundary_2
  exact heq_congr_x _ _ (to_heq_of_eq L h_pullback_struct) log_bound

theorem nontrivial_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists) (n : ℕ)
    (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ)
    (hbc : resolution_inductive_hypotheses.{u}) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (hj : j < T.boundary.length) (hcs : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
    (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
    (dim_formula : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_25 : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length)
    (hcs' : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty)
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hZ' : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h) :
    morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h (E'.get ⟨j, h_j_le_e⟩)
        (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
      (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
      (L (boundary_step_with_provided_data T j hj)).toblowup_sequence := by
  have hD : E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140
  have boundary_ne_top_2 : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e ≠ ⊤ := by
    rw [hZ']
    exact comap_ne_top_of_surjective hbc h (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) morphism_evaluation_at_points
  have hpb : IsPullback
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD)
      (E'.get ⟨j, h_j_le_e⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    boundary_pullback_is_pullback hbc T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
      (E'.get ⟨j, h_j_le_e⟩) hD
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD) :=
    hbc.smooth_pullback_base_change T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_j_le_e⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_j_le_e⟩).subschemeι h
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD) :=
    surjective_of_pullback (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD)
      hpb.flip
  have hq₀ : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
        (E'.get ⟨j, h_j_le_e⟩) hD) ≫ (boundary_step_with_provided_data T j hj).stratum_inclusion
      = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q := by
    have key : comap_subscheme_morphism h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
          = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q := by
      rw [← Category.assoc, comap_subscheme_morphism_commutes, Category.assoc, hq]
    exact key
  have h_ideal_vanishes : ((boundary_step_with_provided_data T j hj).ideal).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)
      = (restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).comap
          (E'.get ⟨j, h_j_le_e⟩).subschemeι := by
    rw [hbc.good_hypotheses_3 T hV Y q h hq E' h_sup_le_sup j hj h_j_le_e h_intro_140 hV' hO hZ']
    exact comap_subscheme_morphism_comap_compat h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD (restricted_ideal_at_boundary_j T j hj)
  have h_pullback_struct : ((boundary_step_with_provided_data T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        ((boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)
      = boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q) J
        ((boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)) h_ideal_vanishes
  have h_equiv_non_top_2 : torsion_data.equivalent_non_top
      (((boundary_step_with_provided_data T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
          ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
          (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
            (E'.get ⟨j, h_j_le_e⟩) hD)).boundary)
      ((boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary) := by
    rw [torsion_data.pullback_boundary]
    exact (comap_preserves_relation h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD
      (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).eraseIdx j))
      (hbc.good_hypotheses_2 T hV Y q h hq E' h_sup_le_sup j hj h_j_le_e h_intro_140 hV' hO hZ')).symm
  have h_pullback_subscheme : (((boundary_step_with_provided_data T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        ((boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)).good_hypotheses := by
    rw [h_pullback_struct]
    exact second_deriv_bound.ih_statement ((T.pullback_structure Y q h).set_boundary E') hV' h_comap_bound h_remainder_25 j h_j_le_e boundary_ne_top_2
  have pullback_boundary_2 : (((boundary_step_with_provided_data T j hj).pullback_structure (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
          (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        ((boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary)).dim < n := by
    rw [h_pullback_struct]
    exact lt_of_lt_of_le
      (second_deriv_bound.recursive_step_dim_drops ((T.pullback_structure Y q h).set_boundary E') hV' hcs' j h_j_le_e
        (restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)
        (restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)) dim_formula
  have log_bound := hL.h_inductive_step_4 (boundary_step_with_provided_data T j hj)
    (second_deriv_bound.ih_statement T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
    (lt_of_lt_of_le
      (second_deriv_bound.recursive_step_dim_drops T hV hcs j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj))
      hdim)
    (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h (E'.get ⟨j, h_j_le_e⟩) hD)
    hq₀ ((boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).boundary) h_equiv_non_top_2 h_pullback_subscheme pullback_boundary_2
  exact heq_congr_x _ _ (to_heq_of_eq L h_pullback_struct) log_bound

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
