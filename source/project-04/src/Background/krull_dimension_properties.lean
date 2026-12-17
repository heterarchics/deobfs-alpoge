import Mathlib
import Background.scheme_dim_torsion_data

universe u v

open TopologicalSpace AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

open Order in
private theorem krull_dim_as_sup_of_chain_length {Z : Type*} [TopologicalSpace Z] :
    topologicalKrullDim Z =
      ⨆ p : LTSeries (IrreducibleCloseds Z), (p.length : WithBot ℕ∞) := rfl

private def irreducible_closed_extend_from_closed_subset {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) : IrreducibleCloseds X :=
  ⟨Subtype.val '' a.1, a.2.image _ continuous_subtype_val.continuousOn,
    hY.isClosedMap_subtype_val _ a.3⟩

private theorem extend_coe_eq_image {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((irreducible_closed_extend_from_closed_subset hY a : IrreducibleCloseds X) : Set X) = Subtype.val '' (a : Set ↥Y) := rfl

private theorem extend_coe_subset_Y {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((irreducible_closed_extend_from_closed_subset hY a : IrreducibleCloseds X) : Set X) ⊆ Y := by
  rw [extend_coe_eq_image]
  rintro x ⟨y, -, rfl⟩
  exact y.2

private theorem extend_strict_mono {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : IsClosed Y) : StrictMono (irreducible_closed_extend_from_closed_subset hY) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, extend_coe_eq_image, extend_coe_eq_image]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : Subtype.val '' (a : Set ↥Y) = Subtype.val '' (b : Set ↥Y) := by
      rw [← extend_coe_eq_image hY a, ← extend_coe_eq_image hY b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h1))

private theorem exists_irreducible_component_containing {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsIrreducible s) :
    ∃ C : Set X, C ∈ irreducibleComponents X ∧ IsIrreducible C ∧ IsClosed C ∧ s ⊆ C := by
  obtain ⟨t, ht, hst, hmax⟩ := exists_preirreducible s hs.2
  have t_is_irreducible : IsIrreducible t := ⟨hs.1.mono hst, ht⟩
  have htc : closure t = t := hmax (closure t) ht.closure subset_closure
  exact ⟨t, ⟨t_is_irreducible, fun u hu htu => le_of_eq (hmax u hu.2 htu)⟩, t_is_irreducible,
    closure_eq_iff_isClosed.mp htc, hst⟩

private theorem irreducible_closeds_nonempty {Z : Type u} [TopologicalSpace Z] (z : Z) :
    Nonempty (IrreducibleCloseds Z) :=
  ⟨⟨closure {z}, ⟨⟨z, subset_closure rfl⟩, isPreirreducible_singleton.closure⟩,
    isClosed_closure⟩⟩

open Order in
theorem krull_dim_strictly_decreases_on_closed_subspace
    {X : Type u} [TopologicalSpace X] (Y : Set X) (hY : IsClosed Y) (kernel_nonzero : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim X < ⊤) :
    topologicalKrullDim ↥Y < topologicalKrullDim X := by
  have key : ∀ p : LTSeries (IrreducibleCloseds ↥Y),
      (((p.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    intro p
    obtain ⟨q, q_exists_2, h_q_exists_3⟩ :
        ∃ q : LTSeries (IrreducibleCloseds X),
          q.length = p.length ∧ q.last = irreducible_closed_extend_from_closed_subset hY p.last :=
      ⟨p.map (irreducible_closed_extend_from_closed_subset hY) (extend_strict_mono hY), rfl, rfl⟩
    obtain ⟨C, h_image_in_r, irreducible_map, h_is_closed_10, hsub⟩ := exists_irreducible_component_containing q.last.2
    have h_support_subset_2 : ((q.last : IrreducibleCloseds X) : Set X)
        ⊆ ((⟨C, irreducible_map, h_is_closed_10⟩ : IrreducibleCloseds X) : Set X) := hsub
    have hlt : q.last < (⟨C, irreducible_map, h_is_closed_10⟩ : IrreducibleCloseds X) := by
      refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp h_support_subset_2) ?_
      intro h
      refine hcomp C h_image_in_r ?_
      have hc : ((⟨C, irreducible_map, h_is_closed_10⟩ : IrreducibleCloseds X) : Set X) ⊆ Y := by
        rw [← h, h_q_exists_3]
        exact extend_coe_subset_Y hY p.last
      exact hc
    have hs1 : (q.snoc (⟨C, irreducible_map, h_is_closed_10⟩ : IrreducibleCloseds X) hlt).length = q.length + 1 := rfl
    have pfaffian_as_determinant_of_submatrix : (q.snoc (⟨C, irreducible_map, h_is_closed_10⟩ : IrreducibleCloseds X) hlt).length = p.length + 1 := by
      omega
    have h1 : ((q.snoc (⟨C, irreducible_map, h_is_closed_10⟩ : IrreducibleCloseds X) hlt).length : WithBot ℕ∞)
        ≤ ⨆ r : LTSeries (IrreducibleCloseds X), (r.length : WithBot ℕ∞) :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds X) => (r.length : WithBot ℕ∞)) _
    rw [pfaffian_as_determinant_of_submatrix] at h1
    rw [krull_dim_as_sup_of_chain_length, WithBot.coe_natCast]
    exact h1
  obtain ⟨y_is_nonzero, hy0⟩ := kernel_nonzero
  obtain ⟨a0⟩ := irreducible_closeds_nonempty (⟨y_is_nonzero, hy0⟩ : ↥Y)
  have hp0 : (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    key ⟨0, fun _ => a0, fun i => i.elim0⟩
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    intro hb
    rw [hb] at hp0
    exact WithBot.coe_ne_bot (le_bot_iff.mp hp0)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have e_ne_top : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp e_ne_top
  have hD : topologicalKrullDim X = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← he, ← hN]
  rw [hD] at hp0
  have hN1 : 1 ≤ N := by
    have h2 := WithBot.coe_le_coe.mp hp0
    exact_mod_cast h2
  have hbound : (⨆ p : LTSeries (IrreducibleCloseds ↥Y), (p.length : WithBot ℕ∞))
      ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
    refine iSup_le fun p => ?_
    show ((p.length : ℕ) : WithBot ℕ∞) ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞)
    have hk := key p
    rw [hD] at hk
    have h3 : p.length + 1 ≤ N := by
      have h2 := WithBot.coe_le_coe.mp hk
      exact_mod_cast h2
    have h4 : p.length ≤ N - 1 := by omega
    rw [← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)
  have h5 : N - 1 < N := by omega
  have reduction_coordinate_height_dichotomy : (((N - 1 : ℕ)) : ℕ∞) < ((N : ℕ) : ℕ∞) := by exact_mod_cast h5
  rw [krull_dim_as_sup_of_chain_length (Z := ↥Y), hD]
  exact lt_of_le_of_lt hbound (WithBot.coe_lt_coe.mpr reduction_coordinate_height_dichotomy)

private def irreducible_closed_map_under_homeomorphism {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) : IrreducibleCloseds Y :=
  ⟨e '' a.1, a.2.image e e.continuous.continuousOn, e.isClosedMap _ a.3⟩

private theorem homeo_map_coe_eq_image {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) :
    ((irreducible_closed_map_under_homeomorphism e a : IrreducibleCloseds Y) : Set Y) = e '' (a : Set X) := rfl

private theorem homeomorphism_preserves_krull_dim_monotone {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : StrictMono (irreducible_closed_map_under_homeomorphism e) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, homeo_map_coe_eq_image, homeo_map_coe_eq_image]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : e '' (a : Set X) = e '' (b : Set X) := by
      rw [← homeo_map_coe_eq_image e a, ← homeo_map_coe_eq_image e b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr e.injective h1))

open Order in
private theorem homeomorphism_krull_dim_le {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [krull_dim_as_sup_of_chain_length (Z := X), krull_dim_as_sup_of_chain_length (Z := Y)]
  refine iSup_le fun p => ?_
  have h := le_iSup (fun r : LTSeries (IrreducibleCloseds Y) => (r.length : WithBot ℕ∞))
    (p.map (irreducible_closed_map_under_homeomorphism e) (homeomorphism_preserves_krull_dim_monotone e))
  exact h

theorem homeomorphism_krull_dim_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (homeomorphism_krull_dim_le e) (homeomorphism_krull_dim_le e.symm)

private theorem withBot_nat_infinity_strictMono {a b : WithBot ℕ∞} (h : a < b) (hb : b < ⊤) :
    withbot_enat_to_nat_succ a < withbot_enat_to_nat_succ b := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe n =>
    have hn : n ≠ ⊤ := by
      rintro rfl
      exact lt_irrefl _ hb
    induction a using WithBot.recBotCoe with
    | bot =>
      rw [withbot_enat_to_nat_bot_eq_zero, withbot_enat_to_nat_coe_eq]
      omega
    | coe m =>
      have hmn : m < n := WithBot.coe_lt_coe.mp h
      have hm : m ≠ ⊤ := ne_top_of_lt hmn
      obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hm
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hn
      subst hM
      subst hN
      rw [withbot_enat_to_nat_coe_eq, withbot_enat_to_nat_coe_eq]
      have hMN : M < N := by exact_mod_cast hmn
      have e1 : ((M : ℕ∞)).toNat = M := by simp
      have e2 : ((N : ℕ∞)).toNat = N := by simp
      omega

theorem scheme_krull_dim_lt_implies_dim_lt (Z X : Scheme.{u})
    (h : topologicalKrullDim ↥Z < topologicalKrullDim ↥X)
    (hfin : topologicalKrullDim ↥X < ⊤) :
    scheme_dim Z < scheme_dim X := withBot_nat_infinity_strictMono h hfin

theorem closed_subscheme_homeomorphic_krull_dim_lt (X Z : Scheme.{u}) (Y : Set ↥X)
    (hY : IsClosed Y) (kernel_nonzero : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents ↥X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim ↥X < ⊤)
    (e : ↥Z ≃ₜ ↥Y) :
    scheme_dim Z < scheme_dim X := by
  have h := krull_dim_strictly_decreases_on_closed_subspace Y hY kernel_nonzero hcomp
    hfin
  refine scheme_krull_dim_lt_implies_dim_lt Z X ?_ hfin
  rw [homeomorphism_krull_dim_eq e]
  exact h

end ideal_sheaf_smooth_resolution
