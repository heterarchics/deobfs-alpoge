import Mathlib
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

section Perm

variable {X : Scheme.{u}} {k : Type u} [Field k]

private def shift_nat_succ_at_zero (f : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else f (i - 1) + 1

private def list_perm_index_map (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

private theorem injective_shift_helper_preserves_injectivity {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (shift_nat_succ_at_zero f) := by
  intro i i' hii
  simp only [shift_nat_succ_at_zero] at hii
  by_cases h1 : i = 0
  · by_cases h2 : i' = 0
    · omega
    · rw [if_pos h1, if_neg h2] at hii
      omega
  · by_cases h2 : i' = 0
    · rw [if_neg h1, if_pos h2] at hii
      omega
    · rw [if_neg h1, if_neg h2] at hii
      have h3 : f (i - 1) = f (i' - 1) := by omega
      have h4 := hf h3
      omega

private theorem list_perm_index_map_injective : Function.Injective list_perm_index_map := by
  intro i i' hii
  simp only [list_perm_index_map] at hii
  split_ifs at hii <;> omega

private theorem perm_implies_injective_index_embedding {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, l'[i]? = l[f i]? := by
  induction hp with
  | nil => exact ⟨id, Function.injective_id, fun i => by simp⟩
  | cons _b _hq ih =>
      obtain ⟨f, hfinj, h_inductive_5⟩ := ih
      refine ⟨shift_nat_succ_at_zero f, injective_shift_helper_preserves_injectivity hfinj, ?_⟩
      intro i
      simp only [shift_nat_succ_at_zero]
      by_cases h1 : i = 0
      · subst h1
        simp
      · rw [if_neg h1]
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using h_inductive_5 j
  | swap _u _v _t =>
      refine ⟨list_perm_index_map, list_perm_index_map_injective, ?_⟩
      intro i
      simp only [list_perm_index_map]
      by_cases h1 : i = 0
      · subst h1
        simp
      · by_cases h2 : i = 1
        · subst h2
          simp
        · rw [if_neg h1, if_neg h2]
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
          simp
  | trans h_aux_6 h_trans_2 ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hg₁⟩ := ih₁
      obtain ⟨f₂, hf₂, hg₂⟩ := ih₂
      refine ⟨fun i => f₁ (f₂ i), ?_, ?_⟩
      · intro i i' hii
        exact hf₂ (hf₁ hii)
      · intro i
        rw [hg₂ i]
        exact hg₁ (f₂ i)

theorem ideal_sheaf_data_pointwise_perm_invariant (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E') (x : X)
    (hE : locally_split_by_chart p E x) : locally_split_by_chart p E' x := by
  obtain ⟨f, hfinj, h_inductive_5⟩ := perm_implies_injective_index_embedding h
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.elim_2
  have hflt : ∀ i, i < E'.length → f i < E.length := by
    intro i hi
    by_contra hcon
    have hnone : E[f i]? = none := List.getElem?_eq_none (by omega)
    have hg := h_inductive_5 i
    rw [hnone, List.getElem?_eq_getElem hi] at hg
    exact Option.some_ne_none _ hg
  have v_le_bound_expr : ∀ (i : ℕ) (hi : i < E'.length), E'[i]'hi = E[f i]'(hflt i hi) := by
    intro i hi
    have hg := h_inductive_5 i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hflt i hi)] at hg
    exact Option.some.inj hg
  refine intro_2 ⟨U, hxU, m, c, fun i => a (f i), ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    exact hfinj (h1 (f i) (hflt i hi) (f j) (hflt j hj) t hti main_theorem_conjugation_vanishing)
  · intro i hi ha
    rw [v_le_bound_expr i hi]
    exact h2 (f i) (hflt i hi) ha
  · intro i hi t ht
    rw [v_le_bound_expr i hi]
    exact h3 (f i) (hflt i hi) t ht

theorem ideal_sheaf_data_global_perm_invariant (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hE : tale_covering_condition p E) : tale_covering_condition p E' := by
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, hpos⟩ := (tale_covering_condition_iff p E).mp hE
  exact (tale_covering_condition_iff p E').mpr
    ⟨fun D hD => aeval_homogeneous_scaling_span_integrality_transcendence D (h.mem_iff.mpr hD), fun x => ideal_sheaf_data_pointwise_perm_invariant p h x (hpos x)⟩

private theorem perm_implies_bounded_injective_index_map {α : Type*} {l l' : List α} (dg_deg_bot_eq : l.Perm l') :
    ∃ g : ℕ → ℕ,
      (∀ i, i < l'.length → g i < l.length) ∧
      (∀ i, i < l'.length → l[g i]? = l'[i]?) ∧
      (∀ i i', i < l'.length → i' < l'.length → g i = g i' → i = i') := by
  induction dg_deg_bot_eq with
  | nil =>
    refine ⟨id, fun i hi => ?_, fun i hi => ?_, fun i i' hi _ _ => ?_⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
  | cons _x _hp ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨G, h_min_spec, h_q_2⟩ : ∃ G : ℕ → ℕ, G 0 = 0 ∧ ∀ j, G (j + 1) = g j + 1 := by
      refine ⟨fun i => if i = 0 then 0 else g (i - 1) + 1, by simp, fun j => ?_⟩
      simp
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [h_min_spec]
        simp only [List.length_cons]
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h_gj_eq_zero := hg1 j (by simp only [List.length_cons] at hi; omega)
        rw [h_q_2 j]
        simp only [List.length_cons]
        omega
    · by_cases h0 : i = 0
      · subst h0
        rw [h_min_spec, List.getElem?_cons_zero, List.getElem?_cons_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [h_q_2 j, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hg2 j (by simp only [List.length_cons] at hi; omega)
    · by_cases h0 : i = 0
      · by_cases k_nonneg : i' = 0
        · rw [h0, k_nonneg]
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h0, h_min_spec, h_q_2 j'] at he
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases k_nonneg : i' = 0
        · rw [k_nonneg, h_min_spec, h_q_2 j] at he
          omega
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h_q_2 j, h_q_2 j'] at he
          have j_eq_j_prime := hg3 j j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hi'; omega) (by omega)
          omega
  | swap _a _b h_swap_case =>
    obtain ⟨G, h_min_spec, wronskian_valuation_bounds, h_q_2⟩ :
        ∃ G : ℕ → ℕ, G 0 = 0 + 1 ∧ G (0 + 1) = 0 ∧ ∀ j, G (j + 1 + 1) = j + 1 + 1 := by
      refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, by simp, by simp,
        fun j => ?_⟩
      simp
    have h_iso : ∀ n, G (G n) = n := by
      intro n
      by_cases h0 : n = 0
      · subst h0
        rw [h_min_spec, wronskian_valuation_bounds]
      · by_cases h1 : n = 0 + 1
        · subst h1
          rw [wronskian_valuation_bounds, h_min_spec]
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [h_q_2 j, h_q_2 j]
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [h_min_spec]
        simp only [List.length_cons]
        omega
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [wronskian_valuation_bounds]
          simp only [List.length_cons]
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          simp only [List.length_cons] at hi
          rw [h_q_2 j]
          simp only [List.length_cons]
          omega
    · by_cases h0 : i = 0
      · subst h0
        rw [h_min_spec, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.getElem?_cons_zero]
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [wronskian_valuation_bounds, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          rw [h_q_2 j, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    · rw [← h_iso i, he, h_iso i']
  | trans h_trans trans_step ih₁ ih₂ =>
    obtain ⟨g₁, hA1, hA2, coeff_map_2⟩ := ih₁
    obtain ⟨g₂, hB1, etale_lifting_3, p_adic_instances⟩ := ih₂
    refine ⟨fun i => g₁ (g₂ i), fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · exact hA1 (g₂ i) (hB1 i hi)
    · exact (hA2 (g₂ i) (hB1 i hi)).trans (etale_lifting_3 i hi)
    · exact p_adic_instances i i' hi hi' (coeff_map_2 (g₂ i) (g₂ i') (hB1 i hi) (hB1 i' hi') he)

theorem ideal_sheaf_data_pairing_perm_invariant (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) : locally_generated_by_chart p Z E' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := perm_implies_bounded_injective_index_map h
  have heq : ∀ (i : ℕ) (hi : i < E'.length), E[g i]'(hg1 i hi) = E'[i]'hi := by
    intro i hi
    have hh := hg2 i hi
    rw [List.getElem?_eq_getElem (hg1 i hi), List.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := morphism_evaluation_at_points x hx
  refine ⟨U, hxU, m, c, fun i => a (g i), S, ?_, ?_, ?_, h4⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    exact hg3 i j hi hj (h1 (g i) (hg1 i hi) (g j) (hg1 j hj) t hti main_theorem_conjugation_vanishing)
  · intro i hi hnone
    rw [← heq i hi]
    exact h2 (g i) (hg1 i hi) hnone
  · intro i hi t hti
    rw [← heq i hi]
    exact h3 (g i) (hg1 i hi) t hti

end Perm

section Pushforward

variable {P : Scheme.{u}}

private theorem ker_ideal_equals_ring_hom_ker {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f]
    (V : B.affineOpens) :
    f.ker.ideal V = RingHom.ker (f.appLE (V : B.Opens) (f ⁻¹ᵁ (V : B.Opens)) le_rfl).hom := by
  simp only [Scheme.Hom.appLE_eq_app]
  simp

private theorem appLE_kernel_well_defined {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens)
    {V₁ V₂ : A.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ f ⁻¹ᵁ W) (e₂ : V₂ ≤ f ⁻¹ᵁ W) :
    RingHom.ker (f.appLE W V₁ e₁).hom = RingHom.ker (f.appLE W V₂ e₂).hom := by
  subst h
  rfl

theorem subscheme_ker_ideal_comap (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    {U : P.Opens} (hU : IsAffineOpen U) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, subscheme_preimage_of_affine_open_is_affine_open H hU⟩) := by
  have quasi_compact_8 : QuasiCompact Z.subschemeι := inferInstance
  have quasi_compact_inst_2 : QuasiCompact (Z.subschemeι ≫ H.subschemeι) := inferInstance
  have hopen : (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U
      = Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) :=
    Scheme.Hom.comp_preimage ..
  have hle : Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)
      ≤ (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U := le_of_eq hopen.symm
  have h1 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      RingHom.ker ((Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle).hom :=
    (ker_ideal_equals_ring_hom_ker (Z.subschemeι ≫ H.subschemeι) ⟨U, hU⟩).trans
      (appLE_kernel_well_defined (Z.subschemeι ≫ H.subschemeι) U hopen le_rfl hle)
  have h2 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, subscheme_preimage_of_affine_open_is_affine_open H hU⟩ =
      RingHom.ker (Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl).hom :=
    (congrArg (fun I : H.subscheme.IdealSheafData =>
        I.ideal ⟨H.subschemeι ⁻¹ᵁ U, subscheme_preimage_of_affine_open_is_affine_open H hU⟩)
      (Scheme.IdealSheafData.ker_subschemeι Z)).symm.trans
      (ker_ideal_equals_ring_hom_ker Z.subschemeι
        ⟨H.subschemeι ⁻¹ᵁ U, subscheme_preimage_of_affine_open_is_affine_open H hU⟩)
  have hcomp : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl ≫
      Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl
      = (Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle := by
    simp only [Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2, ← hcomp, CommRingCat.hom_comp]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

private theorem app_composition_commutes {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (x : Γ(C, U)) :
    ((f ≫ g).app U).hom x = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x) := rfl

private theorem subscheme_inclusion_vanishes_on_ideal {P : Scheme.{u}} (H : P.IdealSheafData)
    (U : P.affineOpens) (x : Γ(P, U.1)) (hx : x ∈ H.ideal U) :
    (H.subschemeι.app U.1).hom x = 0 := by
  have existence_special_eigenvector : (H.subschemeι.app U.1).hom x
      = (H.subschemeObjIso U).inv.hom (Ideal.Quotient.mk (H.ideal U) x) :=
    congrArg (fun g => CommRingCat.Hom.hom g x) (Scheme.IdealSheafData.subschemeι_app H U)
  rw [existence_special_eigenvector, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem ideal_sheaf_data_le_composite_kernel (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData) :
    H ≤ (Z.subschemeι ≫ H.subschemeι).ker := by
  simp only [Scheme.Hom.ker]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  simp only [RingHom.mem_ker]
  rw [app_composition_commutes Z.subschemeι H.subschemeι U.1 x,
    subscheme_inclusion_vanishes_on_ideal H U x hx]
  exact map_zero _

variable {k : Type u} [Field k]

theorem kernel_ideal_span_insert (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData) {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : tale_chart_data p U n) (j₀ : Fin n) (S : Finset (Fin n))
    (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {j₀})
    (morphism_evaluation_at_points : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, subscheme_preimage_of_affine_open_is_affine_open H hU⟩ =
      Ideal.span
        ((fun j : Fin n =>
          (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j)) ''
            (S : Set (Fin n)))) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.span (c.mv_polynomial_var_image '' ((insert j₀ S : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have happ : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl = H.subschemeι.app U := by
    rw [Scheme.Hom.appLE_eq_app]
  have hsurj : Function.Surjective (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
    rw [happ]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩
  have hcomap : Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ⊥
      = H.ideal ⟨U, hU⟩ := by
    rw [happ, ← RingHom.ker_eq_comap_bot]
    exact Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
  have h_cost : H.ideal ⟨U, hU⟩ = Ideal.span {c.mv_polynomial_var_image j₀} := by
    rw [c.ideal_sheaf_data_span hU H {j₀} hH, Finset.coe_singleton, Set.image_singleton]
  have key := subscheme_ker_ideal_comap H Z hU
  rw [morphism_evaluation_at_points] at key
  have h_zero_locus_prop : ((fun j : Fin n =>
        (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j)) ''
          (S : Set (Fin n)))
      = (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.mv_polynomial_var_image '' (S : Set (Fin n))) :=
    (Set.image_image _ _ _).symm
  have is_unit_preserved_under_ring_map : Ideal.map (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin n))))
      = Ideal.span ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.mv_polynomial_var_image '' (S : Set (Fin n)))) :=
    Ideal.map_span _ _
  rw [key, h_zero_locus_prop, ← is_unit_preserved_under_ring_map, Ideal.comap_map_of_surjective _ hsurj, hcomap, h_cost,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
  exact le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

end Pushforward

section represents

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem affine_covering_number_unique (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : x ∈ U) {m m' : ℕ} (c : tale_chart_data p U m) (c' : tale_chart_data p U m') : m = m' := by
  let inst_field : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let poly_alg_instance : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let algebra_instance_2 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_scalar_tower_12 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.chart_scalar_tower
  have scalar_tower_inst_2 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.chart_scalar_tower
  have formally_etale_4 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  have h_formally_etale_2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.chart_algebra_formally_etale hU
  have h_nontrivial : Nontrivial Γ(X, U) :=
    RingHom.domain_nontrivial (X.presheaf.germ U x hx).hom
  have h1 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m)) :=
    Module.finrank_eq_card_basis (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U))
  have h2 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m')) :=
    Module.finrank_eq_card_basis (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m')) Γ(X, U))
  have h3 : Fintype.card (ULift.{u} (Fin m)) = Fintype.card (ULift.{u} (Fin m')) :=
    h1.symm.trans h2
  simpa using h3

end represents

section section_name_20

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem subscheme_covering_dim_shift (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData)
    [AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p)]
    {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : tale_chart_data p U n) (j₁ : Fin n)
    (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {j₁})
    {V : H.subscheme.Opens} (_hV : IsAffineOpen V) {m' : ℕ}
    (c' : tale_chart_data (H.subschemeι ≫ p) V m')
    (y : H.subscheme) (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    m' + 1 = n := by
  have y_in_invertible_opens : y ∈ (H.subschemeι ⁻¹ᵁ U) ⊓ V := ⟨hyU, hyV⟩
  obtain ⟨W, prod_pow_in_set, hy_witness, h_prod_bound_3⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.subscheme.isBasis_affineOpens y_in_invertible_opens
  have hW : IsAffineOpen W := prod_pow_in_set
  have padic_val_bound : W ≤ H.subschemeι ⁻¹ᵁ U := le_trans h_prod_bound_3 inf_le_left
  have h_card_sum_2 : W ≤ V := le_trans h_prod_bound_3 inf_le_right
  have key := affine_covering_number_unique (H.subschemeι ≫ p) hW y hy_witness
    ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {j₁} hH).restrict_embedding_to_smaller_subalgebra padic_val_bound) (c'.restrict_embedding_to_smaller_subalgebra h_card_sum_2)
  have hcard : ({j₁} : Finset (Fin n)).card = 1 := Finset.card_singleton j₁
  have hlt : (j₁ : ℕ) < n := j₁.isLt
  omega

def ideal_sheaf_data_kernel_condition (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData) : Prop :=
  ∀ x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support,
    ∃ (U : P.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n)
      (j₀ : Fin n) (approximation_step_frobenius_approximation_convergence : ℕ → Option (Fin n)) (S : Finset (Fin n)),
      ideal_sheaf_data_restrict H U = c.pullback_ideal {j₀} ∧
      (∀ i, ∀ hi : i < N.length, approximation_step_frobenius_approximation_convergence i = none → ideal_sheaf_data_restrict (N[i]'hi) U = ⊤) ∧
      (∀ i, ∀ hi : i < N.length, ∀ j : Fin n, approximation_step_frobenius_approximation_convergence i = some j →
        ideal_sheaf_data_restrict (N[i]'hi) U = c.pullback_ideal {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        approximation_step_frobenius_approximation_convergence i = some j → approximation_step_frobenius_approximation_convergence i' = some j → i = i') ∧
      Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, subscheme_preimage_of_affine_open_is_affine_open H hU⟩ =
        Ideal.span
          ((fun j : Fin n =>
            (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j)) ''
              (S : Set (Fin n)))

private theorem presheaf_map_composition_compat_ideal_sheaf_smooth_resolution_2 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, X₁.presheaf_map_eq_of_opens_eq (g₁ ≫ g₂) g₃]

private theorem appLE_compatibility {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (U : Y₁.Opens)
    {A B : X₁.Opens} (e : A ≤ f ⁻¹ᵁ U) (e' : B ≤ f ⁻¹ᵁ U) (hAB : A ≤ B) :
    f.appLE U A e = f.appLE U B e' ≫ X₁.presheaf.map (homOfLE hAB).op := by
  have h1 : f.appLE U A e = f.app U ≫ X₁.presheaf.map (homOfLE e).op := rfl
  have h2 : f.appLE U B e' = f.app U ≫ X₁.presheaf.map (homOfLE e').op := rfl
  rw [h1, h2]
  exact (presheaf_map_composition_compat_ideal_sheaf_smooth_resolution_2 (f.app U) (homOfLE e').op (homOfLE hAB).op (homOfLE e).op).symm

private theorem appLE_top_iso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact X₁.presheaf_map_eq_of_opens_eq _ _

private theorem appLE_open_morphism_compat {X₁ Y₁ : Scheme.{u}} (V : X₁.Opens)
    (g : V.toScheme ⟶ Y₁) {W : V.toScheme.Opens} (e1 : W ≤ V.ι ⁻¹ᵁ V)
    (e2 : W ≤ g ⁻¹ᵁ (⊤ : Y₁.Opens)) (x : Γ(Y₁, ⊤)) :
    (V.ι.appLE V W e1).hom (V.topIso.hom.hom (g.appTop.hom x))
      = (g.appLE ⊤ W e2).hom x := by
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have ha : V.ι.appLE V W e1
      = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [appLE_compatibility V.ι V e1 htop le_top, appLE_top_iso_inv V htop]
  have hb : g.appLE (⊤ : Y₁.Opens) W e2
      = g.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    have h1 : g.appLE (⊤ : Y₁.Opens) W e2
        = g.appTop ≫ V.toScheme.presheaf.map (homOfLE e2).op := rfl
    rw [h1]
    exact congrArg (fun z => g.appTop ≫ z) (V.toScheme.presheaf_map_eq_of_opens_eq _ _)
  rw [ha, hb]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Iso.hom_inv_id_apply]

private theorem ofIdealTop_ideal_top_eq_id {Y : Scheme.{u}} [IsAffine Y] (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Y⟩ = J := by
  simp

private theorem appLE_coord_compat {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ} (c : tale_chart_data q U m)
    {W : U.toScheme.Opens} (e1 : W ≤ U.ι ⁻¹ᵁ U)
    (e2 : W ≤ c.map ⁻¹ᵁ (⊤ : (affine_space_scheme K m).Opens)) (j : Fin m) :
    (U.ι.appLE U W e1).hom (c.mv_polynomial_var_image j)
      = (c.map.appLE ⊤ W e2).hom
          (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin m))) := by
  rw [tale_chart_data.eq_algebraMap_X]
  exact appLE_open_morphism_compat U c.map e1 e2 _

private theorem ideal_sheaf_data_from_span {X₁ : Scheme.{u}} {K : Type u}
    [Field K] {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ}
    (c : tale_chart_data q U m) (hU : IsAffineOpen U) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : I.ideal ⟨U, hU⟩ = Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin m)))) :
    ideal_sheaf_data_restrict I U = c.pullback_ideal S := by
  have h_is_affine : IsAffine (affine_space_scheme K m) := inferInstance
  have hypothesis_name : (coordinate_ideal_sheaf_data K m S).ideal ⟨⊤, isAffineOpen_top (affine_space_scheme K m)⟩
      = Ideal.span ((fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) '' (S : Set (Fin m))) := by
    rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3]
    exact ofIdealTop_ideal_top_eq_id _
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro W
  have htop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro y _
    exact y.2
  have h_finset_exists : (W.1 : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := le_trans le_top htop
  have continuous_val_set : (W.1 : U.toScheme.Opens) ≤ c.map ⁻¹ᵁ (⊤ : (affine_space_scheme K m).Opens) := by
    intro y _
    trivial
  show (I.comap U.ι).ideal W = ((coordinate_ideal_sheaf_data K m S).comap c.map).ideal W
  rw [I.comap_ideal_eq_ideal_map_restrict U.ι ⟨U, hU⟩ W h_finset_exists,
    (coordinate_ideal_sheaf_data K m S).comap_ideal_eq_ideal_map_restrict c.map
      ⟨⊤, isAffineOpen_top (affine_space_scheme K m)⟩ W continuous_val_set,
    h, hypothesis_name, Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact appLE_coord_compat c h_finset_exists continuous_val_set j

theorem kernel_support_covered_by_list (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData) (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    (h_condition_5 : ideal_sheaf_data_kernel_condition p H N Z) :
    locally_generated_by_chart p (Z.subschemeι ≫ H.subschemeι).ker N := by
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, approximation_step_frobenius_approximation_convergence, S, h1, h2, h3, h4, h5⟩ := h_condition_5 x hx
  refine ⟨U, hxU, n, c, approximation_step_frobenius_approximation_convergence, insert j₀ S, ?_, h2, h3, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    exact h4 i j hi hj t hti main_theorem_conjugation_vanishing
  · exact ideal_sheaf_data_from_span c hU _ (insert j₀ S)
      (kernel_ideal_span_insert p H Z hU c j₀ S h1 h5)

private theorem support_point_ideal_proper {Y : Scheme.{u}} (I : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) (hx : x ∈ I.support) :
    I.ideal ⟨V, hV⟩ ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y : I.subscheme, I.subschemeι.base y = x := by
    have hxs : x ∈ (I.support : Set Y) := hx
    have hxr : x ∈ Set.range I.subschemeι.base := by simpa using hxs
    exact hxr
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by
    show I.subschemeι.base y ∈ V
    rw [hy]
    exact hxV
  have hnt : Nontrivial Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    RingHom.domain_nontrivial (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV).hom
  intro htop
  have existence_of_differentiable_determinant_function : RingHom.ker (I.subschemeι.app V).hom = I.ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app I ⟨V, hV⟩
  have h_pair_in_s_2 : (1 : Γ(Y, V)) ∈ RingHom.ker (I.subschemeι.app V).hom := by
    rw [existence_of_differentiable_determinant_function, htop]
    exact Submodule.mem_top
  have house_zero_eq_zero_house_function_and_theta_polynomials : (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) = 0 := by
    have h' := RingHom.mem_ker.mp h_pair_in_s_2
    rwa [map_one] at h'
  exact one_ne_zero house_zero_eq_zero_house_function_and_theta_polynomials

private theorem ideal_sheaf_top_on_affine_open {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : ideal_sheaf_data_restrict I V = ⊤) :
    I.ideal ⟨V, hV⟩ = ⊤ := by
  have h_affine_open_4 : IsAffine V.toScheme := hV
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have key := I.comap_ideal_eq_ideal_map_restrict V.ι ⟨V, hV⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ htop
  rw [appLE_top_iso_inv V htop] at key
  have h' : I.comap V.ι = ⊤ := h
  rw [h'] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  rw [Ideal.eq_top_iff_one]
  have house_one_le_one_house_function_and_theta_polynomials : (1 : Γ(V.toScheme, ⊤)) ∈ Ideal.map V.topIso.inv.hom (I.ideal ⟨V, hV⟩) := by
    rw [← key]
    exact Submodule.mem_top
  have hsurj : Function.Surjective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hinj : Function.Injective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨a, haI, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ :=
    (Ideal.mem_map_iff_of_surjective _ hsurj).mp house_one_le_one_house_function_and_theta_polynomials
  have imaginary_part_inequality : a = 1 := hinj (by rw [bilinear_form_add_left_pointwise_product_bilinear_shift, map_one])
  exact imaginary_part_inequality ▸ haI

private theorem section_top_restriction_top {Y : Scheme.{u}} (I : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : ideal_sheaf_data_restrict I U = ⊤) : ideal_sheaf_data_restrict I V = ⊤ := by
  have e1 : I.comap V.ι = (I.comap U.ι).comap (Y.homOfLE hVU) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  have h' : I.comap U.ι = ⊤ := h
  show I.comap V.ι = ⊤
  rw [e1, h']
  simp

private theorem ideal_sheaf_data_restrict_to_smaller_open {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U V : X₁.Opens} (hVU : V ≤ U) {m : ℕ}
    (c : tale_chart_data q U m) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : ideal_sheaf_data_restrict I U = c.pullback_ideal S) :
    ideal_sheaf_data_restrict I V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S := by
  have h' : I.comap U.ι = (coordinate_ideal_sheaf_data K m S).comap c.map := by
    rw [← ideal_sheaf_data_restrict_eq_comap, h, tale_chart_data.pullback_ideal_eq]
  rw [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq, tale_chart_data.tale_chart_restrict_map_eq,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

private theorem x_s_mul_r_in_span_x_j_implies_r_in_span_x_j {σ : Type u} {K : Type u} [Field K]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ K)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := by
  classical
  obtain ⟨ψ, h_fixes, h_ring_hom, psi_eq_inj_map⟩ : ∃ ψ : MvPolynomial σ K →+* MvPolynomial σ K,
      (∀ a : K, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
        (fun i : σ => if i = j then (0 : MvPolynomial σ K) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have mv_poly_x : (MvPolynomial.X j : MvPolynomial σ K)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_fixes]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [h_ring_hom, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr mv_poly_x).symm
      · rw [psi_eq_inj_map i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, h_ring_hom, zero_mul]
  rw [map_mul, psi_eq_inj_map s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_psi_inclusion_eq : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_psi_inclusion_eq, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem quotient_x_s_mul_cancel {σ : Type u} {K : Type u} [Field K] {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (x_s_mul_r_in_span_x_j_implies_r_in_span_x_j hjs (a' - b') h)

private theorem etale_lift_ideal_membership {pair_type_of_A_F A : Type u} [CommRing pair_type_of_A_F] [CommRing A]
    {f : pair_type_of_A_F →+* A} (hf : f.Etale) (I : Ideal pair_type_of_A_F) (w : pair_type_of_A_F)
    (hw : ∀ a b : pair_type_of_A_F ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    quotient_map_preserves_etale hf I
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let alg_instance_3 : Algebra (pair_type_of_A_F ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have chart_etale_instance : Algebra.Etale (pair_type_of_A_F ⧸ I) (A ⧸ Ideal.map f I) := hg
  have quotient_flat_instance : Module.Flat (pair_type_of_A_F ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (pair_type_of_A_F ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have smul_regular_quotient_2 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have aeval_scaling_homogeneous_norm_and_integral_dependence : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    exact hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (smul_regular_quotient_2 aeval_scaling_homogeneous_norm_and_integral_dependence)

private theorem affine_chart_span_is_top {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {V : X₁.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : tale_chart_data q V m) {j s : Fin m} (hjs : j ≠ s)
    (hmem : c.mv_polynomial_var_image s ∈ Ideal.span {c.mv_polynomial_var_image j}) :
    Ideal.span {c.mv_polynomial_var_image j} = (⊤ : Ideal Γ(X₁, V)) := by
  classical
  have h_ideal_map_6 : Ideal.map c.away_localization_ring_hom
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
      = Ideal.span {c.mv_polynomial_var_image j} := by
    rw [Ideal.map_span, Set.image_singleton, c.eval_ring_hom_X_maps_to_coord]
  have h_j_comp_u : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) K ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => quotient_x_s_mul_cancel h_j_comp_u a b h
  have hx' : c.away_localization_ring_hom (MvPolynomial.X (ULift.up s)) * 1
      ∈ Ideal.map c.away_localization_ring_hom
        (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}) := by
    rw [h_ideal_map_6, c.eval_ring_hom_X_maps_to_coord, mul_one]
    exact hmem
  have hfin := etale_lift_ideal_membership (c.chart_algebra_etale hV)
    (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
    (MvPolynomial.X (ULift.up s)) hu 1 hx'
  rw [h_ideal_map_6] at hfin
  exact (Ideal.eq_top_iff_one _).mpr hfin

theorem smooth_ker_composition [CharZero k] (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : tale_covering_condition p (H :: N))
    (ideal_ne_top : locally_generated_by_chart (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι))
    (h_condition_5 : ideal_sheaf_data_kernel_condition p H N Z) :
    locally_generated_by_chart p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  classical
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, approximation_step_frobenius_approximation_convergence, S, h1, h2, h3, h4, h5⟩ := h_condition_5 x hx
  obtain ⟨-, h_pos_n⟩ := (tale_covering_condition_iff p (H :: N)).mp hN
  have approx_ne_j0 : ∀ i : ℕ, i < N.length → approximation_step_frobenius_approximation_convergence i ≠ some j₀ := by
    intro i hi h_mem_18
    obtain ⟨U', h_x_in_u, m', c', a', coeff_zero_injective, h_twisted_none, h_exists_26⟩ := (h_pos_n x).elim_2
    obtain ⟨V, h_decomp_component, hxV, h_approx_bound_11⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
        (show x ∈ U ⊓ U' from ⟨hxU, h_x_in_u⟩)
    have hV : IsAffineOpen V := h_decomp_component
    have hVU : V ≤ U := le_trans h_approx_bound_11 inf_le_left
    have hVU' : V ≤ U' := le_trans h_approx_bound_11 inf_le_right
    have restrict_eq_2 : ideal_sheaf_data_restrict (N[i]'hi) U = ideal_sheaf_data_restrict H U := by
      rw [h3 i hi j₀ h_mem_18, h1]
    have h_sheaf_restrict_eq_2 : ideal_sheaf_data_restrict (N[i]'hi) V = ideal_sheaf_data_restrict H V :=
      ideal_sheaf_localization_agree hVU restrict_eq_2
    have h_k_ne_zero : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨V, hV⟩ ≠ ⊤ :=
      support_point_ideal_proper _ hV hxV hx
    have h_proper_2 : H.ideal ⟨V, hV⟩ ≠ ⊤ := by
      intro htop
      have hle := ideal_sheaf_data_le_composite_kernel H Z ⟨V, hV⟩
      rw [htop] at hle
      exact h_k_ne_zero (top_le_iff.mp hle)
    have hlen0 : 0 < (H :: N).length := by simp
    have h_lt_succ : i + 1 < (H :: N).length := by simpa using hi
    cases base_result_concludes_main_package : a' 0 with
    | none =>
      have h_disjoint_2 : ideal_sheaf_data_restrict H U' = ⊤ := by simpa using h_twisted_none 0 hlen0 base_result_concludes_main_package
      exact h_proper_2 (ideal_sheaf_top_on_affine_open H hV
        (section_top_restriction_top H hVU' h_disjoint_2))
    | some t₀ =>
      cases successor_case : a' (i + 1) with
      | none =>
        have norm_tendsto_at_top : ideal_sheaf_data_restrict (N[i]'hi) U' = ⊤ := by
          simpa using h_twisted_none (i + 1) h_lt_succ successor_case
        have h_le_top : ideal_sheaf_data_restrict (N[i]'hi) V = ⊤ := section_top_restriction_top _ hVU' norm_tendsto_at_top
        rw [h_sheaf_restrict_eq_2] at h_le_top
        exact h_proper_2 (ideal_sheaf_top_on_affine_open H hV h_le_top)
      | some t₁ =>
        have kernel_nonzero : t₀ ≠ t₁ := by
          intro h_intro_20
          have h_val_bound_17 := coeff_zero_injective 0 hlen0 (i + 1) h_lt_succ t₀ base_result_concludes_main_package (by rw [successor_case, h_intro_20])
          exact absurd h_val_bound_17 (by omega)
        have ideal_sheaf_restrict_eq : ideal_sheaf_data_restrict H U' = c'.pullback_ideal {t₀} := by
          simpa using h_exists_26 0 hlen0 t₀ base_result_concludes_main_package
        have h_restrict_eq : ideal_sheaf_data_restrict (N[i]'hi) U' = c'.pullback_ideal {t₁} := by
          simpa using h_exists_26 (i + 1) h_lt_succ t₁ successor_case
        have ideal_sheaf_restrict : ideal_sheaf_data_restrict H V = (c'.restrict_embedding_to_smaller_subalgebra hVU').pullback_ideal {t₀} :=
          ideal_sheaf_data_restrict_to_smaller_open hVU' c' H {t₀} ideal_sheaf_restrict_eq
        have h_global_pres : ideal_sheaf_data_restrict H V = (c'.restrict_embedding_to_smaller_subalgebra hVU').pullback_ideal {t₁} := by
          rw [← h_sheaf_restrict_eq_2]
          exact ideal_sheaf_data_restrict_to_smaller_open hVU' c' (N[i]'hi) {t₁} h_restrict_eq
        have hA : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.restrict_embedding_to_smaller_subalgebra hVU').mv_polynomial_var_image t₀} := by
          simpa using (c'.restrict_embedding_to_smaller_subalgebra hVU').ideal_sheaf_data_span hV H {t₀} ideal_sheaf_restrict
        have hB : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.restrict_embedding_to_smaller_subalgebra hVU').mv_polynomial_var_image t₁} := by
          simpa using (c'.restrict_embedding_to_smaller_subalgebra hVU').ideal_sheaf_data_span hV H {t₁} h_global_pres
        have hmem : (c'.restrict_embedding_to_smaller_subalgebra hVU').mv_polynomial_var_image t₁
            ∈ Ideal.span {(c'.restrict_embedding_to_smaller_subalgebra hVU').mv_polynomial_var_image t₀} := by
          rw [← hA, hB]
          exact Ideal.mem_span_singleton_self _
        exact h_proper_2 (hA.trans (affine_chart_span_is_top hV (c'.restrict_embedding_to_smaller_subalgebra hVU') kernel_nonzero hmem))
  obtain ⟨a, ha0, map_6⟩ : ∃ a : ℕ → Option (Fin n), a 0 = some j₀ ∧ ∀ i, a (i + 1) = approximation_step_frobenius_approximation_convergence i :=
    ⟨fun i => if i = 0 then some j₀ else approximation_step_frobenius_approximation_convergence (i - 1), if_pos rfl, fun i => by
      show (if i + 1 = 0 then some j₀ else approximation_step_frobenius_approximation_convergence (i + 1 - 1)) = approximation_step_frobenius_approximation_convergence i
      rw [if_neg (by omega : ¬ (i + 1 = 0)), Nat.add_sub_cancel]⟩
  refine ⟨U, hxU, n, c, a, insert j₀ S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have heq : j₀ = t := by
          rw [ha0] at hti
          exact Option.some.inj hti
        rw [map_6 j'] at main_theorem_conjugation_vanishing
        rw [← heq] at main_theorem_conjugation_vanishing
        exact absurd main_theorem_conjugation_vanishing (approx_ne_j0 j' (by simpa using hj))
    | succ i' =>
      cases j with
      | zero =>
        have heq : j₀ = t := by
          rw [ha0] at main_theorem_conjugation_vanishing
          exact Option.some.inj main_theorem_conjugation_vanishing
        rw [map_6 i'] at hti
        rw [← heq] at hti
        exact absurd hti (approx_ne_j0 i' (by simpa using hi))
      | succ j' =>
        rw [map_6 i'] at hti
        rw [map_6 j'] at main_theorem_conjugation_vanishing
        have hij := h4 i' j' (by simpa using hi) (by simpa using hj) t hti main_theorem_conjugation_vanishing
        omega
  · intro i hi hn
    cases i with
    | zero =>
      rw [ha0] at hn
      exact absurd hn (by simp)
    | succ i' =>
      rw [map_6 i'] at hn
      have hi' : i' < N.length := by simpa using hi
      simpa using h2 i' hi' hn
  · intro i hi t ht
    cases i with
    | zero =>
      have heq : j₀ = t := by
        rw [ha0] at ht
        exact Option.some.inj ht
      rw [← heq]
      simpa using h1
    | succ i' =>
      rw [map_6 i'] at ht
      have hi' : i' < N.length := by simpa using hi
      simpa using h3 i' hi' t ht
  · exact ideal_sheaf_data_from_span c hU _ (insert j₀ S)
      (kernel_ideal_span_insert p H Z hU c j₀ S h1 h5)

end section_name_20

end ideal_sheaf_smooth_resolution
