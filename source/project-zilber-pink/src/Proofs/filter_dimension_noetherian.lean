import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma filter_set_subset_of_base {W : Set A} (hW : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma filter_closed_under_intersection {Y Z : Set A} (hY : ring_like_structure_on_relation X 𝓕 Y) (one_point_weighted_sum_probabilistic_independence_bounds : ring_like_structure_on_relation X 𝓕 Z) :
    ring_like_structure_on_relation X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma filter_finite_union_decomposition (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) :
    ring_like_structure_on_relation X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, fun W hW h_irreducible_dim3 => ?_⟩
    rcases hW.2.2 _ _ hc.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation h_irreducible_dim3 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma filter_set_finite_decomposition (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) (W : Set A) (hW : ring_like_structure_on_relation X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra kernel_nonzero
  obtain ⟨Y, ⟨h_continuous_ext, hY⟩, exists_orthogonal_nilpotent_element⟩ := hN.wf
    {Y | ring_like_structure_on_relation X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, kernel_nonzero⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | h_second_5
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, ring_like_structure_on_relation X 𝓕 Y₁ → ring_like_structure_on_relation X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨h_continuous_ext, h_second_5, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, ring_like_structure_on_relation X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds map_eq_target
    by_contra hno
    have hle := exists_orthogonal_nilpotent_element ⟨filter_closed_under_intersection h_continuous_ext one_point_weighted_sum_probabilistic_independence_bounds, hno⟩ Set.inter_subset_left
    exact map_eq_target fun x hx => (hle hx).2
  obtain ⟨h_cell_lifting, hf₁, obtain_extra_2, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨h_cover_exists, hf₂, d_bound, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨h_cell_lifting ∪ h_cover_exists, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(obtain_extra_2 D hD).1, (obtain_extra_2 D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(d_bound D hD).1, (d_bound D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma filter_maximal_subsets_finite_cover (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) (W : Set A) (hW : ring_like_structure_on_relation X 𝓕 W) :
    {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := filter_set_finite_decomposition hN W hW
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ D ∈ 𝒟, ring_like_structure_on_relation X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY h_defect_bound => ?_⟩
    obtain ⟨D, hD', h_finite_union_decomp⟩ := (filter_finite_union_decomposition hN 𝒟 hf nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation).2 Y hY.1
      (he ▸ hY.2)
    exact h_finite_union_decomp.trans (hM.2 hD' (h_defect_bound.trans h_finite_union_decomp))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', h_det_eq_d⟩ := (filter_finite_union_decomposition hN 𝒟 hf nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation).2 M hM.1.1
      (he ▸ hM.1.2)
    have h_mult_jacobian : D ⊆ M := hM.2 (hD D hD') h_det_eq_d
    exact (Set.Subset.antisymm h_det_eq_d h_mult_jacobian) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, h_mult_jacobian, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, h_mult_jacobian hxD⟩

private lemma filter_dimension_bdd_above (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) (W : Set A) : BddAbove (irreducible_chain_indices X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, s_comp_c_eq⟩
  exact ⟨c, hc, fun i => ⟨(s_comp_c_eq i).1, filter_set_subset_of_base (s_comp_c_eq i).1.1⟩⟩

private lemma dim_monotone (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (filter_dimension_bdd_above hN W') fun _ ⟨c, hc, s_comp_c_eq⟩ =>
    ⟨c, hc, fun i => ⟨(s_comp_c_eq i).1, (s_comp_c_eq i).2.trans h⟩⟩

private lemma filter_dim_is_greatest (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    IsGreatest (irreducible_chain_indices X 𝓕 W) (dim X 𝓕 W) := by
  have kernel_nonzero : (irreducible_chain_indices X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem kernel_nonzero (filter_dimension_bdd_above hN W), fun _ hm => le_csSup (filter_dimension_bdd_above hN W) hm⟩

private lemma filter_dim_strict_increase {W W' : Set A} {n : ℕ} (hn : n ∈ irreducible_chain_indices X 𝓕 W)
    (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ irreducible_chain_indices X 𝓕 W' := by
  obtain ⟨c, hc, s_comp_c_eq⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (s_comp_c_eq k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(s_comp_c_eq k).1, (s_comp_c_eq k).2.trans h.subset⟩

private lemma filter_dim_strictly_increasing (hN : filter_structure_irreducible_component_dimension_3 X 𝓕) {W W' : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W)
    (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (filter_dimension_bdd_above hN W') (filter_dim_strict_increase (filter_dim_is_greatest hN hW).1 hW' h))

theorem filter_dim_main_theorem : height_bound_implications := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => filter_closed_under_intersection, filter_maximal_subsets_finite_cover hN,
    filter_finite_union_decomposition hN, fun _ _ => dim_monotone hN,
    fun _ hW => ⟨filter_dim_is_greatest hN hW, fun _ hW' => filter_dim_strictly_increasing hN hW hW'⟩⟩

end matrix_quadratic_form_bounds.F
