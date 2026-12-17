import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def group_action_on_set_orbit_closure_filter (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def finiteness_under_action (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, ring_like_structure_on_relation X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, ring_like_structure_on_relation X 𝓕 (a γ '' W)

private lemma group_action_preserves_subset (h : group_action_on_set_orbit_closure_filter a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma action_inverse_cancels_orbit_closure_filter (h : group_action_on_set_orbit_closure_filter a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma action_image_subset_orbit_closure_filter (h : group_action_on_set_orbit_closure_filter a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact group_action_preserves_subset h hγ (hW hτ)

private lemma action_inverse_image_left (h : group_action_on_set_orbit_closure_filter a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => action_inverse_cancels_orbit_closure_filter h hγ (hW hτ)

private lemma action_inverse_image_right (h : group_action_on_set_orbit_closure_filter a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := action_inverse_image_left h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma subset_of_union_orbits (h : group_action_on_set_orbit_closure_filter a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ theta_image_set a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma orbit_monotone_irreducible_component_dimension_3 {W W' : Set A} (hW : W ⊆ W') : theta_image_set a Γ W ⊆ theta_image_set a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma orbit_closure_subset_of_invariant (h : group_action_on_set_orbit_closure_filter a Γ X) {W : Set A} (hW : W ⊆ X) : theta_image_set a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact group_action_preserves_subset h hγ (hW hτ)

private lemma orbit_closure_idempotent_orbit_closure_filter (h : group_action_on_set_orbit_closure_filter a Γ X) {W : Set A} (hW : W ⊆ X) :
    theta_image_set a Γ (theta_image_set a Γ W) = theta_image_set a Γ W := by
  refine subset_antisymm ?_ (subset_of_union_orbits h (orbit_closure_subset_of_invariant h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma orbit_closure_image_eq_orbit_closure_filter (h : group_action_on_set_orbit_closure_filter a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    theta_image_set a Γ (a γ '' W) = theta_image_set a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (group_action_preserves_subset h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, action_inverse_cancels_orbit_closure_filter h hγ (hW hτ)]

private lemma orbit_closure_as_union_orbit_closure_filter (W : Set A) : theta_image_set a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma orbit_closure_union_orbit_closure_filter (Y Z : Set A) : theta_image_set a Γ (Y ∪ Z) = theta_image_set a Γ Y ∪ theta_image_set a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma orbit_closure_empty_orbit_closure_filter : theta_image_set a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma filter_set_subset_of_base {W : Set A} (hW : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma filter_finite_covering (hempty : ring_like_structure_on_relation X 𝓕 ∅)
    (hunion : ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ring_like_structure_on_relation X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation).2 hsub
  clear nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
    obtain ⟨h1, h2⟩ := ih fun Z one_point_weighted_sum_probabilistic_independence_bounds => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Z (mem_insert_of_mem _ one_point_weighted_sum_probabilistic_independence_bounds)
    have hY := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, sep_implies_finite⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ one_point_weighted_sum_probabilistic_independence_bounds, sep_implies_finite⟩

private lemma star_filter_monotone {W W' : Set A} (hW : W ⊆ W') : irreducible_chain_indices X 𝓕 W ⊆ irreducible_chain_indices X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma filter_downward_closed_nat {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ irreducible_chain_indices X 𝓕 W) :
    m ∈ irreducible_chain_indices X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma filter_image_preservation (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (a γ '' W) := by
  have w_subset_x := filter_set_subset_of_base hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY one_point_weighted_sum_probabilistic_independence_bounds hsub => ?_⟩
  have w_subset_union : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := action_inverse_cancels_orbit_closure_filter h hγ (w_subset_x hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z one_point_weighted_sum_probabilistic_independence_bounds).2 _ hγ') w_subset_union with hWY | sep_implies_finite
  · exact Or.inl ((image_mono hWY).trans (action_inverse_image_right h hγ (filter_set_subset_of_base hY)).subset)
  · exact Or.inr ((image_mono sep_implies_finite).trans (action_inverse_image_right h hγ (filter_set_subset_of_base one_point_weighted_sum_probabilistic_independence_bounds)).subset)

private lemma star_filter_image_subset (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : irreducible_chain_indices X 𝓕 (a γ '' W) ⊆ irreducible_chain_indices X 𝓕 W := by
  rintro n ⟨c, hc, s_comp_c_eq⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have c_le_x : ∀ i, c i ⊆ X := fun i => (s_comp_c_eq i).2.trans (action_image_subset_orbit_closure_filter h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨filter_image_preservation h hfin hγ' (s_comp_c_eq i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (action_inverse_image_right h hγ (c_le_x i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := action_inverse_image_right h hγ (c_le_x j)
  · exact (image_mono (s_comp_c_eq i).2).trans (action_inverse_image_left h hγ hW).subset

private lemma filter_orbit_closure (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (hfin : finiteness_under_action a Γ X 𝓕) {W : Set A}
    (hW : ring_like_structure_on_relation X 𝓕 W) : ring_like_structure_on_relation X 𝓕 (theta_image_set a Γ W) := by
  rw [orbit_closure_as_union_orbit_closure_filter]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma filter_orbit_covering (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (hfin : finiteness_under_action a Γ X 𝓕)
    {Z W : Set A} (one_point_weighted_sum_probabilistic_independence_bounds : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Z) (hW : ring_like_structure_on_relation X 𝓕 W) (hZW : Z ⊆ theta_image_set a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, ring_like_structure_on_relation X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation).2 Z one_point_weighted_sum_probabilistic_independence_bounds (by rwa [← orbit_closure_as_union_orbit_closure_filter])
  exact ⟨γ, hγ, hY⟩

private lemma star_filter_orbit_closure_eq (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X)
    (hfin : finiteness_under_action a Γ X 𝓕) {Z : Set A} (one_point_weighted_sum_probabilistic_independence_bounds : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Z) :
    irreducible_chain_indices X 𝓕 (theta_image_set a Γ Z) = irreducible_chain_indices X 𝓕 Z := by
  refine Subset.antisymm ?_ (star_filter_monotone (subset_of_union_orbits h (filter_set_subset_of_base one_point_weighted_sum_probabilistic_independence_bounds.1)))
  rintro n ⟨c, hc, h_intro_33⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    filter_orbit_covering n1 hno hfin (h_intro_33 (Fin.last n)).1 one_point_weighted_sum_probabilistic_independence_bounds.1 (h_intro_33 (Fin.last n)).2
  exact star_filter_image_subset h hfin hγ (filter_set_subset_of_base one_point_weighted_sum_probabilistic_independence_bounds.1)
    ⟨c, hc, fun i => ⟨(h_intro_33 i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma orbit_map_preserves_strict_inclusion (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X)
    (hfin : finiteness_under_action a Γ X 𝓕) {Y Z : Set A} (hY : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y) (one_point_weighted_sum_probabilistic_independence_bounds : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Z)
    (map_eq_target : Y ⊂ Z) : theta_image_set a Γ Y ⊂ theta_image_set a Γ Z := by
  refine lt_of_le_of_ne (orbit_monotone_irreducible_component_dimension_3 map_eq_target.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z one_point_weighted_sum_probabilistic_independence_bounds map_eq_target
  have hc : irreducible_chain_indices X 𝓕 Y = irreducible_chain_indices X 𝓕 Z := by
    rw [← star_filter_orbit_closure_eq n1 hno h hfin hY, ← star_filter_orbit_closure_eq n1 hno h hfin one_point_weighted_sum_probabilistic_independence_bounds, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma orbit_closure_in_fixed_filter (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    is_irreducible_component_irreducible_component_dimension_3 X 𝓕' (theta_image_set a Γ W) := by
  have w_subset_x := filter_set_subset_of_base hW.1
  refine ⟨(h_psi_prop_3 _).2 ⟨filter_orbit_closure n1 hno hfin hW.1, orbit_closure_idempotent_orbit_closure_filter h w_subset_x⟩,
    hW.2.1.mono (subset_of_union_orbits h w_subset_x), ?_⟩
  intro Y Z hY one_point_weighted_sum_probabilistic_independence_bounds hsub
  rw [h_psi_prop_3] at hY one_point_weighted_sum_probabilistic_independence_bounds
  rcases hW.2.2 Y Z hY.1 one_point_weighted_sum_probabilistic_independence_bounds.1 ((subset_of_union_orbits h w_subset_x).trans hsub) with hWY | sep_implies_finite
  · left
    rw [← hY.2]
    exact orbit_monotone_irreducible_component_dimension_3 hWY
  · right
    rw [← one_point_weighted_sum_probabilistic_independence_bounds.2]
    exact orbit_monotone_irreducible_component_dimension_3 sep_implies_finite

private lemma exists_preimage_under_gamma (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {W' : Set A}
    (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕' W') :
    ∃ Y, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ theta_image_set a Γ Y = W' := by
  obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hst⟩ := (h_psi_prop_3 W').1 hW'.1
  have ring_like_empty : ring_like_structure_on_relation X 𝓕' ∅ := (h_psi_prop_3 ∅).2 ⟨hno.empty, orbit_closure_empty_orbit_closure_filter⟩
  have h_union_ring_like : ∀ Y Z, ring_like_structure_on_relation X 𝓕' Y → ring_like_structure_on_relation X 𝓕' Z → ring_like_structure_on_relation X 𝓕' (Y ∪ Z) := fun Y Z hY one_point_weighted_sum_probabilistic_independence_bounds => by
    rw [h_psi_prop_3] at hY one_point_weighted_sum_probabilistic_independence_bounds ⊢
    exact ⟨hno.union _ _ hY.1 one_point_weighted_sum_probabilistic_independence_bounds.1, by rw [orbit_closure_union_orbit_closure_filter, hY.2, one_point_weighted_sum_probabilistic_independence_bounds.2]⟩
  obtain ⟨h_cover, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  set exists_graded_projections := {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W') Y}
  have log_height_div : ∀ Y ∈ exists_graded_projections, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (theta_image_set a Γ '' exists_graded_projections) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, h_eval_nonzero_3⟩ := hx
    exact ⟨theta_image_set a Γ Y, mem_image_of_mem _ hY, subset_of_union_orbits h (filter_set_subset_of_base (log_height_div Y hY).1.1) h_eval_nonzero_3⟩
  have aeval_gen_zero : ∀ Y' ∈ theta_image_set a Γ '' exists_graded_projections, ring_like_structure_on_relation X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (h_psi_prop_3 _).2 ⟨filter_orbit_closure n1 hno hfin (log_height_div Y hY).1.1,
      orbit_closure_idempotent_orbit_closure_filter h (filter_set_subset_of_base (log_height_div Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, h_exists_24⟩ :=
    filter_finite_covering ring_like_empty h_union_ring_like hW' (h_cover.image _) aeval_gen_zero hsub
  refine ⟨Y, (log_height_div Y hY).1, Subset.antisymm ?_ h_exists_24⟩
  calc theta_image_set a Γ Y ⊆ theta_image_set a Γ W' := orbit_monotone_irreducible_component_dimension_3 (log_height_div Y hY).2
    _ = W' := hst

private lemma refined_subset_lifts_to_finer (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {W' V : Set A}
    (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕' W') (hV : ring_like_structure_on_relation X 𝓕 V)
    (hsub : W' ⊆ theta_image_set a Γ V) : ∃ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W ⊆ V ∧ theta_image_set a Γ W = W' := by
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩ := exists_preimage_under_gamma h_psi_prop_3 n1 hno h hfin hW'
  have h_subset_5 := filter_set_subset_of_base one_point_weighted_sum_probabilistic_independence_bounds.1
  obtain ⟨γ, hγ, h_proper_analytic_3⟩ := filter_orbit_covering n1 hno hfin one_point_weighted_sum_probabilistic_independence_bounds hV ((subset_of_union_orbits h h_subset_5).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, filter_image_preservation h hfin hγ' one_point_weighted_sum_probabilistic_independence_bounds, ?_, orbit_closure_image_eq_orbit_closure_filter h hγ' h_subset_5⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono h_proper_analytic_3
    _ = V := action_inverse_image_left h hγ (filter_set_subset_of_base hV)

private lemma strict_subset_increases_dim (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {W' V' : Set A}
    (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕' W')
    (hV' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := exists_preimage_under_gamma h_psi_prop_3 n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := refined_subset_lifts_to_finer h_psi_prop_3 n1 hno h hfin hW' hY.1 hWV.subset
  have kernel_nonzero : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, kernel_nonzero⟩)
  unfold dim at hlt ⊢
  rwa [star_filter_orbit_closure_eq n1 hno h hfin hW, star_filter_orbit_closure_eq n1 hno h hfin hY]

private lemma dim_invariant_under_gamma_closure (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {W : Set A}
    (hW : theta_image_set a Γ W ⊆ W) :
    irreducible_chain_indices X 𝓕' W = irreducible_chain_indices X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, s_comp_c_eq⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      strict_subset_increases_dim h_psi_prop_3 n1 hno h hfin (s_comp_c_eq i).1 (s_comp_c_eq j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, h_continuous_ext⟩ := exists_preimage_under_gamma h_psi_prop_3 n1 hno h hfin (s_comp_c_eq (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← h_continuous_ext, star_filter_orbit_closure_eq n1 hno h hfin hY]
    have hYW : Y ⊆ W := (subset_of_union_orbits h (filter_set_subset_of_base hY.1)).trans (h_continuous_ext ▸ (s_comp_c_eq _).2)
    refine filter_downward_closed_nat (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact star_filter_monotone hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, s_comp_c_eq⟩
    exact ⟨fun i => theta_image_set a Γ (c i),
      fun i j hij => orbit_map_preserves_strict_inclusion n1 hno h hfin (s_comp_c_eq i).1 (s_comp_c_eq j).1 (hc hij),
      fun i => ⟨orbit_closure_in_fixed_filter h_psi_prop_3 n1 hno h hfin (s_comp_c_eq i).1, (orbit_monotone_irreducible_component_dimension_3 (s_comp_c_eq i).2).trans hW⟩⟩

private lemma dim_gamma_image_equals_dim (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) : dim X 𝓕' (theta_image_set a Γ W) = dim X 𝓕 W := by
  have w_subset_x := filter_set_subset_of_base hW.1
  unfold dim
  rw [dim_invariant_under_gamma_closure h_psi_prop_3 n1 hno h hfin (orbit_closure_idempotent_orbit_closure_filter h w_subset_x).subset,
    star_filter_orbit_closure_eq n1 hno h hfin hW]

private lemma group_action_preserves_dimension (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (star_filter_image_subset h hfin hγ hW) ?_
  have := star_filter_image_subset (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (action_image_subset_orbit_closure_filter h hγ hW)
  rwa [action_inverse_image_left h hγ hW] at this

private lemma quotient_dim_preserved (h_psi_prop_3 : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W)
    (n1 : height_bound_implications) (hno : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : group_action_on_set_orbit_closure_filter a Γ X) (hfin : finiteness_under_action a Γ X 𝓕)
    {is_toric_image_set nullstellensatz_hyp : Set A → Prop}
    (h_nullstellensatz_inv : ∀ S, is_toric_image_set S → ∀ γ ∈ Γ, is_toric_image_set (a γ '' S))
    (iff_characterization_2 : ∀ S', nullstellensatz_hyp S' ↔ ∃ S, is_toric_image_set S ∧ S' = theta_image_set a Γ S) (hs : least_witness_exists X 𝓕 is_toric_image_set) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) : codimension_irreducible_component_dimension_3 X 𝓕' nullstellensatz_hyp (theta_image_set a Γ W) = codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W := by
  have w_subset_x := filter_set_subset_of_base hW.1
  have h_set_eq_singleton : {n | ∃ S', nullstellensatz_hyp S' ∧ theta_image_set a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', term_xooohm, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (iff_characterization_2 S').1 hS'
      have h_span_eq_germ_submodule := hs.1 S hS
      obtain ⟨γ, hγ, h_tau_3⟩ :=
        filter_orbit_covering n1 hno hfin hW h_span_eq_germ_submodule.1 ((subset_of_union_orbits h w_subset_x).trans term_xooohm)
      exact ⟨a γ '' S, h_nullstellensatz_inv S hS γ hγ, h_tau_3, by
        rw [group_action_preserves_dimension h hfin hγ (filter_set_subset_of_base h_span_eq_germ_submodule.1), dim_gamma_image_equals_dim h_psi_prop_3 n1 hno h hfin h_span_eq_germ_submodule]⟩
    · rintro ⟨S, hS, h_tau_3, rfl⟩
      exact ⟨theta_image_set a Γ S, (iff_characterization_2 _).2 ⟨S, hS, rfl⟩, orbit_monotone_irreducible_component_dimension_3 h_tau_3,
        dim_gamma_image_equals_dim h_psi_prop_3 n1 hno h hfin (hs.1 S hS)⟩
  unfold codimension_irreducible_component_dimension_3
  rw [h_set_eq_singleton, dim_gamma_image_equals_dim h_psi_prop_3 n1 hno h hfin hW]

end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.dimension_axiom_system_implies_main_conclusion : matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3 := by
  intro n1 A G _ a Γ X 𝓕 𝓕' is_toric_image_set nullstellensatz_hyp hno h hfin h_psi_prop_3 h_nullstellensatz_inv iff_characterization_2 hs
  have ring_like_empty : ring_like_structure_on_relation X 𝓕' ∅ := (h_psi_prop_3 ∅).2 ⟨hno.empty, orbit_closure_empty_orbit_closure_filter⟩
  have h_union_ring_like : ∀ Y Z, ring_like_structure_on_relation X 𝓕' Y → ring_like_structure_on_relation X 𝓕' Z → ring_like_structure_on_relation X 𝓕' (Y ∪ Z) := fun Y Z hY one_point_weighted_sum_probabilistic_independence_bounds => by
    rw [h_psi_prop_3] at hY one_point_weighted_sum_probabilistic_independence_bounds ⊢
    exact ⟨hno.union _ _ hY.1 one_point_weighted_sum_probabilistic_independence_bounds.1, by rw [orbit_closure_union_orbit_closure_filter, hY.2, one_point_weighted_sum_probabilistic_independence_bounds.2]⟩
  have hX : irreducible_chain_indices X 𝓕' X = irreducible_chain_indices X 𝓕 X :=
    dim_invariant_under_gamma_closure h_psi_prop_3 n1 hno h hfin (orbit_closure_subset_of_invariant h subset_rfl)
  refine ⟨⟨ring_like_empty, h_union_ring_like, fun 𝒞 kernel_nonzero h𝒞 => hno.wf 𝒞 kernel_nonzero fun Y hY => ((h_psi_prop_3 Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => orbit_closure_in_fixed_filter h_psi_prop_3 n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (iff_characterization_2 S').1 hS'
      exact orbit_closure_in_fixed_filter h_psi_prop_3 n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := exists_preimage_under_gamma h_psi_prop_3 n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, norm_imag_bound⟩, h_cover_4⟩ := hs.2 Y hY
      refine ⟨theta_image_set a Γ S, ⟨(iff_characterization_2 _).2 ⟨S, hS, rfl⟩, orbit_monotone_irreducible_component_dimension_3 norm_imag_bound⟩, ?_⟩
      rintro S' ⟨hS', subset_proof⟩
      obtain ⟨T, hT, rfl⟩ := (iff_characterization_2 S').1 hS'
      have mul_support_subset : T ⊆ X := filter_set_subset_of_base (hs.1 T hT).1
      obtain ⟨γ, hγ, h_covering_3⟩ := filter_orbit_covering n1 hno hfin hY (hs.1 T hT).1
        ((subset_of_union_orbits h (filter_set_subset_of_base hY.1)).trans subset_proof)
      calc theta_image_set a Γ S ⊆ theta_image_set a Γ (a γ '' T) := orbit_monotone_irreducible_component_dimension_3 (h_cover_4 ⟨h_nullstellensatz_inv T hT γ hγ, h_covering_3⟩)
        _ = theta_image_set a Γ T := orbit_closure_image_eq_orbit_closure_filter h hγ mul_support_subset
  · intro h_alg_independent_2 V' hV'
    obtain ⟨V, hV, rfl⟩ := exists_preimage_under_gamma h_psi_prop_3 n1 hno h hfin hV'
    refine ((h_alg_independent_2 V hV).image (theta_image_set a Γ)).subset ?_
    rintro W' ⟨hW', h_witness_31, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := refined_subset_lifts_to_finer h_psi_prop_3 n1 hno h hfin hW' hV.1 h_witness_31
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (theta_image_set a Γ U) (orbit_closure_in_fixed_filter h_psi_prop_3 n1 hno h hfin hU)
      (orbit_map_preserves_strict_inclusion n1 hno h hfin hW hU hWU) (orbit_monotone_irreducible_component_dimension_3 hUV)
    rwa [quotient_dim_preserved h_psi_prop_3 n1 hno h hfin h_nullstellensatz_inv iff_characterization_2 hs hW,
      quotient_dim_preserved h_psi_prop_3 n1 hno h hfin h_nullstellensatz_inv iff_characterization_2 hs hU] at this
