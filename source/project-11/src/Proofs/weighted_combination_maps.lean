module

public import Proofs.jacobian_normalization_convergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace weighted_finset_structure
variable (W : weighted_finset_structure) {ρ κ ρ' κ' : Type}

theorem property_preserved_under_map_weighted_combination_maps {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : (W.frame_sum x).is_admissible_path_admissible_path_inner_product := let ⟨_, h⟩ := h; ⟨_, W.frame_sum_support h⟩

theorem support_preserved_under_map [DecidableEq ρ] {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} (h : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    (s.map_tuples W.frame_sum).is_basis_x path_x.is_admissible_path_admissible_path_inner_product := ⟨fun i => W.property_preserved_under_map_weighted_combination_maps (h.1 i), h.2⟩

theorem map_commutes_with_matrix_op (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ') :
    (s.transport_object u s').map_tuples W.frame_sum = (s.map_tuples W.frame_sum).transport_object u (s'.map_tuples W.frame_sum) := by
  simp only [zeta_function_structure.transport_object, zeta_function_structure.map_tuples, zeta_function_structure.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem map_commutes_with_pair_op (x x' : path_x pair_index_type_entropy_decomposition_determinant) (ϑ : ℝ) :
    (zeta_function_structure.shifted_pair x x' ϑ).map_tuples W.frame_sum = zeta_function_structure.shifted_pair (W.frame_sum x) (W.frame_sum x') ϑ := by
  simp only [zeta_function_structure.shifted_pair, zeta_function_structure.map_tuples, apply_ite W.frame_sum]

theorem map_commutes_with_scaling_weighted_combination_maps (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.loc_scale ξ).map_tuples W.frame_sum = (s.map_tuples W.frame_sum).loc_scale ξ := by
  simp only [zeta_function_structure.loc_scale, zeta_function_structure.map_tuples, W.weighted_commutes_with_scaling hξ]

theorem perm_action_commutes_with_map_weighted_combination_maps_2 [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product)
    {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : is_renaming_perm g) : ∃ g', is_renaming_perm g' ∧
      (s.map_tuples (path_x.move g)).map_tuples W.frame_sum = (s.map_tuples W.frame_sum).map_tuples (path_x.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := path_x.loc_finite_support s.x hs.1
  obtain ⟨g', hg', e⟩ := W.weighted_commutes_with_renaming (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [zeta_function_structure.map_tuples, fun i => e _ ((hI' i).support_monotone_admissible_path_inner_product Finset.subset_union_right)]

theorem add_action_commutes_with_map_weighted_combination_maps_2 {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x' : path_x pair_index_type_entropy_decomposition_determinant} (hs : s.is_pull_family I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') :
    (s.map_tuples fun x => x.add x').map_tuples W.frame_sum = (s.map_tuples W.frame_sum).map_tuples fun x => x.add (W.frame_sum x') := by
  simp only [zeta_function_structure.map_tuples, fun i => W.weighted_additive_on_disjoint_supports (hs i) hx' hd]
end weighted_finset_structure

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x pair_index_type_entropy_decomposition_determinant → Prop}

private theorem valid_closed_under_join {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (h : s.is_basis_x Q) (h' : s'.is_basis_x Q) :
    (s.finsum_x s').is_basis_x Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [zeta_function_structure.finsum_x, zeta_function_structure.transport_object, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [zeta_function_structure.finsum_x, zeta_function_structure.transport_object, hi]⟩

private theorem satisfies_of_family {x : ρ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (zeta_function_structure.u_idempotent x β).is_basis_x Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

structure ultrafilter_limit_structure_entropy_decomposition_determinant {I : Type*} (l : Filter I) (W : I → weighted_finset_structure) (f f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ), s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product →
    Tendsto (fun i => f (s.map_tuples (W i).frame_sum)) l (𝓝 (f' s))

namespace ultrafilter_limit_structure_entropy_decomposition_determinant
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → weighted_finset_structure} {f f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (lim : ultrafilter_limit_structure_entropy_decomposition_determinant l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x path_x.is_admissible_path_admissible_path_inner_product)
    (h : ∀ i, f (s.map_tuples (W i).frame_sum) = f (s'.map_tuples (W i).frame_sum)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x path_x.is_admissible_path_admissible_path_inner_product)
    (h : ∀ i, f (s.map_tuples (W i).frame_sum) ≤ f (s'.map_tuples (W i).frame_sum)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem f_is_additive (h : entropy_admissibility path_x.is_admissible_path_admissible_path_inner_product f) : entropy_admissibility path_x.is_admissible_path_admissible_path_inner_product f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (valid_closed_under_join hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [zeta_function_structure.finsum_x, weighted_finset_structure.map_commutes_with_matrix_op]
    exact h.add _ _ ((W i).support_preserved_under_map hs) ((W i).support_preserved_under_map hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (satisfies_of_family hx β)).congr fun i => h.diag _ β fun j => (W i).property_preserved_under_map_weighted_combination_maps (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' boolean_component_weight hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).support_preserved_under_map hs) ((W i).support_preserved_under_map hs') e e' boolean_component_weight fun k k' hk =>
      ⟨congrArg (W i).frame_sum (hq k k' hk).1, (hq k k' hk).2⟩
  triangular_map s u s' hs hs' hb := lim.le (valid_closed_under_join hs hs') hb fun i => by
    have valid := (W i).support_preserved_under_map hb
    rw [weighted_finset_structure.map_commutes_with_matrix_op] at valid
    rw [zeta_function_structure.finsum_x, weighted_finset_structure.map_commutes_with_matrix_op, weighted_finset_structure.map_commutes_with_matrix_op]
    exact h.triangular_map _ u _ ((W i).support_preserved_under_map hs) ((W i).support_preserved_under_map hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).perm_action_commutes_with_map_weighted_combination_maps_2 hs hg
    rw [e, h.move _ g' ((W i).support_preserved_under_map hs) hg']
  context s A A' x' hs on hx' h_valid_index hd := lim.eq ⟨fun k => ⟨_, (on k).add h_valid_index hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).add_action_commutes_with_map_weighted_combination_maps_2 on h_valid_index hd]
    exact h.context _ _ _ _ ((W i).support_preserved_under_map hs) (fun k => (W i).frame_sum_support (on k)) ((W i).property_preserved_under_map_weighted_combination_maps hx')
      ((W i).frame_sum_support h_valid_index) ((W i).image_disjoint hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.replace_coefficients_basis_system_property_preservation fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).support_preserved_under_map hs))
    ((lim.tendsto s hs).add_const _)

theorem loc_scale {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product f Δ) (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) : f' (s.loc_scale ξ) = ξ * f' s := by
  have valid : (s.loc_scale ξ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product := ⟨fun k => is_closed_entropy_decomposition_determinant_3.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).map_commutes_with_scaling_weighted_combination_maps s hξ]
  exact h.scale _ ξ hξ ((W i).support_preserved_under_map hs)

theorem limit_convex_on {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product f Δ) (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    ConvexOn ℝ Set.univ fun β => f' (s.replace_coefficients_basis_system_property_preservation β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.replace_coefficients_basis_system_property_preservation _) hs)
    (((lim.tendsto (s.replace_coefficients_basis_system_property_preservation β) hs).const_smul a).add ((lim.tendsto (s.replace_coefficients_basis_system_property_preservation β') hs).const_smul b))
    fun i => (h.convex _ ((W i).support_preserved_under_map hs)).2 trivial trivial ha hb hab

theorem limit_of_primewise_limit {Δ Δ' : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_method_data path_x.is_admissible_path_admissible_path_inner_product f Δ)
    (prime_convergence : ∀ ℓ : ℕ, ℓ.Prime → ultrafilter_limit_structure_entropy_decomposition_determinant l W (Δ ℓ) (Δ' ℓ)) : entropy_method_data path_x.is_admissible_path_admissible_path_inner_product f' Δ' where
  f_is_additive ℓ hℓ := (prime_convergence ℓ hℓ).f_is_additive (h.f_is_additive ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (prime_convergence ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).support_preserved_under_map hs) ((W i).support_preserved_under_map hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((prime_convergence ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).support_preserved_under_map hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, existence_of_encoding_with_bounds, total_cost_group_permutation_cost_bounds⟩ := limit_preserves_subgradient_bound_entropy_decomposition_determinant_2 l s.v s.β
      (fun i β => f ((s.replace_coefficients_basis_system_property_preservation β).map_tuples (W i).frame_sum)) (fun β => f' (s.replace_coefficients_basis_system_property_preservation β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.map_tuples (W i).frame_sum) - Δ ℓ (s.map_tuples (W i).frame_sum)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.replace_coefficients_basis_system_property_preservation β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((prime_convergence ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).support_preserved_under_map hs) P hP)
    exact ⟨sh, w, share, existence_of_encoding_with_bounds, total_cost_group_permutation_cost_bounds.trans (le_add_of_nonneg_right hε.le)⟩
end ultrafilter_limit_structure_entropy_decomposition_determinant

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem bounded_J_on_valid_matrices {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    ∃ C, ∀ W : weighted_finset_structure, P.J (s.map_tuples W.frame_sum) ≤ C := by
  refine ⟨integrated_counting_function s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have realized_L_lipschitz := weighted_sum_lipschitz P.rep.mass hs.2 (fun i => P.F (W.frame_sum (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.frame_sum (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 P.model (W.property_preserved_under_map_weighted_combination_maps (hs.1 i))).2.trans (W.isometry_preserves_norm_entropy_decomposition_determinant (hs.1 i))
  rw [← P.rep.deg _ (W.support_preserved_under_map hs), integral_equiv_reindex]
  simp only [norm] at realized_L_lipschitz
  exact sub_le_iff_le_add'.1 (le_of_abs_le realized_L_lipschitz)

theorem bounded_f_on_valid_matrices {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product P.J f) {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ}
    (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) : ∃ C, ∀ W : weighted_finset_structure, |f (s.map_tuples W.frame_sum)| ≤ C := by
  obtain ⟨C, hC⟩ := P.bounded_J_on_valid_matrices hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.f_is_additive.sum_beta_le_f _ c (W.support_preserved_under_map hs) hc)
    ((hf.le _ (W.support_preserved_under_map hs)).trans (hC W))⟩

theorem limit_exists_for_bounded_f {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → weighted_finset_structure) : ultrafilter_limit_structure_entropy_decomposition_determinant 𝒰 W f fun s => ultrafilter_limit_ennreal 𝒰 fun i => f (s.map_tuples (W i).frame_sum) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.bounded_f_on_valid_matrices hf hs
    ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 (.of_forall fun i => hC (W i))
end valuation_model_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
