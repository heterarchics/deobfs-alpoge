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

theorem map_preserves_property_weighted_combination_maps_2 {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : (W.frame_sum x).is_admissible_path_admissible_path_inner_product :=
  Exists.elim h fun _ hI => ⟨_, W.cylinder_map_support hI⟩

theorem map_preserves_property_weighted_combination_maps_3 [DecidableEq ρ] {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (h : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    (s.map_tuples W.frame_sum).is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
  ⟨fun i => W.map_preserves_property_weighted_combination_maps_2 (h.1 i), h.2⟩

theorem map_commutes_with_weighted_combination_maps_2 (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ') :
    (s.sigma_reindexed_sum u s').map_tuples W.frame_sum = (s.map_tuples W.frame_sum).sigma_reindexed_sum u (s'.map_tuples W.frame_sum) := by
  unfold zeta_measure_structure.sigma_reindexed_sum zeta_measure_structure.map_tuples
  congr 1
  funext i
  cases i <;> rfl

private theorem finsum_support_linear_map (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) (s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ') :
    (s.marginalize s').map_tuples W.frame_sum = (s.map_tuples W.frame_sum).marginalize (s'.map_tuples W.frame_sum) :=
  W.map_commutes_with_weighted_combination_maps_2 s 0 s'

theorem map_commutes_with_weighted_combination_maps_4 (x x' : path_x pair_index_type_entropy_decomposition_determinant) (ϑ : ℝ) :
    (zeta_measure_structure.shifted_pair x x' ϑ).map_tuples W.frame_sum = zeta_measure_structure.shifted_pair (W.frame_sum x) (W.frame_sum x') ϑ := by
  unfold zeta_measure_structure.shifted_pair zeta_measure_structure.map_tuples
  congr 1
  funext b
  cases b <;> rfl

theorem map_commutes_with_weighted_combination_maps_5 (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.scaling ξ).map_tuples W.frame_sum = (s.map_tuples W.frame_sum).scaling ξ := by
  unfold zeta_measure_structure.scaling zeta_measure_structure.map_tuples
  congr 1
  funext i
  exact W.cylinder_map_smul_commute hξ _

theorem perm_action_commutes_with_map_weighted_combination_maps_3 [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product)
    {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : is_renaming_perm g) : ∃ g', is_renaming_perm g' ∧
      (s.map_tuples (path_x.move g)).map_tuples W.frame_sum = (s.map_tuples W.frame_sum).map_tuples (path_x.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := path_x.finite_support_union s.x hs.1
  obtain ⟨g', hg', e⟩ := W.cylinder_map_move_renames (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold zeta_measure_structure.map_tuples
  congr 1
  funext i
  exact e _ ((hI₁ i).support_mono_union Finset.subset_union_right)

theorem add_action_commutes_with_map_weighted_combination_maps_3 {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x' : path_x pair_index_type_entropy_decomposition_determinant} (hs : s.is_pull_family I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') :
    (s.map_tuples fun x => x.add x').map_tuples W.frame_sum = (s.map_tuples W.frame_sum).map_tuples fun x => x.add (W.frame_sum x') := by
  unfold zeta_measure_structure.map_tuples
  congr 1
  funext i
  exact W.cylinder_map_add_of_disjoint (hs i) hx' hd
end weighted_finset_structure

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x pair_index_type_entropy_decomposition_determinant → Prop}

private theorem add_preserves_property_q {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (h : s.is_basis_x Q) (h' : s'.is_basis_x Q) :
    (s.marginalize s').is_basis_x Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [zeta_measure_structure.marginalize, zeta_measure_structure.sigma_reindexed_sum, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [zeta_measure_structure.marginalize, zeta_measure_structure.sigma_reindexed_sum, hi]⟩

private theorem indexed_family_preserves_Q {x : ρ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (zeta_measure_structure.pi_conjugates_u x β).is_basis_x Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem scaling_preserves_property_entropy_decomposition_determinant {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaling ξ).is_admissible_path_admissible_path_inner_product :=
  Exists.elim h fun _ hI => ⟨_, hI.scaling hξ⟩

structure ultrafilter_limit_structure_entropy_decomposition_determinant {I : Type*} (l : Filter I) (W : I → weighted_finset_structure) (f f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ), s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product →
    Tendsto (fun i => f (s.map_tuples (W i).frame_sum)) l (𝓝 (f' s))

namespace ultrafilter_limit_structure_entropy_decomposition_determinant
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → weighted_finset_structure} {f f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (lim : ultrafilter_limit_structure_entropy_decomposition_determinant l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x path_x.is_admissible_path_admissible_path_inner_product)
    (h : ∀ i, f (s.map_tuples (W i).frame_sum) = f (s'.map_tuples (W i).frame_sum)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x path_x.is_admissible_path_admissible_path_inner_product)
    (h : ∀ i, f (s.map_tuples (W i).frame_sum) ≤ f (s'.map_tuples (W i).frame_sum)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem f_prime_additive (h : entropy_admissibility path_x.is_admissible_path_admissible_path_inner_product f) : entropy_admissibility path_x.is_admissible_path_admissible_path_inner_product f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (add_preserves_property_q hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [weighted_finset_structure.finsum_support_linear_map, h.add _ _ ((W i).map_preserves_property_weighted_combination_maps_3 hs) ((W i).map_preserves_property_weighted_combination_maps_3 hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (indexed_family_preserves_Q hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).frame_sum (x j)) β fun j => (W i).map_preserves_property_weighted_combination_maps_2 (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p boolean_component_weight hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).map_preserves_property_weighted_combination_maps_3 hs) ((W i).map_preserves_property_weighted_combination_maps_3 hs') hpp hp'p boolean_component_weight
      fun a b hq => ⟨congrArg (W i).frame_sum (hx a b hq).1, (hx a b hq).2⟩
  partial_unit_update s u s' hs hs' hb := by
    refine lim.le (add_preserves_property_q hs hs') hb fun i => ?_
    have hb' := (W i).map_preserves_property_weighted_combination_maps_3 hb
    rw [weighted_finset_structure.map_commutes_with_weighted_combination_maps_2] at hb'
    rw [weighted_finset_structure.finsum_support_linear_map, weighted_finset_structure.map_commutes_with_weighted_combination_maps_2]
    exact h.partial_unit_update _ u _ ((W i).map_preserves_property_weighted_combination_maps_3 hs) ((W i).map_preserves_property_weighted_combination_maps_3 hs') hb'
  move s g hs hg := by
    have boolean_component_weight : (s.map_tuples (path_x.move g)).is_basis_x path_x.is_admissible_path_admissible_path_inner_product := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq boolean_component_weight hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).perm_action_commutes_with_map_weighted_combination_maps_3 hs hg
    rw [e]
    exact h.move _ g' ((W i).map_preserves_property_weighted_combination_maps_3 hs) hg'
  context s I I' x' hs h_sym_in_implies hx' h_x_in_icc hd := by
    have boolean_component_weight : (s.map_tuples fun x => x.add x').is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
      ⟨fun i => ⟨_, (h_sym_in_implies i).add h_x_in_icc hd⟩, hs.2⟩
    refine lim.eq boolean_component_weight hs fun i => ?_
    rw [(W i).add_action_commutes_with_map_weighted_combination_maps_3 h_sym_in_implies h_x_in_icc hd]
    exact h.context _ _ _ _ ((W i).map_preserves_property_weighted_combination_maps_3 hs) (fun j => (W i).cylinder_map_support (h_sym_in_implies j)) ((W i).map_preserves_property_weighted_combination_maps_2 hx')
      ((W i).cylinder_map_support h_x_in_icc) ((W i).image_finset_disjoint hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).map_preserves_property_weighted_combination_maps_3 hs)).symm)

theorem scaling {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product f Δ) (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) : f' (s.scaling ξ) = ξ * f' s := by
  have boolean_component_weight : (s.scaling ξ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product := ⟨fun i => scaling_preserves_property_entropy_decomposition_determinant (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ boolean_component_weight) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).map_commutes_with_weighted_combination_maps_5 s hξ]
  exact (h.scale _ ξ hξ ((W i).map_preserves_property_weighted_combination_maps_3 hs)).symm

theorem J_prime_convex {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product f Δ) (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    ConvexOn ℝ Set.univ fun β => f' (s.replace_coefficients_basis_system_property_preservation β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.replace_coefficients_basis_system_property_preservation γ).map_tuples (W i).frame_sum)) l (𝓝 (f' (s.replace_coefficients_basis_system_property_preservation γ))) :=
    fun γ => lim.tendsto (s.replace_coefficients_basis_system_property_preservation γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).map_preserves_property_weighted_combination_maps_3 hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem limit_of_primewise_limit {Δ Δ' : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (h : entropy_method_data path_x.is_admissible_path_admissible_path_inner_product f Δ)
    (prime_convergence : ∀ ℓ : ℕ, ℓ.Prime → ultrafilter_limit_structure_entropy_decomposition_determinant l W (Δ ℓ) (Δ' ℓ)) : entropy_method_data path_x.is_admissible_path_admissible_path_inner_product f' Δ' where
  f_prime_additive ℓ hℓ := (prime_convergence ℓ hℓ).f_prime_additive (h.f_prime_additive ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (prime_convergence ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).map_preserves_property_weighted_combination_maps_3 hs) ((W i).map_preserves_property_weighted_combination_maps_3 hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((prime_convergence ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).map_preserves_property_weighted_combination_maps_3 hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, existence_of_bound_constants, score_function⟩ := limit_preserves_subgradient_bound_entropy_decomposition_determinant_3 l s.v s.β
      (fun i β => f ((s.replace_coefficients_basis_system_property_preservation β).map_tuples (W i).frame_sum)) (fun β => f' (s.replace_coefficients_basis_system_property_preservation β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.map_tuples (W i).frame_sum) - Δ ℓ (s.map_tuples (W i).frame_sum)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.replace_coefficients_basis_system_property_preservation β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((prime_convergence ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).map_preserves_property_weighted_combination_maps_3 hs) P hP)
    exact ⟨sh, w, share, existence_of_bound_constants, score_function.trans (le_add_of_nonneg_right hε.le)⟩
end ultrafilter_limit_structure_entropy_decomposition_determinant

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem bounded_j_function {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    ∃ C, ∀ W : weighted_finset_structure, P.J (s.map_tuples W.frame_sum) ≤ C := by
  have z : (path_x.zero_2 : path_x pair_index_type_entropy_decomposition_determinant).is_admissible_path_admissible_path_inner_product := ⟨∅, path_x.monotone_on_empty⟩
  refine ⟨integrated_counting_function s.v (fun _ => P.F path_x.zero_2) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.frame_sum (s.x i)).is_admissible_path_admissible_path_inner_product := fun i => W.map_preserves_property_weighted_combination_maps_2 (hs.1 i)
  have hd : ∀ i, dist (P.F (W.frame_sum (s.x i))) (P.F path_x.zero_2) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.dist_via_support is_entropy_decomposition_determinant_3 P.model (hx i) z hI.is_admissible_implies_is_equivalent, hI.inner_self_zero, W.norm_preserved_by_W (hs.1 i)]
  rw [← P.rep.deg _ (W.map_preserves_property_weighted_combination_maps_3 hs), eval_eq_integral_decomposition]
  show integrated_counting_function s.v (fun i => P.F (W.frame_sum (s.x i))) s.β ≤ _
  have e := lipschitz_bound_entropy_decomposition_determinant P.rep.mass hs.2 (fun i => P.F (W.frame_sum (s.x i))) (fun _ => P.F path_x.zero_2) s.β
  simp only [hd] at e
  linarith [le_abs_self (integrated_counting_function s.v (fun i => P.F (W.frame_sum (s.x i))) s.β - integrated_counting_function s.v (fun _ => P.F path_x.zero_2) s.β)]

theorem bounded_function_under_j {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product P.J f) {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ}
    (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) : ∃ C, ∀ W : weighted_finset_structure, |f (s.map_tuples W.frame_sum)| ≤ C := by
  obtain ⟨C, hC⟩ := P.bounded_j_function hs
  choose c hc using hs.2
  have low : ∀ W : weighted_finset_structure, ∑ j, s.β (c j) ≤ f (s.map_tuples W.frame_sum) := fun W => by
    classical
    have hx : ∀ j, (W.frame_sum (s.x (c j))).is_admissible_path_admissible_path_inner_product := fun j => W.map_preserves_property_weighted_combination_maps_2 (hs.1 (c j))
    refine (hf.f_prime_additive.diag (fun j => W.frame_sum (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.f_prime_additive.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.map_preserves_property_weighted_combination_maps_3 hs)
      (indexed_family_preserves_Q hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [zeta_measure_structure.pi_conjugates_u, zeta_measure_structure.map_tuples, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra kernel_nonzero_2
        exact hq (by simp [kernel_nonzero_2])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.map_preserves_property_weighted_combination_maps_3 hs)).trans ((hC W).trans (le_max_left _ _))

theorem ultrafilter_limit_exists_convolution_measure_ultrafilter_convergence {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → weighted_finset_structure) : ultrafilter_limit_structure_entropy_decomposition_determinant 𝒰 W f fun s => ultrafilter_limit_ennreal 𝒰 fun i => f (s.map_tuples (W i).frame_sum) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.bounded_function_under_j hf hs
    exact tendsto_to_supremum 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end valuation_model_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
