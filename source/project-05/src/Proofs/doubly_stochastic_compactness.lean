module

public import Proofs.size_index_type_instances

@[expose] public section

open Filter Topology Set
noncomputable section
namespace entropy_decomposition_determinant.gaussian_map_distance_preservation

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def box_set (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem doubly_stochastic_set_is_compact : IsCompact (box_set ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem mem_icc_zero_to_Q_iff_bounded (h : doubly_stochastic_support v sh w) : w ∈ box_set ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem objective_function_continuous (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => entropy_like_sum v w := by
  unfold entropy_like_sum
  fun_prop

theorem subgradient_limit_preservation {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, doubly_stochastic_support v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    doubly_stochastic_support v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k boolean_component_weight => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k boolean_component_weight)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem subgradient_limit_inequality {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (left_kernel_of_one_minus_eps : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ doubly_stochastic_support v sh w ∧
      d i ≤ entropy_like_sum v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ doubly_stochastic_support v sh w ∧ d' ≤ entropy_like_sum v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := doubly_stochastic_set_is_compact.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => mem_icc_zero_to_Q_iff_bounded hi.2.1)
  obtain ⟨existence_of_encoding_with_bounds, share⟩ := subgradient_limit_preservation (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, existence_of_encoding_with_bounds, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((left_kernel_of_one_minus_eps β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((left_kernel_of_one_minus_eps β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have total_cost_group_permutation_cost_bounds := (((objective_function_continuous v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at total_cost_group_permutation_cost_bounds
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) total_cost_group_permutation_cost_bounds (hu.mono fun i hi => hi.2.2)

end entropy_decomposition_determinant.gaussian_map_distance_preservation
