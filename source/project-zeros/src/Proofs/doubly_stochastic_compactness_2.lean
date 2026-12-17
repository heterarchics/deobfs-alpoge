module

public import Proofs.size_index_type_instances

@[expose] public section

open Filter Topology Set
noncomputable section
namespace entropy_decomposition_determinant.gaussian_map_distance_preservation

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def vec_mod_q (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem set_is_compact : IsCompact (vec_mod_q ρ κ) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem membership_in_compact_set (h : doubly_stochastic_support v sh w) : w ∈ vec_mod_q ρ κ := fun j _ k _ =>
  ⟨h.nonneg j k, h.row j ▸ Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ _)⟩

theorem function_continuity (v : Matrix ρ κ ℤ) :
    Continuous fun w : ρ → κ → ℝ => entropy_like_sum v w := by
  unfold entropy_like_sum; fun_prop

theorem limit_preserves_structure {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ}
    {u : I → ρ → κ → ℝ} (h : ∀ᶠ i in l, doubly_stochastic_support v (s i) (u i)) {w : ρ → κ → ℝ}
    (lim : Tendsto u l (𝓝 w)) :
    doubly_stochastic_support v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have hw := fun j k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (hw j k) (h.mono fun i hi => hi.nonneg j k),
    fun j k boolean_component_weight => tendsto_nhds_unique_of_eventuallyEq (hw j k) tendsto_const_nhds
      (h.mono fun i hi => hi.supp j k boolean_component_weight),
    fun j => tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => hw j k)
      tendsto_const_nhds (h.mono fun i hi => hi.row j),
    fun _ => rfl⟩, fun k =>
    (tendsto_finsetSum _ fun j _ => hw j k).congr' (h.mono fun i hi => hi.col k)⟩

theorem limit_subgradient_existence {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ}
    {J : I → (κ → ℝ) → ℝ} {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ}
    (left_kernel_of_one_minus_eps : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ doubly_stochastic_support v sh w ∧
      d i ≤ entropy_like_sum v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ doubly_stochastic_support v sh w ∧ d' ≤ entropy_like_sum v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  obtain ⟨w, -, hw⟩ := set_is_compact.ultrafilter_le_nhds' (U.map u)
    (hU (hu.mono fun i hi => membership_in_compact_set hi.2.1))
  obtain ⟨hp, hsk⟩ := limit_preserves_structure ((hu.mono fun i hi => hi.2.1).filter_mono hU) hw
  refine ⟨_, w, fun β => le_of_tendsto_of_tendsto
    (((left_kernel_of_one_minus_eps β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (hsk k).mul_const _))
    ((left_kernel_of_one_minus_eps β).mono_left hU) (hU (hu.mono fun i hi => hi.1 β)), hp, le_of_tendsto_of_tendsto
    (hd.mono_left hU) (by simpa using (show Tendsto (fun i => entropy_like_sum v (u i)) U
      (𝓝 (entropy_like_sum v w)) from ((function_continuity v).tendsto w).comp hw).add (he.mono_left hU))
    (hU (hu.mono fun i hi => hi.2.2))⟩

end entropy_decomposition_determinant.gaussian_map_distance_preservation
