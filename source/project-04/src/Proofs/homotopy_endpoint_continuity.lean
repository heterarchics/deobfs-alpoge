import Proofs.box_twist_implication_chain

open Set Topology unitInterval

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition

theorem homotopy_endpoint_continuity_main : homotopy_endpoint_continuity := by
  intro P X Z _ _ _ π W τ hπ hW h_condition_4 h_diff_on h0
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨hw0, hw1, hpre, -⟩ := h_diff_on p₀
  have w_is_open : IsOpen {l : ℂ | (p₀, l) ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have h_smul_in_poly : IsPathConnected {l : ℂ | (p₀, l) ∈ W} :=
    w_is_open.isConnected_iff_isPathConnected.1 ⟨⟨0, hw0⟩, hpre⟩
  obtain ⟨γ, hγ⟩ := h_smul_in_poly.joinedIn 0 hw0 1 hw1
  obtain ⟨u, v, hu, -, tube_bound, scaled_norm_sq_le, huv⟩ := generalized_tube_lemma (s := {p₀}) isCompact_singleton
    (isCompact_range γ.continuous) hW (by
      rintro ⟨p, l⟩ ⟨hp, t, rfl⟩
      obtain rfl : p = p₀ := hp
      exact hγ t)
  have hmem : ∀ a : u, ∀ t : I, ((a : P), γ t) ∈ W := fun a t =>
    huv ⟨a.2, scaled_norm_sq_le (mem_range_self t)⟩
  have hg : Continuous fun ta : I × u => ((ta.2 : P), γ ta.1) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst)
  let H : C(I × u, X) := ⟨fun ta => π (τ ((ta.2 : P), γ ta.1)),
    h_condition_4.comp_continuous hg fun ta => hmem ta.2 ta.1⟩
  let f : C(u, Z) := ⟨fun a => τ ((a : P), 0), h0.comp continuous_subtype_val⟩
  have H_kernel_characterization : ∀ a, H (0, a) = π (f a) := fun a => by
    simp [H, f, γ.source]
  have hlift : (fun ta : I × u => τ ((ta.2 : P), γ ta.1)) = hπ.liftHomotopy H f H_kernel_characterization := by
    refine (hπ.eq_liftHomotopy_iff H_kernel_characterization _).2 ⟨fun a => ?_, rfl, fun a => by simp [f, γ.source]⟩
    exact (h_diff_on a).2.2.2.comp_continuous γ.continuous fun t => hmem a t
  have hcont : Continuous fun a : u => τ ((a : P), 1) := by
    have := (hπ.liftHomotopy H f H_kernel_characterization).continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun a : u => ((1 : I), a))
    rw [← hlift] at this
    convert this using 1
    funext a
    simp [γ.target]
  exact (continuousOn_iff_continuous_domRestrict.2 hcont).continuousAt (hu.mem_nhds (tube_bound rfl))

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
