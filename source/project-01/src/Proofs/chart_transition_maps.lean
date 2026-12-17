import Proofs.covering_structure_spectral

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace chart_transition_maps
variable {n : ℕ} {Z₀ Z Y₀ Y : compact_riemannian_manifold_data n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (c_prime : refined_local_solution_data n Y₀.M) (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M) : refined_local_solution_data n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (c_prime.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem up_apply_at_image (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (c_prime : refined_local_solution_data n Y₀.M) (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M) (y : Y.M) :
    up Φ Ψ c_prime c₀ c y = c (Φ (c₀.symm (c_prime (Ψ.symm y)))) := rfl

theorem chart_transition_up_source_characterization (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (c_prime : refined_local_solution_data n Y₀.M) (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ c_prime c₀ c).source ↔ Ψ.symm y ∈ c_prime.source ∧ c_prime (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (c_prime (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem up_transitivity {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {c_prime : refined_local_solution_data n Y₀.M} {c₀ : refined_local_solution_data n Z₀.M} (c : refined_local_solution_data n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : le_pow_two π₀ c_prime c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : le_pow_two π (up Φ Ψ c_prime c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (chart_transition_up_source_characterization Φ Ψ c_prime c₀ c y).1 hy
  have e : Φ (c₀.symm (c_prime (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [up_apply_at_image, e]
  exact ⟨e ▸ h3, rfl⟩

end chart_transition_maps

theorem covering_functoriality_implication : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties → covering_uniqueness_transfer → covering_functoriality := by
  intro _ period_matrix_col1 fourth_moment_residual n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h h_comap_bound => ⟨h_comap_bound, fun x s hs => ?_, fun t => hm.cls _, fun _ sym_implies => absurd sym_implies (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (h_comap_bound.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.h_diff_chart, fun t => L.c_prime_is_valid _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.tuple_l_a_P_Q_R ⟨t.1, h t.2⟩ y v hq.1, fun _ sym_implies => absurd sym_implies (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ block_to_move_hypothesis val_compatibility hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (fourth_moment_residual n a (Z t) (Γ t) (Y t) (π t) (Ω t) (val_compatibility t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) block_to_move_hypothesis (hΨ t)).2.1 (hm.cls t),
    fun _ sym_implies => absurd sym_implies (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := period_matrix_col1 n a Z₀ Γ₀ Y₀ π₀ Ω₀ block_to_move_hypothesis
  obtain ⟨c_prime, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (period_matrix_col1 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (val_compatibility t t.2)).2.2.2.1 _ _ (chart_transition_maps.up_transitivity (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' c_prime.target →
      Ψ t (c_prime.symm y) ∈ (chart_transition_maps.up (Φ t) (Ψ t) c_prime c₀ (c t)).source ∧
        chart_transition_maps.up (Φ t) (Ψ t) c_prime c₀ (c t) (Ψ t (c_prime.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ c_prime.target := hq.2
    rw [chart_transition_maps.chart_transition_up_source_characterization, chart_transition_maps.up_apply_at_image, (Ψ t).symm_apply_apply, c_prime.right_inv hy]
    exact ⟨⟨c_prime.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' c_prime.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (chart_transition_maps.up (Φ t) (Ψ t) c_prime c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' c_prime.target, c_prime, fun t => chart_transition_maps.up (Φ t) (Ψ t) c_prime c₀ (c t), φ,
    ⟨L.isOpen.inter (c_prime.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.h_diff_chart, fun t => (l t).1 (L.c_prime_is_valid t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ sym_implies => absurd sym_implies (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, c_prime.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold pull_map
    rw [h2, (val_compatibility t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.tuple_l_a_P_Q_R t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold pullback_endomorphism
    rw [h2, h3, Function.comp_apply, h1]

end ideal_saturation_main_theorems.spectral_sl2_analytic
