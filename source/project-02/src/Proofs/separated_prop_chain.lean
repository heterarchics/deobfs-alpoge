import Proofs.braid_monodromy_axioms
import Proofs.strip_local_function
import Proofs.monic_factorization_intervals
import Proofs.local_root_continuity
import Proofs.local_polynomial_root_bounds

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open _root_.bounded_height_framework.height_bound_conjectures_2.Order group_cocycle_and_valuation_axioms Complex

theorem separated_prop_chain_holds : separated_prop_implication_chain := by
  intro valuation_subring_conditions_hold root_continuity_axiom_2 gram_fibre_conditions mobius_height implies_winding_connectivity h_covering_implies_periodic trivial_index_instantiation k d Q u L a β t b hu h_k_g_snd ht
    hframe delta_neighborhood
  have hk : 0 < k := Q.pos
  have re_in_ioo : (β t).re ∈ Ioo (a t) (a (t + 1)) := h_k_g_snd.2.1 t ht
  have h_intro_74 : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (pad_with_N (u 0).2).eval T ≠ 0 := by
    intro T hT h_equivariant_perm
    by_contra ht_result
    have neg_low_s : ¬((u 0).F T).Separable ∨ (pad_with_N (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => ht_result ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := h_k_g_snd.2.2 T neg_low_s
    have h1 := h_k_g_snd.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := h_k_g_snd.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact h_equivariant_perm (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := h_k_g_snd.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with rho_def_2
  have h_q_pow_le_rho : 0 < ρ₀ := lt_min (by linarith [re_in_ioo.1]) (by linarith [re_in_ioo.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (pad_with_N (u 0).2).eval T ≠ 0 := by
    intro T hT h_equivariant_perm
    refine h_intro_74 T ?_ h_equivariant_perm
    have hasFDeriv_re_of_hasDerivAt : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at hasFDeriv_re_of_hasDerivAt
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with h_def_open_set
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    local_root_bounds_and_continuity.local_lipschitz_estimate gram_fibre_conditions trivial_index_instantiation u (β t) b hk hu hframe ρ₀ h_q_pow_le_rho hiso O hO re_in_ioo
  set h' : ℝ := (β t).im + 1 with h_map_def
  have hh' : (β t).im < h' := by linarith
  have hroots := monic_factorization_intervals.real_part_interval_characterization root_continuity_axiom_2 Q u L a β t hu h_k_g_snd h' hh'
  have hA : a t ≤ a (t + 1) := h_k_g_snd.1.monotone (Nat.le_succ t)
  have hadm : ext_is_good (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(h_intro_74 _ ⟨le_rfl, hA⟩ ?_).1, (h_intro_74 _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (h_intro_74 _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [re_in_ioo.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [re_in_ioo.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have h_shift_degree_eq := hu.eventually (mobius_height k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have hfr_witness := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).def_X univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (hfr_witness.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine local_root_continuity_and_separation.connected_component_separation_bound gram_fibre_conditions implies_winding_connectivity Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    re_in_ioo (fun T hT h_equivariant_perm => (h_intro_74 T hT h_equivariant_perm).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have valuation_geometric_cond_2 : ∀ y', is_wth_power_form (u 0) x y' := fun y' => (h_intro_74 ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, box_extension_bound⟩ := Q.S.line (u 0) x y valuation_geometric_cond_2
  have h_smul_in_poly : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have ceil_bound_2 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', is_wth_power_form (u s) x y' := h_smul_in_poly.eventually box_extension_bound
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have h_nilpotent_2 : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).def_X univ := by
    intro i
    have hi := (Q.S.line (u 0) x y valuation_geometric_cond_2).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, valuation_geometric_cond_2 y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (hfr_witness.1 _ (h_nilpotent_2 i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have h_frequently : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (delta_neighborhood.and_eventually (hbound.and (hroots.and (h_shift_degree_eq.and ceil_bound_2)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, h_stability⟩, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hat, ⟨local_covering_condition, hM⟩, hreg⟩
    rw [← hw] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure local_covering_condition hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := strip_local_function_existence_2.strip_local_function_existence valuation_subring_conditions_hold h_covering_implies_periodic Q w L a col t h' h_k_g_snd.1 hcol h_stability
      (hat w col hw hcol) local_covering_condition j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.def_X (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have h_e_s_in_j := he₂ x hx hreg y j
    have h_upper_tail_2 := he₂ x hx hreg y j'
    rw [hM] at h_e_s_in_j h_upper_tail_2
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at h_e_s_in_j
    simp only [hnot, ite_false] at h_upper_tail_2
    have := homogeneous_poly_eval_bound_galois_valuation_analytic_structure e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [h_e_s_in_j, h_upper_tail_2] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto h_frequently hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
