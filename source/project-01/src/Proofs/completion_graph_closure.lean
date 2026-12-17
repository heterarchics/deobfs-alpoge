import Proofs.spectral_operator_sl2

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open operator_data_spectral_sl2_analytic
namespace completion_graph_closure
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def morphism_composition_predicate_morphism_family_closure : S →ₗ[ℂ] Completion S := (Completion.toComplₗᵢ (𝕜 := ℂ) (E := S)).toLinearMap
def graded_submodule_family (X : Module.End ℂ S) : Submodule ℂ (Completion S × Completion S) := (LinearMap.range (morphism_composition_predicate_morphism_family_closure.prod (morphism_composition_predicate_morphism_family_closure ∘ₗ X))).topologicalClosure
theorem good_function_structure_iff_pair_in_graph_closure {X : Module.End ℂ S} {u a : Completion S} : structure_good_function X u a ↔ (u, a) ∈ graded_submodule_family X := by
  refine Iff.trans ⟨fun ⟨s, p, q⟩ => ⟨_, fun j => ⟨s j, rfl⟩, p.prodMk_nhds q⟩, fun ⟨y, m, t⟩ => ?_⟩ mem_closure_iff_seq_limit.symm
  choose s e using m
  rw [← funext e] at t
  exact ⟨s, (continuous_fst.tendsto _).comp t, (continuous_snd.tendsto _).comp t⟩

theorem solve {X X' : Module.End ℂ S} (ad : auxiliary_data_transcendence_bounded_freeness X X') (sq : X * X = 0) {K : Submodule ℂ (Completion S)} [FiniteDimensional ℂ K]
    (hK : ∀ u, u ∈ K ↔ is_orthogonal_family (X + X') u) (st : ∀ u ∈ K, structure_good_function X u 0) {C : ℝ} (distance_p1X_2L : ∀ s : S, ∃ k ∈ K, ‖(s : Completion S) - k‖ ≤ C * ‖(X + X') s‖)
    {a : Completion S} (ha : a ∈ Kᗮ) (pa : is_orthogonal_family X' a) : ∃ u ∈ Kᗮ, structure_good_function X u a := by
  have e : K = (LinearMap.range (morphism_composition_predicate_morphism_family_closure ∘ₗ (X + X')))ᗮ := Submodule.ext fun u => (hK u).trans ⟨fun h _ ⟨s, e⟩ => e ▸ h s, fun h s => h _ ⟨s, rfl⟩⟩
  obtain ⟨y, m, t⟩ := mem_closure_iff_seq_limit.1 ((Submodule.orthogonal_orthogonal_eq_closure _).le (e ▸ ha))
  choose s hs using m
  have hs : ∀ j, (((X + X') (s j) : S) : Completion S) = y j := hs
  have b : ∀ j, ‖((X' (s j) : S) : Completion S)‖ ≤ ‖y j - a‖ := fun j => by
    have z : ⟪X' (s j), X (s j)⟫_ℂ = 0 := by rw [ad.symm, ← Module.End.mul_apply, sq, LinearMap.zero_apply, inner_zero_right]
    have := norm_inner_le_norm (𝕜 := ℂ) ((X' (s j) : S) : Completion S) (y j - a)
    rw [inner_sub_right, pa, sub_zero, ← hs, Completion.inner_coe, LinearMap.add_apply, inner_add_right, z, zero_add, ← LinearMap.add_apply, hs,
      ← Completion.inner_coe, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at this
    exact (norm_nonneg _).eq_or_lt.elim (fun h => h ▸ norm_nonneg _) (le_of_mul_le_mul_left this)
  have t' : Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a) := by
    have := t.sub (squeeze_zero_norm b (tendsto_iff_norm_sub_tendsto_zero.1 t))
    rw [sub_zero] at this
    exact this.congr fun j => by rw [← hs, LinearMap.add_apply, Completion.coe_add, add_sub_cancel_right]
  have g : ∀ v : S, ‖Kᗮ.starProjection v‖ ≤ C * ‖(X + X') v‖ := fun v => by
    obtain ⟨k, m, l⟩ := distance_p1X_2L v
    have := (Kᗮ.norm_starProjection_apply_le (v - k)).trans l
    rwa [map_sub, (Submodule.starProjection_apply_eq_zero_iff _).2 (K.le_orthogonal_orthogonal m), sub_zero] at this
  have c : CauchySeq fun j => Kᗮ.starProjection (s j) := by
    have := (cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).const_mul C
    rw [mul_zero] at this
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) this)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← hs, ← hs, ← Completion.coe_sub, ← Completion.coe_sub, Completion.norm_coe, ← map_sub]
    exact g _
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨u, K.isClosed_orthogonal.mem_of_tendsto hu (.of_forall fun j => Kᗮ.starProjection_apply_mem _), good_function_structure_iff_pair_in_graph_closure.2
    ((Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hu.prodMk_nhds t') (.of_forall fun j => ?_))⟩
  have := (graded_submodule_family X).sub_mem (good_function_structure_iff_pair_in_graph_closure.1 ⟨fun _ => s j, tendsto_const_nhds, tendsto_const_nhds⟩)
    (good_function_structure_iff_pair_in_graph_closure.1 (st _ ((K.orthogonal_orthogonal).le (Kᗮ.sub_starProjection_mem_orthogonal (s j : Completion S)))))
  rwa [Prod.mk_sub_mk, sub_sub_cancel, sub_zero] at this

theorem tendsto_endomorphism_in_completion {X : Module.End ℂ S} {s : ℕ → S} (h : Tendsto (fun j => X (s j)) atTop (𝓝 0)) : Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 0) :=
  ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp h
end completion_graph_closure
open completion_graph_closure

theorem structural_identities_chain_to_orthogonal_complement_solvability : structural_identities_prop → domain_invariance_prop → finite_dim_approximation_prop → orthogonal_complement_solvability_prop := by
  intro k st gp S _ _ P p a ha X m
  obtain ⟨bounding_sequence, finset_product_norm_ratio, sigma_involution_2, -, -, -, -, -, -, -, -, -, -, -, -, -, nm⟩ := k S P p.1
  obtain ⟨h, -⟩ := st S P p
  obtain ⟨_, -, C, g⟩ := gp S P p
  have g' : ∀ s : S, ∃ k ∈ P.joint_orthogonal_complement, ‖(s : Completion S) - k‖ ≤ |C| * 2 * ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) s‖ := fun s => (g s).imp fun k h => ⟨h.1, h.2.trans (by
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self C) (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (norm_nonneg _) (abs_nonneg C)
    rw [(nm s).2.2.2.1]
    nlinarith [sq_nonneg ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) s‖])⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · refine solve (fun u v => ?_) p.1.sq (fun u => (h u).2.2.2) (fun u m => ?_) g ha
    · rw [sigma_involution_2, finset_product_norm_ratio, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, bounding_sequence.adj, bounding_sequence.h_weight_split]
    · obtain ⟨s, a, b⟩ := (h u).1.1 m
      refine ⟨s, a, tendsto_endomorphism_in_completion ?_⟩
      simpa only [finset_product_norm_ratio, LinearMap.add_apply, add_zero] using (b P.d_plus (by simp)).add (b P.d_minus (by simp))
  · exact solve bounding_sequence.h_weight_split bounding_sequence.nilpotency (fun u => (h u).2.2.1) (fun u m => ((h u).1.1 m).imp fun s a => ⟨a.1, tendsto_endomorphism_in_completion (a.2 _ (by simp))⟩)
      (fun s => (nm s).2.2.2.2.symm ▸ g' s) ha
  · exact solve bounding_sequence.adj bounding_sequence.sq (fun u => (h u).2.1) (fun u m => ((h u).1.1 m).imp fun s a => ⟨a.1, tendsto_endomorphism_in_completion (a.2 _ (by simp))⟩) g' ha
end ideal_saturation_main_theorems.spectral_sl2_analytic
