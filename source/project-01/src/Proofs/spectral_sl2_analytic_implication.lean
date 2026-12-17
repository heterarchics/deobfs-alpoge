import Proofs.local_analytic_factorization
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem implication_chain_spectral_sl2_analytic_2 : full_hypothesis_bundle_spectral_sl2_analytic → local_trivialization_with_trace → orthonormal_frame_existence := by
  intro o mv σ J J' _ _ D hD p U G G' P hc s hs
  have h := fun t ht => hD (G' t) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, projection_structure_step_filtration_projection σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨O, over_spec_of, over_spec, Φ, μ', mt, cyclic_triplet_cost, -⟩ := mv σ J J' D hD p U G G' P hc s hs
  obtain ⟨rk, hig⟩ := o.holomorphic_family_and_linear_extension _ _ D.𝒢 (D.Z (G' s)) (D.K (G' s)) (E p) O (fun t => D.Z (G' t)) (fun t => D.K (G' t)) Φ μ' _ mt
  generalize (D.K (G' s)).rank_in_subset = r at rk
  classical
  choose β' ι ι' hβ' using fun t (ht : t ∈ O) => (h t (over_spec ht)).2.1 r (rk t ht).1
  obtain ⟨β, e0⟩ : ∃ β : ∀ t, Fin r → Completion (D.K (G' t)).S, ∀ t ht, β' t ht = β t :=
    ⟨fun t => if ht : t ∈ O then β' t ht else 0, fun t ht => (dif_pos ht).symm⟩
  simp only [e0] at hβ'
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ' t ht).1
  refine ⟨r, O, θ', fun t => co (β t) ((D.K (G' t)).top (D.Ω (G' t) (P t))), over_spec_of, ⟨hi.isOpen, hi.comm, hi.nil, hi.subring_of_pairs,
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨C, A, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := hi.frame t ht
    exact ⟨C, A, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, fun x m => iterate_ack_four_le_ack_six x ⟨_, rfl, m⟩⟩
  obtain ⟨fr, h1, h2⟩ := hβ' t ht
  choose μ hμ using fun v => (o.Box_g6_eval.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj t (over_spec ht) v).1
  have key : ∀ v, θ' t v = self_matrix_representation (β t) ((D.K (G' t)).a_component (μ v)) := fun v => (e t ht v).trans
    ((o.linear_map_algebraic_identities _ _ D.𝒢 _ (D.K (G' t)) r (β t) fr _ (μ v) ((rk t ht).2 v)
      ((o.Box_g6_eval.1 _ _ _ J' _ _ _ _ (pj t (over_spec ht))).2.2 _ (hμ v)).1).2.1 (cyclic_triplet_cost t ht v _ (hμ v)))
  refine ⟨(rk t ht).1, fun v => ?_, ι' t ht, fun j v => (h2 (P t) j _ (fun i => μ (v i)) fun i => hμ (v i)).trans ?_⟩
  · rw [coefficient_true_branch, h1 _ _ (hμ v), ← key, norm_smul, LinearIsometry.norm_map, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases r with _ | r
    · rw [Subsingleton.elim (θ' t v) 0, map_zero, norm_zero, mul_zero, mul_zero]
    · rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [funext fun i => key (v i), cone_data_transcendence_cone_existence.mk_word, List.map_ofFn]
    rfl

end ideal_saturation_main_theorems.spectral_sl2_analytic
