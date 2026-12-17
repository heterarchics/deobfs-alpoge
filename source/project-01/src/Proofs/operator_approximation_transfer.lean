import Proofs.covering_structure_spectral
import Proofs.flow_condition_smoothness
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

open derivation_transfer_character_space in
theorem base_hypotheses_imply_operator_approximation : base_hypotheses_spectral_sl2_analytic_2 → operator_approximation_property := by
  intro o n N k d a b J _ U G Z ε fg_implies_finite_span pj s O Φ nhds_eventually over_spec_of over_spec mv
  have fl := o.zero_not_in_domain_I
  have pt := o.torsion_bound_explicit
  have co := o.final_height_dichotomy
  have family_restrict_to_inl := o.Box_g6_eval
  have cl := o.derivation_integral_extension
  have hs := over_spec over_spec_of
  have vr := family_restrict_to_inl.2 n N k d a b J U G Z ε fg_implies_finite_span pj
  have fourier_transform_sum_a_identity := fun D c₀ c φ P (m : trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => lifted_data m t v hy ((vr t (over_spec t.2) v).2 (c t) P _ (m.c_prime_is_valid t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, flatness_data (G t) (tuple_l_a_P_Q_R d G t v) (ε t) (embed_real_vector ε Φ ⟨t, h⟩ v) c W p Y x → schanuel_constants μ' c W x) ∧
      ∀ μ, homogeneous_ideal_vanishing_condition (n := n) d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ → global_connection_exists (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (over_spec h) v).1
      obtain ⟨μ', u, w⟩ := lift_concat fl pt co (embed_real_vector ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, scaled_witt_vector_evaluation⟩ := mv x t h
      obtain ⟨W, e, -⟩ := fourier_transform_sum_a_identity D c₀ c φ P m ⟨t, h⟩ v _ scaled_witt_vector_evaluation
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨μ', ⟨nhds_eventually, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (over_spec t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, scaled_witt_vector_evaluation⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.h_diff_chart, m.c_prime_is_valid, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => fisher_metric_coefficient (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, scaled_witt_vector_evaluation⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => continuous_on_rank_one_expression m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) fisher_metric_coefficient (fun _ _ _ => rfl) _ _
    · have := ((pj t (over_spec t.2)).metric _ _ _ (m.c_prime_is_valid t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [to_finsupp_monomial_lemmas, primrec_encode_pair_iff, G_base_constant (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := fourier_transform_sum_a_identity D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, scaled_witt_vector_evaluation⟩ := mv x t t.2
    have q := m.eq t _ scaled_witt_vector_evaluation
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.h_diff_chart, m.c_prime_is_valid t, q.2.2.1, q.2.1, ?_, (approx_eq_base_case m.isOpen scaled_witt_vector_evaluation).mono fun y a => subst_preserves_property m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ideal_saturation_main_theorems.spectral_sl2_analytic
