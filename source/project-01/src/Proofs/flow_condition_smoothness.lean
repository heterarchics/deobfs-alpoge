import Proofs.fisher_metric_correction
import Proofs.rank_one_derivative
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.derivation_transfer_character_space
variable {n N d k : ℕ} {J : Type}
section
variable {Z : compact_riemannian_manifold_data n} {G ξ : J → hermitian_complex_structure N} {ε : Z.M → sq_matrix N} {κ : Z.M → ℝ → sq_matrix N} {c c' : refined_local_solution_data n Z.M} {W W' : E n → E n} {p Y p' Y' : E n → E N} {x : Z.M}

def flatness_data (G ξ : J → hermitian_complex_structure N) (ε : Z.M → sq_matrix N) (κ : Z.M → ℝ → sq_matrix N) (c : refined_local_solution_data n Z.M) (W : E n → E n) (p Y : E n → E N) (x : Z.M) : Prop := Loc G ξ ε c p Y x ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ ∃ γ : ℝ → E N, γ 0 = p y ∧ HasDerivAt γ (Y y + fderiv ℂ p y (W y)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), proj_comp_distrib (γ τ) = κ (c.symm y) τ

theorem normalized_domain_open (pt : chart_transition_homogeneous) (h : flatness_data G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), flatness_data G ξ ε κ c W p Y (c.symm y) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  filter_upwards [((pt n N 0 J Z.M G ε c c p p x).1 h2).2, h3.eventually_analyticAt, h4.eventually_nhds, h5.eventually_nhds, c.eventually_right_inverse' h2.1] with y a1 a2 a3 a_le_t_minus_invR_times_J_with_Q e
  refine ⟨⟨h1, a1, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [a2, a3, a_le_t_minus_invR_times_J_with_Q]

theorem neighborhood_preserves_condition (pt : chart_transition_homogeneous) (h : flatness_data G ξ ε κ c W p Y x) : ∀ᶠ x' in 𝓝 x, flatness_data G ξ ε κ c W p Y x' := by
  filter_upwards [(c.continuousAt h.1.2.1.1).eventually (normalized_domain_open pt h), c.eventually_left_inverse h.1.2.1.1] with z a e
  rwa [e] at a

theorem sum_is_type_fn (fl : local_frame_properties) (h : flatness_data G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (correction_direction p Y) y := by
  filter_upwards [h.1.2.1.2, h.1.2.2.1.eventually_analyticAt] with y a b
  exact (fl n N p Y y a.1).2.2.2.2.2.1 (b.contDiffAt.restrict_scalars ℝ)

theorem commute_with_ring_hom (fl : local_frame_properties) {y : E n} (i : nondegenerate_analytic_point p y) (w : E n) : correction_direction p (fun _ => Y y + fderiv ℂ p y w) y = w + correction_direction p Y y := by
  refine ((fl n N p _ y i).2.2.2.2.1 _).2 fun u => ?_
  have e : Y y + fderiv ℂ p y w - fderiv ℂ p y (w + correction_direction p Y y) = Y y - fderiv ℂ p y (correction_direction p Y y) := by
    rw [map_add]
    abel
  exact (congrArg (fisher_metric_coefficient (p y) · (fderiv ℂ p y u)) e).trans (((fl n N p Y y i).2.2.2.2.1 _).1 rfl u)

theorem ring_equiv_agrees_on_adjoin (fl : local_frame_properties) (pt : chart_transition_homogeneous) (h : flatness_data G ξ ε κ c W p Y x) (h' : flatness_data G ξ ε κ c' W' p' Y' x) :
    (W' + correction_direction p' Y') (c' x) = sqrt_eight_lambda_eta c c' (c x) ((W + correction_direction p Y) (c x)) := by
  obtain ⟨-, a, s, multi_index_sub_add_single, hs⟩ := (pt n N 0 J Z.M G ε c c' p p' x).2 ((pt n N 0 J Z.M G ε c c p p x).1 h.1.2.1).1 ((pt n N 0 J Z.M G ε c' c' p' p' x).1 h'.1.2.1).1
  have l := c.left_inv h.1.2.1.1
  have l' := c'.left_inv h'.1.2.1.1
  have i := h.1.2.1.2.self_of_nhds
  have i' := h'.1.2.1.2.self_of_nhds
  obtain ⟨-, γ, g_at_base, g1, g2⟩ := h.2.self_of_nhds
  obtain ⟨-, γ', h_g_exists_3, modular_existence_of_good_triple, h_mul_le_mul_23⟩ := h'.2.self_of_nhds
  rw [l] at g2
  rw [l'] at h_mul_le_mul_23
  have z := hs.self_of_nhds.2
  rw [l] at z
  obtain ⟨b, hb⟩ := ae_proportional (s := s (c x)) g1 modular_existence_of_good_triple (h_g_exists_3.trans_ne i'.2.1.1) (by rw [g_at_base, h_g_exists_3, z])
    ((g2.and h_mul_le_mul_23).mono fun τ u i j => congrFun (congrFun (u.1.trans u.2.symm) i) j)
  have e : (c' ∘ c.symm) (c x) = c' x := congrArg c' l
  have := ((fl n N p (fun _ => Y (c x) + fderiv ℂ p (c x) (W (c x))) (c x) i.1).2.2.2.2.2.2.2 p' (fun _ => Y' (c' x) + fderiv ℂ p' (c' x) (W' (c' x))) (c' ∘ c.symm) s b
    (by rw [e]; exact i'.1) a multi_index_sub_add_single (hs.mono fun _ u => u.2)).2 (hb.trans (by rw [g_at_base]))
  rw [e, commute_with_ring_hom fl i.1, commute_with_ring_hom fl i'.1] at this
  exact this

theorem additive_rank_one_proportionality_and_smooth_section_extension {μ ν : Z.M → E n →L[ℝ] E n} (h : schanuel_constants μ c W x) (h' : schanuel_constants ν c W' x) : schanuel_constants (μ + ν) c (W + W') x := by
  refine ⟨h.1, h.2.1, (h.2.2.and h'.2.2).mono fun y ⟨a, b⟩ => ⟨a.1.add b.1, ?_⟩⟩
  have e : pullback_endomorphism (μ + ν) c y = pullback_endomorphism μ c y + pullback_endomorphism ν c y := by
    simp only [pullback_endomorphism, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have u : ∀ X Y : E n →L[ℝ] E n, P_monotone_decreasing (X + Y) = P_monotone_decreasing X + P_monotone_decreasing Y := fun X Y => polarization_j_conjugation _ X Y
  rw [e, fderiv_add (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), u, u, a.2, b.2]

theorem lift_concat (fl : local_frame_properties) (pt : chart_transition_homogeneous) (co : cochain_uniqueness) (κ : Z.M → ℝ → sq_matrix N) {μ₀ : Z.M → E n →L[ℝ] E n} (h₀ : homogeneous_ideal_vanishing_condition (n := n) d G ξ ε μ₀) :
    ∃ μ' : Z.M → E n →L[ℝ] E n, (∀ c W p Y x, flatness_data G ξ ε κ c W p Y x → schanuel_constants μ' c W x) ∧
      ((∀ x, ∃ c W p Y, flatness_data G ξ ε κ c W p Y x) → ∀ μ, homogeneous_ideal_vanishing_condition (n := n) d G ξ ε μ → global_connection_exists (μ' - μ)) := by
  obtain ⟨c1, c2⟩ := co n Z (fun c U x => ∃ W p Y, flatness_data G ξ ε κ c W p Y x ∧ U = W + correction_direction p Y) (by
    rintro c _ x ⟨W, p, Y, h, rfl⟩
    refine ⟨h.1.1, h.1.2.1.1, ?_⟩
    filter_upwards [h.2, sum_is_type_fn fl h, normalized_domain_open pt h] with y a b e
    exact ⟨a.1.add b, W, p, Y, e, rfl⟩)
  obtain ⟨ν, hν⟩ := c1 (by
    rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    have z : ∀ᶠ y in 𝓝 (c x), (W' + correction_direction p' Y') (c' (c.symm y)) - sqrt_eight_lambda_eta c c' y ((W + correction_direction p Y) y) = 0 := by
      filter_upwards [normalized_domain_open pt h, (c.tendsto_symm h.1.2.1.1).eventually (neighborhood_preserves_condition pt h'), c.eventually_right_inverse' h.1.2.1.1] with y a b e
      have := ring_equiv_agrees_on_adjoin fl pt a b
      rw [e] at this
      exact sub_eq_zero.2 this
    exact z.eventually_nhds.mono fun y a => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq a)
  have l : ∀ c W p Y x, flatness_data G ξ ε κ c W p Y x → schanuel_constants (μ₀ + ν) c W x := fun c W p Y x h => by
    have := additive_rank_one_proportionality_and_smooth_section_extension (h₀.2.2 c p Y x h.1) (hν c _ x ⟨W, p, Y, h, rfl⟩)
    rwa [show -correction_direction p Y + (W + correction_direction p Y) = W by abel] at this
  refine ⟨μ₀ + ν, l, fun a μ h => c2 ?_ _ _ fun x => ?_⟩
  · rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    exact ring_equiv_agrees_on_adjoin fl pt h h'
  · obtain ⟨c, W, p, Y, b⟩ := a x
    exact ⟨c, W, _, l c W p Y x b, h.2.2 c p Y x b.1, W, p, Y, b, sub_neg_eq_add _ _⟩
end

variable {G : E k → J → hermitian_complex_structure N} {O : Set (E k)} {Z : E k → compact_riemannian_manifold_data n} {ε : ∀ t, (Z t).M → sq_matrix N} {s : E k} {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {D : Set (E n × E k)}
  {c₀ : refined_local_solution_data n (Z s).M} {c : ∀ t : O, refined_local_solution_data n (Z t).M} {φ : E n × E k → E n} {P : E n × E k → E N}

def embed_real_vector (ε : ∀ t, (Z t).M → sq_matrix N) (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (t : O) (v : E k) (x : (Z t).M) (τ : ℝ) : sq_matrix N :=
  if h : t.1 + τ • v ∈ O then ε (t.1 + τ • v) (Φ ⟨_, h⟩ ((Φ t).symm x)) else 0

theorem lifted_data (m : trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P) (t : O) (v : E k) {ξ : J → hermitian_complex_structure N} {y : E n} (hy : (y, t.1) ∈ D)
    (l : Loc (G t) ξ (ε t) (c t) (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y))) : ∃ W,
      flatness_data (G t) ξ (ε t) (embed_real_vector ε Φ t v) (c t) W (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y)) ∧
        fderiv ℝ W (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (E n) (E n), ∀ y, (y, t.1) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det :=
    ⟨c₀.symm.trans ((Φ t).toOpenPartialHomeomorph.trans (c t)), fun y a => ⟨⟨(m.sub a).1, trivial, (m.eq t y a).2.1.1⟩, (m.eq t y a).1, m.det _ a⟩⟩
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := inv_2 m.isOpen m.smooth hy e he v
  refine ⟨_, ⟨l, ?_⟩, choice_alpha_exponential_bound⟩
  rw [(m.eq t y hy).1]
  refine choice_I2_lower_bound.mono ?_
  rintro _ ⟨z, a, rfl⟩
  have u : e.symm (φ (z, t)) = z := by rw [← (he z a).2.1, e.left_inv (he z a).1]
  refine ⟨cont_diff_at_fderiv_phi_symm m.isOpen m.smooth a e he v, fun τ => P (φ (z, t.1 + τ • v), t.1 + τ • v), by simp, ?_, (eventually_in_domain_along_direction m.isOpen a v).mono fun τ b => ?_⟩
  · simp only [u]
    exact main_result_134 m.isOpen m.smooth a (m.eq t z a).2.2.2.1 v
  · have o : t.1 + τ • v ∈ O := (m.sub b).2
    have q := m.eq ⟨_, o⟩ z b
    have r := q.2.1.2.self_of_nhds.2.2.1
    rw [(c ⟨_, o⟩).left_inv q.2.1.1, q.1] at r
    rw [embed_real_vector, dif_pos o, ← (m.eq t z a).1, (c t).left_inv (m.eq t z a).2.1.1, Homeomorph.symm_apply_apply]
    exact r
end derivation_transfer_character_space

open derivation_transfer_character_space in
theorem main_implication_chain_spectral_sl2_analytic_9 : local_frame_properties → chart_transition_homogeneous → cochain_uniqueness → characteristic_class_existence → local_trivialization_cover → property_equivalence_existence → cocycle_difference_vanishes := by
  intro fl pt co family_restrict_to_inl membership_predicate_from_set_family cl n N k d a b J _ U G Z ε fg_implies_finite_span pj s hs
  obtain ⟨O, nhds_eventually, over_spec_of, over_spec, Φ, mv⟩ := membership_predicate_from_set_family n N k d a b J U G Z ε fg_implies_finite_span pj s hs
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
  refine ⟨O, over_spec_of, over_spec, Φ, μ', ⟨nhds_eventually, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (over_spec t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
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
