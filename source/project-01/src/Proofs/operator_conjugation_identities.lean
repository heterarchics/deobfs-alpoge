import Proofs.manifold_chart_structure
import Proofs.conjugation_derivative_approx

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace fourier_series_properties

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem g_function_subtractive (X Y : E n →L[ℝ] E n) : G.shift_deriv (X - Y) = G.shift_deriv X - G.shift_deriv Y := by
  unfold clifford_module_structure.shift_deriv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem exists_bounded_operator_norm : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.shift_deriv X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖eval_composed_with_w_is_zero j‖ * ‖G.a' j‖ + c * ‖conjugate_clm (eval_composed_with_w_is_zero j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.shift_deriv X‖ ≤ ∑ j, (c * ‖eval_composed_with_w_is_zero j‖ * ‖G.a' j‖ + c * ‖conjugate_clm (eval_composed_with_w_is_zero j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold clifford_module_structure.shift_deriv
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem rep_linearity_expansion {Z₀ Z : compact_riemannian_manifold_data n} (K₀ : cone_data_transcendence_cone_existence G Z₀) (K : cone_data_transcendence_cone_existence G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : refined_local_solution_data n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • conjugate_operator e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (conjugate_operator e e' Y₁ u)) c y + G.rep (K₀.ι (conjugate_operator e e' Y₂ u)) c y) := by
  simp only [clifford_module_structure.rep, conjugate_operator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : Gamma_properties) (h3 : clifford_module_axioms) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.shift_deriv X * G.Γ P = G.shift_deriv (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.shift_deriv X = G.shift_deriv (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem evaluation_2 (h2 : Gamma_properties) (h3 : clifford_module_axioms) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : P_monotone_decreasing X = P_monotone_decreasing M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.a_component M * G.Γ P') w + (G.Γ A' * G.b_component M * G.Γ P') w) =
      (-I) • G.shift_deriv (P * complex_structure_I n * A - P' * complex_structure_I n * A' - P' * (complex_structure_I n * X - X * complex_structure_I n) * A') w := by
  have hN : G.N = (-I) • G.shift_deriv (complex_structure_I n) := (h3 n V G).2.2.2.2.1
  have hk : G.a_component M = G.a_component X := by unfold clifford_module_structure.a_component; rw [hX]
  have hk' : G.b_component M = G.b_component X := by unfold clifford_module_structure.b_component; rw [hX]
  have h5 : (-I) • G.shift_deriv (complex_structure_I n * X - X * complex_structure_I n) = (2 : ℂ) • (G.a_component X + G.b_component X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have one_le_I1 : G.Γ A * G.N * G.Γ P = (-I) • G.shift_deriv (P * complex_structure_I n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have one_le_two_pow_nat : G.Γ A' * G.N * G.Γ P' = (-I) • G.shift_deriv (P' * complex_structure_I n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have one_le_Co_choice_cardinality_bounds_2 : (2 : ℂ) • (G.Γ A' * G.a_component X * G.Γ P' + G.Γ A' * G.b_component X * G.Γ P') =
      (-I) • G.shift_deriv (P' * (complex_structure_I n * X - X * complex_structure_I n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have K_Co_le : (2 : ℂ) • ((G.Γ A' * G.a_component X * G.Γ P') w + (G.Γ A' * G.b_component X * G.Γ P') w) =
      (-I) • G.shift_deriv (P' * (complex_structure_I n * X - X * complex_structure_I n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) one_le_Co_choice_cardinality_bounds_2
  rw [hk, hk', K_Co_le, one_le_I1, one_le_two_pow_nat, g_function_subtractive, g_function_subtractive]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem local_invertibility_and_rep_transform (h : full_hypotheses) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → compact_riemannian_manifold_data n} {Z₀ : compact_riemannian_manifold_data n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : refined_local_solution_data n Z₀.M} {c : ∀ t : O, refined_local_solution_data n (Z t).M}
    {φ : E n × B → E n} (hm : local_chart_family O Z Z₀ Φ μ 𝓢) (hl : local_chart_data_spectral_sl2_analytic O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : cone_data_transcendence_cone_existence G Z₀}
    {K : ∀ t, cone_data_transcendence_cone_existence G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, representation_compatibility K₀ (K t) (Φ t) (e t) ∧ representation_compatibility (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).commutes_with_family X a → ∀ u, G.rep (K₀.ι (conjugate_operator (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.bundle_endomorphism_rep a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : all_charts_admissible (Φ ⟨t, ht⟩) := (h.eval_subst_valuation n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : smooth_chart_with_positive_determinant c₀ := ((h.D1 n Z₀).1 c₀ hl.h_diff_chart).1
  have st : smooth_chart_with_positive_determinant (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.c_prime_is_valid ⟨t, ht⟩)).1
  have pointwise_subset_of_family_eq : smooth_chart_with_positive_determinant (lift_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.poly_q n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (lift_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold lift_2
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : lift_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : sqrt_eight_lambda_eta c₀ (lift_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold sqrt_eight_lambda_eta
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 pointwise_subset_of_family_eq _ ⟨hx, hxb⟩).2.2.2.2.1
  have sum_type_cardinality_bound := ((h.D1 n Z₀).2.2.2.1 _ c₀ pointwise_subset_of_family_eq s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 sum_type_cardinality_bound
  refine ⟨sqrt_eight_lambda_eta (lift_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, sum_type_cardinality_bound, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.matrix_bound_from_data n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end fourier_series_properties

theorem implies_main_result_spectral_sl2_analytic_2 : full_hypotheses → differentiability_linear_approximation := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.quadratic_form_bounds_and_norm_estimates n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.h_diff_chart).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, fderiv_of_smooth_map_differentiable⟩ := fourier_series_properties.exists_bounded_operator_norm G
  obtain ⟨hA, hA'⟩ := h.kernel_vanishes_on_range_complement n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := fourier_series_properties.local_invertibility_and_rep_transform h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [conjugation_approximation.equiv_map_transitivity hl.isOpen hA hu (complex_structure_I n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub integral_valued_implies_bounded_denominator).2
  obtain ⟨P, p1, p2, h_bound_61, hP⟩ := fourier_series_properties.local_invertibility_and_rep_transform h hm hl hp t ht y integral_valued_implies_bounded_denominator
  obtain ⟨P', p1', p2', hPs, hP'⟩ := fourier_series_properties.local_invertibility_and_rep_transform h hm hl hp s hs y norm_inv_two_rat_le_one
  obtain ⟨X, hX1, hX2⟩ := hl.tuple_l_a_P_Q_R ⟨s, hs⟩ y (t - s) norm_inv_two_rat_le_one
  have hb : ‖P * complex_structure_I n * fderiv ℝ (fun y' => φ (y', t)) y - P' * complex_structure_I n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (complex_structure_I n * X - X * complex_structure_I n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) norm_inv_two_rat_le_one).2 (t - s)).2.symm)
  have linear_factor_bound_expression_positivity : ∀ r, (K r).commutes_with_family (K r).P.N fun _ => G.N := fun r =>
    (h.operator_lift_algebra n V G (Z r) (K r)).1 _ ((h.ring_hom_valuation_descend n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have ceil_t_pow := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.eval_subst_valuation n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.ring_hom_valuation_descend n V G (Z t)).2.2.1 _ (hl.c_prime_is_valid ⟨t, ht⟩) _ h_bound_61
  have d2 := (h.ring_hom_valuation_descend n V G (Z s)).2.2.1 _ (hl.c_prime_is_valid ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (linear_factor_bound_expression_positivity t) u
  have e2 := hP' _ _ (linear_factor_bound_expression_positivity s) u
  have phi_preserves_sum_condition := hP' _ _ ceil_t_pow.1 u
  have bounded_rational_projection_from_linear_map := hP' _ _ ceil_t_pow.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at phi_preserves_sum_condition
  rw [(d2.2.2.2.2.2.2.1 _).2] at bounded_rational_projection_from_linear_map
  have key := fourier_series_properties.rep_linearity_expansion G K₀ (K s) (conjugate_operator (e t) (e' t) (K t).P.N) (conjugate_operator (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).a_component (μ s (t - s))) ((K s).b_component (μ s (t - s))) u c₀ y
  rw [e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map] at key
  have F_a_relation := key.trans (fourier_series_properties.evaluation_2 G h.G2 h.field_torsion_bound p1 p2 p1' p2' hX1 _)
  refine (congrArg norm F_a_relation).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((fderiv_of_smooth_map_differentiable _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end ideal_saturation_main_theorems.spectral_sl2_analytic
