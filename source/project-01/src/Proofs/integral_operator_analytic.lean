import Proofs.fisher_metric_correction
import Proofs.homogeneous_poly_identities
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace Box_g6_eval
variable {n N d : ℕ} {J M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {G ξ index_map_x : J → hermitian_complex_structure N} {ε : M → sq_matrix N} {c c' : refined_local_solution_data n M} {p p' Y Y' : E n → E N} {x : M}
theorem drop_prefix_x (p Y Y' : E n → E N) (a : ℂ) : correction_direction p (a • Y + Y') = a • correction_direction p Y + correction_direction p Y' := funext fun y => by
  have : (fun l => fisher_metric_coefficient (p y) ((a • Y + Y') y) (primrec_encode_pair_iff p y l)) = a • (fun l => fisher_metric_coefficient (p y) (Y y) (primrec_encode_pair_iff p y l)) + fun l => fisher_metric_coefficient (p y) (Y' y) (primrec_encode_pair_iff p y l) := funext fun l => by
    show fisher_metric_coefficient (p y) (a • Y y + Y' y) (primrec_encode_pair_iff p y l) = a * fisher_metric_coefficient (p y) (Y y) (primrec_encode_pair_iff p y l) + fisher_metric_coefficient (p y) (Y' y) (primrec_encode_pair_iff p y l)
    simp only [fisher_metric_coefficient, inner_product_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  show correction_direction p (a • Y + Y') y = a • correction_direction p Y y + correction_direction p Y' y
  rw [correction_direction, this, Matrix.add_vecMul, Matrix.smul_vecMul]
  rfl
theorem forall_from_sigma_predicate (a : ℂ) (X X' : E n →L[ℝ] E n) : P_monotone_decreasing (a • X + X') = a • P_monotone_decreasing X + P_monotone_decreasing X' := by
  ext u i
  simp [P_monotone_decreasing, complex_structure_I]
  ring
theorem coefficient_zero_on_inr (X : E n →L[ℂ] E n) : P_monotone_decreasing (X.restrictScalars ℝ) = 0 := by
  ext u i
  simp [P_monotone_decreasing, complex_structure_I, ← mul_assoc]
theorem loc_additive (a : ℂ) (h : Loc G ξ ε c p Y x) (h' : Loc G index_map_x ε c p Y' x) : Loc G (a • ξ + index_map_x) ε c p (a • Y + Y') x := by
  refine ⟨h.1, h.2.1, (h.2.2.1.const_smul (c := a)).add h'.2.2.1, ?_⟩
  filter_upwards [h.2.2.2, h'.2.2.2] with y u v j
  have e : polynomial_evaluation_pairing G (p y) ((a • Y + Y') y) j = a * polynomial_evaluation_pairing G (p y) (Y y) j + polynomial_evaluation_pairing G (p y) (Y' y) j := by
    simp only [polynomial_evaluation_pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Pi.add_apply, Pi.smul_apply, map_add, smul_eval]
  linear_combination a * u j + v j
theorem torus_section {μ μ' : M → E n →L[ℝ] E n} {W W' : E n → E n} (a : ℂ) (h : schanuel_constants μ c W x) (h' : schanuel_constants μ' c W' x) : schanuel_constants (a • μ + μ') c (a • W + W') x := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, h'.2.2, c.open_target.mem_nhds (c.map_source h.2.1)] with y u v m
  have d1 := u.1.differentiableAt (by simp)
  have d2 := v.1.differentiableAt (by simp)
  have e : pullback_endomorphism (a • μ + μ') c y = a • pullback_endomorphism μ c y + pullback_endomorphism μ' c y := by
    have o : continuous_linear_map c y = _ := (h.1 (c.symm y) (c.symm y) ⟨c.map_target m, mem_chart_source _ _⟩).2.fderiv_restrictScalars ℝ
    refine ContinuousLinearMap.ext fun w => ?_
    show continuous_linear_map c y (a • μ (c.symm y) (toP c y w) + μ' (c.symm y) (toP c y w)) = a • continuous_linear_map c y (μ (c.symm y) (toP c y w)) + continuous_linear_map c y (μ' (c.symm y) (toP c y w))
    rw [o, ContinuousLinearMap.coe_restrictScalars', map_add, map_smul]
  refine ⟨(u.1.const_smul a).add v.1, ?_⟩
  rw [e, forall_from_sigma_predicate, u.2, v.2, ← forall_from_sigma_predicate]
  exact congrArg P_monotone_decreasing ((d1.hasFDerivAt.const_smul a).add d2.hasFDerivAt).fderiv.symm
theorem integral_operator_analytic (f : local_frame_properties) (h : Loc G 0 ε c p Y x) : AnalyticAt ℂ (correction_direction p Y) (c x) := by
  refine ((f n N p Y (c x) h.2.1.2.self_of_nhds.1).2.2.2.2.2.2.1 h.2.2.1).2 ?_
  filter_upwards [h.2.1.2, h.2.2.2] with y u v
  exact (u.2.2.2 _).1 (funext fun j => by simpa using v j)
theorem of_target (f : local_frame_properties) (t : chart_transition_homogeneous) (h : Loc G ξ ε c p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (-correction_direction p Y) y ∧ Loc G ξ ε c p Y (c.symm y) := by
  filter_upwards [h.2.1.2, ((t n N 0 J M G ε c c p p x).1 h.2.1).2, h.2.2.1.eventually_analyticAt, h.2.2.2.eventually_nhds, c.eventually_right_inverse' h.2.1.1] with y u v a z e
  exact ⟨((f n N p Y y u.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, h.1, v, e.symm ▸ a, e.symm ▸ z⟩
theorem move (f : local_frame_properties) (t : chart_transition_homogeneous) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : complex_differentiable_chart c) (hp : sieve_parameter_conditions G ε c p x) (h : Loc G ξ ε c' p' Y' x) :
    AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ Y, Loc G ξ ε c p Y x ∧ ∀ᶠ y in 𝓝 (c x), correction_direction p' Y' (c' (c.symm y)) = sqrt_eight_lambda_eta c c' y (correction_direction p Y y) := by
  obtain ⟨-, hτ, s, hs, e⟩ := (t n N d J M G ε c c' p p' x).2 ((t n N d J M G ε c c p p x).1 hp).1 ((t n N d J M G ε c' c' p' p' x).1 h.2.1).1
  have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hp.1)
  have T : Tendsto (c' ∘ c.symm) (𝓝 (c x)) (𝓝 (c' x)) := e0 ▸ hτ.continuousAt.tendsto
  refine ⟨hτ, fun y => (s y)⁻¹ • Y' (c' (c.symm y)), ⟨hc, hp, (hs.inv e.self_of_nhds.1).smul (h.2.2.1.comp_of_eq hτ e0), ?_⟩, ?_⟩
  · filter_upwards [e, T.eventually h.2.2.2] with y u v j
    have w : polynomial_evaluation_pairing G (p' (c' (c.symm y))) (Y' (c' (c.symm y))) j + eval (p' (c' (c.symm y))) (ξ j) = 0 := v j
    rw [u.2, ← smul_inv_smul₀ u.1 (Y' (c' (c.symm y))), polynomial_evaluation_pairing, euler_homogeneous_identity_homogeneous_polynomial_identities_and_integral_operators (hG j), lie_tangent_space (hξ j), ← mul_add] at w
    exact (mul_eq_zero.1 w).resolve_left (pow_ne_zero _ u.1)
  · filter_upwards [e.eventually_nhds, hp.2, T.eventually h.2.1.2, hτ.eventually_analyticAt, hs.eventually_analyticAt] with y u v w a b
    exact ((f n N p (fun y => (s y)⁻¹ • Y' (c' (c.symm y))) y v.1).2.2.2.2.2.2.2 p' Y' (c' ∘ c.symm) s 0 w.1 a b (u.mono fun z q => q.2)).2
      (by rw [zero_smul, add_zero]; exact (smul_inv_smul₀ u.self_of_nhds.1 _).symm)
theorem ex (f : local_frame_properties) (t : chart_transition_homogeneous) (co : cochain_uniqueness) {Z : compact_riemannian_manifold_data n} {ε : Z.M → sq_matrix N} (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d)
    (h : ∀ x, ∃ (c : refined_local_solution_data n Z.M), ∃ p Y, Loc G ξ ε c p Y x) : ∃ μ, homogeneous_ideal_vanishing_condition (n := n) d G ξ ε μ := by
  obtain ⟨μ, hμ⟩ := (co n Z (fun c W x => ∃ p Y, Loc G ξ ε c p Y x ∧ W = -correction_direction p Y) (by
    rintro c _ x ⟨p, Y, l, rfl⟩
    exact ⟨l.1, l.2.1.1, (of_target f t l).mono fun y u => ⟨u.1, p, Y, u.2, rfl⟩⟩)).1 (by
    rintro c _ c' _ x ⟨p, Y, l, rfl⟩ ⟨p', Y', l', rfl⟩
    obtain ⟨hτ, Y₁, l₁, e⟩ := move f t hG hξ l.1 l.2.1 l'
    have l₂ := loc_additive (-1) l₁ l
    rw [neg_one_smul ℂ ξ, neg_add_cancel] at l₂
    have q : (fun y => (-correction_direction p' Y') (c' (c.symm y)) - sqrt_eight_lambda_eta c c' y ((-correction_direction p Y) y)) =ᶠ[𝓝 (c x)] fun y => fderiv ℂ (c' ∘ c.symm) y (correction_direction p ((-1 : ℂ) • Y₁ + Y) y) := by
      filter_upwards [e, hτ.eventually_analyticAt] with y u a
      rw [drop_prefix_x, neg_one_smul, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, u, sqrt_eight_lambda_eta, a.differentiableAt.fderiv_restrictScalars ℝ,
        ContinuousLinearMap.coe_restrictScalars', map_add, map_neg, map_neg, sub_neg_eq_add]
    filter_upwards [q.eventually_nhds, hτ.fderiv.eventually_analyticAt, (integral_operator_analytic f l₂).eventually_analyticAt] with y u a b
    exact (a.differentiableAt.clm_apply b.differentiableAt).congr_of_eventuallyEq u)
  refine ⟨μ, hξ, fun c p x hc hp => ?_, fun c p Y x l => hμ c _ x ⟨p, Y, l, rfl⟩⟩
  obtain ⟨c', p', Y', l⟩ := h x
  exact (move f t hG hξ hc hp l).2.imp fun _ u => u.1
end Box_g6_eval
open Box_g6_eval in
theorem opaque_conditional_main_statement : local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → cochain_uniqueness → characteristic_class_existence := by
  intro f t ge gc co
  refine ⟨fun n N d J G ξ Z ε h => ⟨ex f t co h.form, ⟨fun j => isHomogeneous_zero _ _ _, fun c p x hc hp => ⟨0, hc, hp, analyticAt_const, .of_forall fun y j => by simp [polynomial_evaluation_pairing]⟩,
    fun c p Y x l => ⟨l.1, l.2.1.1, ?_⟩⟩, fun μ hμ => ?_⟩, fun n N k d a b J _ U G Z ε hF hP s hs v => ?_⟩
  · filter_upwards [of_target f t l, (integral_operator_analytic f l).neg.eventually_analyticAt] with y u a
    refine ⟨u.1, ?_⟩
    rw [a.differentiableAt.fderiv_restrictScalars ℝ, coefficient_zero_on_inr]
    simp [pullback_endomorphism, P_monotone_decreasing]
  · have loc : ∀ x, ∃ p Y, Loc G ξ ε (chartAt (E n) x) p Y x := fun x =>
      ((h.c_prime_is_valid _).1 (Z.c_prime_is_valid x) x (mem_chart_source _ x)).imp fun p hp => hμ.2.1 _ p x (Z.c_prime_is_valid x) hp
    refine ⟨fun x => ?_, fun μ' h' => ⟨0, fun x => ?_⟩, fun a index_map_x μ' h' => ⟨fun j => ((homogeneousSubmodule _ ℂ d).smul_mem a (hμ.1 j) : (a • ξ j).IsHomogeneous d).add (h'.1 j),
      fun c p x hc hp => ?_, fun c p Y x l => ?_⟩⟩
    · obtain ⟨p, Y, l⟩ := loc x
      exact ⟨_, _, hμ.2.2 _ p Y x l⟩
    · obtain ⟨p, Y, l⟩ := loc x
      have := torus_section (-1) (h'.2.2 _ p Y x l) (hμ.2.2 _ p Y x l)
      rw [neg_one_smul, neg_one_smul, neg_add_cancel, neg_add_eq_sub] at this
      have e : pullback_vector_field (0 : Z.M → E n) (chartAt (E n) x) = 0 := funext fun y => map_zero (continuous_linear_map (chartAt (E n) x) y)
      exact ⟨chartAt (E n) x, e.symm ▸ this⟩
    · obtain ⟨Y, l⟩ := hμ.2.1 c p x hc hp
      obtain ⟨Y', l'⟩ := h'.2.1 c p x hc hp
      exact ⟨_, loc_additive a l l'⟩
    · obtain ⟨Y₁, l₁⟩ := hμ.2.1 c p x l.1 l.2.1
      have l₂ := loc_additive (-a) l₁ l
      rw [neg_smul a ξ, neg_add_cancel_left] at l₂
      have := torus_section a (hμ.2.2 c p _ x l₁) (h'.2.2 c p _ x l₂)
      rwa [drop_prefix_x, neg_smul, smul_neg, neg_add, add_neg_cancel_left] at this
  have two : ∀ (c : refined_local_solution_data n (Z s).M) (P : E n × E k → E N) x, complex_differentiable_chart c → sieve_parameter_conditions (G s) (ε s) c (fun y => P (y, s)) x → AnalyticAt ℂ P (c x, s) →
      (∀ᶠ q in 𝓝 (c x, s), P q ∈ span_set (G q.2)) → Loc (G s) (tuple_l_a_P_Q_R d G s v) (ε s) c (fun y => P (y, s)) (fun y => fderiv ℂ P (y, s) (0, v)) x := fun c P x hc hp a z => by
    have i : AnalyticAt ℂ (fun y : E n => (y, s)) (c x) := analyticAt_id.prod analyticAt_const
    refine ⟨hc, hp, ((ContinuousLinearMap.apply ℂ (E N) ((0, v) : E n × E k)).analyticAt _).comp (a.fderiv.comp_of_eq i rfl), ?_⟩
    filter_upwards [i.continuousAt.tendsto.eventually a.eventually_analyticAt, i.continuousAt.tendsto.eventually z.eventually_nhds] with y u w j
    exact fg_implies_finite_span (G := fun s' => G s' j) (mem_of_superset (hF.isOpen.mem_nhds hs) fun s' m => hF.form s' m j) (fun α => (hF.holo j α s hs).differentiableAt)
      u.differentiableAt (w.mono fun q m => m.2 j) v
  refine ⟨ex f t co (hF.form s hs) (fun j => hom d _) fun x => ?_, two⟩
  obtain ⟨z, hz, e⟩ := (hP s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, subring_of_pairs, m1, rho_inv_mul_eq_one, -, implication_chain_14⟩ := ge n N k d a b J U G hF s hs z hz
  obtain ⟨galois_division_valuation, transfer_integral_closure⟩ := subring_of_pairs.mvpoly_eq_sum_monomials_from_support s rho_inv_mul_eq_one z ⟨hz, m1⟩ implication_chain_14
  obtain ⟨A, -, g, -, q⟩ := gc n N k d J G Ω D O l L P subring_of_pairs ⟨_, galois_division_valuation⟩
  obtain ⟨c, c1, -, c2⟩ := q s rho_inv_mul_eq_one (hF.form s hs) _ (ε s) (hP s hs).lines
  have galois_analytic_div : L z ∈ c.target := c1.ge galois_division_valuation
  have xs : x ∈ c.source := by
    have := (c2 _ (c.map_target galois_analytic_div)).2.1
    rw [c.right_inv galois_analytic_div, transfer_integral_closure, e] at this
    exact (hP s hs).lines.1.injective this ▸ c.map_target galois_analytic_div
  have stabilizer_axioms : (c x, s) ∈ D ×ˢ O := ⟨c1.le (c.map_source xs), rho_inv_mul_eq_one⟩
  exact ⟨c, _, _, two c P x (((hP s hs).c_prime_is_valid c).2 fun x' m => ⟨_, (c2 x' m).2.2⟩) (c2 x xs).2.2 (subring_of_pairs.and_of_pred _ stabilizer_axioms)
    (mem_of_superset ((subring_of_pairs.open_cover_sets.2.1.prod subring_of_pairs.open_cover_sets.2.2).mem_nhds stabilizer_axioms) fun q m => (subring_of_pairs.mem q.1 m.1 q.2 m.2).1.1)⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
