import Proofs.adjoin_height_transfer
import Proofs.cone_lift_house_bound

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height
open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

namespace bounded_height_framework.height_valuation_transfer

theorem transfer_full_condition_holds : transfer_full_condition := by
  classical
  intro h_diagram_equiv diagram_relation_equivalence_proof smooth h_range_membership invertible_matrix_opens h_smooth_13 L K _ _ _ _ _ X Δ n E Y homogeneous_submodule_as_span hgt
  have pred_trace_hyp : smooth_locus_def X := homogeneous_submodule_as_span.2.1
  obtain ⟨h_second_7, p, -, h_trunc_error_bound, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((h_diagram_equiv L K X Δ n homogeneous_submodule_as_span).2 E p h_second_7 h_trunc_error_bound).1 hgt
  have last_component_3 : Δ.delta_solution_property m (fun a => (τ a : K)) fun i => (f i : K) := (diagram_relation_equivalence_proof L K X Δ n p m _ _ homogeneous_submodule_as_span).1 htf
  obtain ⟨r, t, nonvanishing_quotient_injectivity, G₀, hti, hT₀, hbound⟩ :=
    adjoin_transfer_implies_height_bound h_range_membership L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) h_trunc_error_bound last_component_3
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, gz_nonzero, hbo⟩ := invertible_matrix_opens L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X pred_trace_hyp
  let carlson_prop : Finset K := nonvanishing_quotient_injectivity ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun j_invariant_like : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn j_invariant_like.1 j_invariant_like.2))
  obtain ⟨A₁, hA₁⟩ := h_range_membership L K (Set.range X.x) carlson_prop
  refine ⟨G, g, A₀ ∪ A₁, hG, gz_nonzero, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps term_gekrqf => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_a_apply := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have h_ih_result_5 : ∀ a ∈ carlson_prop, a ∈ galois_descent_specialization_result X F := fun a ha =>
    adjoin_subset_valuation_ring_height_valuation_transfer ((h_a_apply a ha).1 (by rw [X.adjoin_eq_top_4]; trivial))
  obtain ⟨B, φ, center_eq_comap_3⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : pointed_stalk_hom K F := ⟨B, φ⟩ with hs
  have forall_lt_length_2 : specialization_compatibility_height_valuation_transfer X s.A s.φ y := center_eq_comap_3
  obtain ⟨T, log_norm_bound_2, h_continuous_4⟩ := h_smooth_13 F S
  have co_intertwining : valuation_ring_solution_bound Δ T y := h_continuous_4 L K X Δ y hcp
  set z := comp (trivial_valuation_height_valuation_transfer F) s with hz
  have h_z_in_analytic : ∀ a ∈ s.A, a ∈ z.A := fun a ha => comp_domain_mem_iff.2 ⟨ha, Subring.mem_top _⟩
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ a, z.val a = s.val a := fun a => by rw [hz, comp_val_apply, trivial_valuation_val_id]
  have cone_satisfaction : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.repackage_diophantine_tuple.degree_preservation_with_transcendental z w := fun w hw =>
    cone_lift_house_bound_main L K X Δ F F s (trivial_valuation_height_valuation_transfer F) y T w forall_lt_length_2 co_intertwining (polynomial_ring_is_integral_closure F)
      (fun j l => h_ih_result_5 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [trivial_valuation_val_id]; exact hw c hc⟩)
  have h_frobenius_defect_eq : schneider_transcendence_height.valuation_integrality_condition_schneider_transcendence_height z nonvanishing_quotient_injectivity := fun a ha => by
    rcases forall_lt_length_2.1 a (h_ih_result_5 a (by simp [carlson_prop, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (h_z_in_analytic a h)
    · exact Or.inr ⟨h_z_in_analytic _ h, by rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral, val_agrees_with_phi_height_bound_roth_theorem_2 s h]; exact h0⟩
  obtain ⟨h_log_height_nonneg_2, h_mid_4, h_cone_fibration⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 center_eq_comap_3 hmaps term_gekrqf
  have h_cover_20 : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => h_z_in_analytic _ (h_mid_4 a ha (h_ih_result_5 _ (by simp [carlson_prop, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact h_z_in_analytic _ (forall_lt_length_2.val_algebraMap_eq_id (q : F)).1
  have h_q_ne_zero_5 : Q 0 ≠ 0 := fun h => h_log_height_nonneg_2 (by simp [h])
  have frame_derivative_formula : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := h_cone_fibration i (h_ih_result_5 _ (by simp [carlson_prop]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, val_agrees_with_phi_height_bound_roth_theorem_2 s h]; exact hQi)
    rw [e1, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, e2, mul_div_cancel_left₀ _ h_q_ne_zero_5]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := nonneg_log_discriminant F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (finite_place_abs_norm_gt_one w).le
  have h_sum_log_height : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact log_norm_bound_2
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have log_height_bound : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd h_frobenius_defect_eq h_cover_20 hq cone_satisfaction (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [frame_derivative_formula] at h1
    have h_log_height_nonneg_4 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have h_max_bound_2 : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_log_height_nonneg_4
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left h_max_bound_2 (abs_nonneg _)
      _ = _ := by ring
  have h_q_exists_8 : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [h_q_exists_8]
        exact logHeight_smul_eq_logHeight _ h_q_ne_zero_5
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := schneider_transcendence_height.valuation_height_transcendence.log_height_le_sum_log_height_one_height_bounds_valuations _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => log_height_bound i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end bounded_height_framework.height_valuation_transfer
