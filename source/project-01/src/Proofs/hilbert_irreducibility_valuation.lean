import Proofs.derivation_valuation_frame
import Proofs.nullstellensatz_chain
import Proofs.field_extension_degree
import Proofs.transcendence_basis_framework

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.C
open Filter hiding map

namespace ideal_saturation_main_theorems.K.field_data

def polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds (D : enriched_data) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, nonvanishing_with_ideal_membership (D.N - (D.n + 1)) D.d e D.G) → prime_ideal_property k D.G → linear_independence_condition_effective_nullstellensatz_framework D.n D.d D.a D.e D.G →
  valuation_membership_condition_effective_nullstellensatz_framework (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, herbrand_method_condition E k D.y τ ∧ nonvanishing_wronskian_condition D.n k D.G D.y τ

theorem all : structure_gauge_data → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → galois_descent_statement → prime_generation_criterion → finite_set_valuation_frame_property → height_bound_adjoin_top → eventual_homogeneous_form_property → ideal_generation_and_covering → E.distance_completeness polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds := by
  rintro o fb log2_color_count ii fin_measurable fourier_coefficient bi range_x_subset_elim_x_y ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, nonvanishing_with_ideal_membership (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, prime_ideal_property k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ linear_independence_condition_effective_nullstellensatz_framework n d a e G ∧ valuation_membership_condition_effective_nullstellensatz_framework (zero_adjoined_range y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have sum_is_type_fn := (o.smooth_case_iff_characterization N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ sum_is_type_fn).2 h2
  have fa : homogeneous_effective_property n d 0 0 G := ⟨hG, sum_is_type_fn, 0, (o.bounded_degree_equiv N d ℂ _ G hG n 0 0 0 hN sum_is_type_fn).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := derivation_frame_existence.primcodable_structure.mv_poly_subst_adjoin.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → zero_adjoined_range (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O integral_operator_analytic l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, integral_operator_analytic, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := floor_interval_norm_bounds.alg_indep_elim (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := floor_interval_norm_bounds.lift (K := K)
  have f₀ := floor_interval_norm_bounds.fg_implies_finite_span o.base_change_property _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.good_point_exists N n d K _ G₀ f₀ (floor_interval_norm_bounds.probability_x o.field o.gen φ _ (by rwa [floor_interval_norm_bounds.local_pairing_log, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.valuation_divisibility_axioms N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := floor_interval_norm_bounds.transcendence_basis_from_generic (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.main_result_6_2 ℂ R₂ (o.valuation_divisibility_axioms N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (log2_color_count N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, pair_zero_eq_eq, fr⟩ := fin_measurable K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) choice_I2_lower_bound choice_alpha_exponential_bound fun O hO => by
      have h := choice_K_times_bound_choice_cardinality_bounds_2 O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (range_x_subset_elim_x_y.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := fourier_coefficient _ K p M z τ f top choice_I2_lower_bound pair_zero_eq_eq fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (span_2 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) choice_lower_bound
  rw [floor_interval_norm_bounds.local_pairing_log, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨nat_index_eq, pair_two_eq_add⟩, pair_three_eq_mul⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, pair_three_eq_mul, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, nat_index_eq E⟩, pair_two_eq_add⟩⟩


theorem holds_commutation_under_algebra_map : structure_gauge_data → inductive_step_statement_effective_nullstellensatz_framework → prime_generation_criterion → primitive_recursive_height_discriminant → height_bound_from_form_property → ideal_generation_and_covering → representable_via polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds → height_bound_from_generators := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, weighted_root_sum, hh⟩ ⟨tuple_x, pb, hb⟩ ⟨r1, ce, perm_cond_apply, r2⟩ predicate_pullback_morphism
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.closure_under_arithmetic_2 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := predicate_pullback_morphism (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, poly_grade, entropy_bound_m, r_log_bound⟩ := o.monotone_majorization_2 (fun u => (2 * u) ^ ch u)
    ((o.closure_under_arithmetic_2 _ _).2 ((o.closure_under_arithmetic_2 _ _).2 (Computable.const 2) Computable.id).2.1 weighted_root_sum).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, perm_cond_apply.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => tuple_x (s₂ σ) * (g (s₂ σ) + 1), ((o.closure_under_arithmetic_2 _ _).2 (pb.comp p2) (ad (poly_grade.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 equiv_fin_to_finsupp gt go
  have nN := ((o.f_is_additive N n K _).2 ((o.f_is_additive N n K _).1 d 0 0 equiv_fin_to_finsupp).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, measurable_option_wrap⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have main_complexity_class_axioms_result := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [zero_adjoined_range, Set.image_insert_eq, map_zero, ← Set.range_comp] at main_complexity_class_axioms_result
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have h_exists_18 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 equiv_fin_to_finsupp
  rw [finrank_bound_by.commutation_of_map_and_gen o] at h_exists_18
  have pr : (saturation_2 (gen (span_2 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := equiv_fin_to_finsupp.integral ℂ φ
    rwa [← finrank_bound_by.commutation_of_map_and_gen o, ← show P = saturation_2 _ from Ideal.ext b]
  have ga : linear_independence_condition_effective_nullstellensatz_framework n d (cm σ) e (span_2 φ G) := by
    obtain ⟨pair_zero_eq_eq, R, _, _, x, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := gt
    obtain ⟨⟨R', _, _, j, det_valuation⟩, up⟩ := (o.valuation_divisibility_axioms N d K R _ G x pair_zero_eq_eq.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j eta2_over_eta3_cubed det_valuation
    obtain ⟨z, hz⟩ := finrank_bound_by.transcendence_basis_from_generic (det_valuation.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.derivation_axioms_2 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.valuation_divisibility_axioms N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) h_exists_18 (b.2 analytic_zeta_polynomial_dependence_result) e fun l => ?_
    obtain ⟨q, -, u⟩ := main_complexity_class_axioms_result.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, anticommuting_kernel_product, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), span_2 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.smooth_case_iff_characterization N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga main_complexity_class_axioms_result
  obtain ⟨τ, rfl, matrix_divisibility_implies_subspace_preservation⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 matrix_divisibility_implies_subspace_preservation measurable_option_wrap a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine finrank_bound_by.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((r_log_bound (s₁ σ + k + k)).trans (entropy_bound_m (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer
attribute [local irreducible] nonvanishing_with_ideal_membership prime_ideal_property linear_independence_condition_effective_nullstellensatz_framework herbrand_method_condition nonvanishing_wronskian_condition divisibility_condition_construction_data closure_under_ops_analytic_closure_operations extended_generator_family zero_adjoined_range transcendence_period_bounds arithmetical_definability.construction_data_bounded_families_cusp_forms.bounded_degree_condition_witness_weighted_valuation formula_in_context flatness_data adic_completion_fundamentals homogeneous_injective_system

theorem predicate_pullback_morphism : structure_extended_data → prop_galois_descent → prop_taylor_approximation → universal_pointwise_predicate polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : full_closure_structure := o.toanalytic_data.tofull_closure_structure
  have y := filtered_measure K hN
  have s1 : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).s + 1 := nat_val_add K hs (const_nat_is_pred 1)
  have n1 : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).n + 1 := nat_val_add K hn (const_nat_is_pred 1)
  have hc : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).N - ((D z).n + 1) := nat_val_sub K hN n1
  have transpose_J_fromRows_identity := filtered_measure K s1
  have zero_label := filtered_measure K hT
  have a1 := and_of_pred K (nat_val_le_is_prop K (const_nat_is_pred 1) ha) (nat_val_le_is_prop K n1 hN)
  have sz := (o.equiv_main_axioms_2.1 Γ _ zero_label).1 (fun z => (D z).y) hy
  have m := left_projection_relation K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b morphism_evaluation_at_points hb => (o.equiv_main_axioms_2.1 (Γ.index_reindexing_map fun z => Fin ((D z).s + 1)) _ (indexed_family_pullback_along_sigma K m y)).2 Z (fun z => (D z.1).G z.2) b morphism_evaluation_at_points hG hb
  have a2 := prop_val_forall_sigma_left K transpose_J_fromRows_identity (q (fun _ => Set.univ) (fun z => (D z.1).d) (compactness_and_coefficient_bounds.unit_family_is_valid K _) (natural_transform_pullback_morphism K m hd :)).2.2.1
  have a3 := prime_ideal_from_open_set.bounded_predicate_induction_step K hk (Φ := fun z e => nonvanishing_with_ideal_membership ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e coroot_commutes_with_other_e =>
    (o.equiv_resultant_prop Δ _ (indexed_family_pullback_along_sigma K c transpose_J_fromRows_identity) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (natural_transform_pullback_morphism K c hN :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (natural_transform_pullback_morphism K c hc :) (natural_transform_pullback_morphism K c hd :) coroot_commutes_with_other_e).1
  have g := gt Γ _ transpose_J_fromRows_identity (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have a_le_t_minus_invR_times_J_with_Q := (g k hn hd ha hk).1
  have iterated_double_bound_ackermann_five := (g (fun z => (D z).e) hn hd ha he).2
  have iterate_ack_four_le_ack_six := prop_val_forall_sigma_left K transpose_J_fromRows_identity (q (fun z => zero_adjoined_range (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ zero_adjoined_range (D z).y}) sz :) (natural_transform_pullback_morphism K m he :)).2.1
  have sg := (o.h_equiv_ring_ops_closed.2 Γ _ transpose_J_fromRows_identity (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have tsum_power_series := sup_over_finset K transpose_J_fromRows_identity (fin_suffix K (morphism_to_option_family K transpose_J_fromRows_identity hc) (morphism_to_option_family K y hc))
  have a7 := forall_measurable K y (Φ := fun z l => divisibility_condition_construction_data (zero_adjoined_range (D z).y) (D z).e (extended_generator_family ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.h_equiv_ring_ops_closed.1 Δ _ (indexed_family_pullback_along_sigma K c y)
    have x := p.1 l hl
    exact o.equiv_main_axioms_2.2.1 Δ _ (indexed_family_pullback_along_sigma K c tsum_power_series) (fun b => (D (σ b)).N) (fun b => extended_generator_family ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (natural_transform_pullback_morphism K c hN :)
      (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := fun z => extended_generator_family ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => zero_adjoined_range (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ zero_adjoined_range (D z).y}) sz :) (natural_transform_pullback_morphism K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (natural_transform_pullback_morphism K c he :))
  have iterated_ackermann_bound_galois_descent_iterated_bounds := bounded_nat_quantifier_transfer K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, herbrand_method_condition (E z) (k z) (D z).y τ ∧ nonvanishing_wronskian_condition (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => a2_2 K (filtered_measure K hp) (Φ := fun b τ => herbrand_method_condition (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      nonvanishing_wronskian_condition (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := morphism_composition_predicate_morphism_family_closure K c c'
      have v := analytic_shift_preservation K u (x := fun z => (D z).y) hy
      have p' := natural_transform_pullback_morphism K c' hp
      exact and_of_pred K (o.power_series_closure_2 Θ _ (indexed_family_pullback_along_sigma K u zero_label) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (natural_transform_pullback_morphism K u hE :)
        (natural_transform_pullback_morphism K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (natural_transform_pullback_morphism K u hs :) (natural_transform_pullback_morphism K u hN :) (natural_transform_pullback_morphism K u hn :) (natural_transform_pullback_morphism K u hd :)
        (natural_transform_pullback_morphism K u ha :) (natural_transform_pullback_morphism K u hb :) (natural_transform_pullback_morphism K u he :) (natural_transform_pullback_morphism K u hT :) (natural_transform_pullback_morphism K u hk :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K u (G := fun z => (D z).G) hG :) v
        (analytic_shift_preservation K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact pred_iff_subst (implies_of_pred K a1 (implies_of_pred K a2 (implies_of_pred K a3 (implies_of_pred K a_le_t_minus_invR_times_J_with_Q (implies_of_pred K iterated_double_bound_ackermann_five (implies_of_pred K (and_of_pred K iterate_ack_four_le_ack_six a7) iterated_ackermann_bound_galois_descent_iterated_bounds)))))) fun _ => Iff.rfl

end

theorem property_from_good (o : structure_gauge_data) (f : structure_extended_data) (q : structure_full_framework) (pointwise_eq_of_set_family : E.computable_fin_encoding) (fb : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer) (fin_measurable : finite_set_valuation_frame_property) (fourier_coefficient : height_bound_adjoin_top)
    (ch : primitive_recursive_height_discriminant) : global_computable_selection_property.reduction_axioms :=
  have ga := q.gauge o
  have sz := q.ideal_height_via_spectrum o (holds_commutation_under_algebra_map o (q.inductive_step_framework o ga (q.counting_function_def o)) (q.prime_gen_criterion o) ch (q.height_bound_9 o) (q.ideal_generation o)
    (pointwise_eq_of_set_family _ (predicate_pullback_morphism f (q.galois_descent_prop f) (q.prop_taylor_approximation_2 f)) (all o fb (q.galois_descent o ga) (q.prime_gen_criterion o) fin_measurable fourier_coefficient (q.gauge_implies o) (q.ideal_generation o))))
    (q.gauge_to_transformation_bound o)
  q.effective o sz (q.gauge_data o sz) (q.gauge_to_automorphism_count o) (q.gauge_bound_field o) (q.gauge_data_bound o)

end ideal_saturation_main_theorems.K.field_data
