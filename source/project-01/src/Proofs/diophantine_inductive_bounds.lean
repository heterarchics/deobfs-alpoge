import Proofs.derivation_valuation_frame
import Proofs.bertini_kolmogorov_valuation
import Proofs.effective_nullstellensatz_induction
import Proofs.height_growth_induction
import Proofs.field_existence_approximation
import Proofs.parametric_existence
import Proofs.exponential_bound_inequalities
import Proofs.height_one_dvr_and_bounds

noncomputable section

open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.E.height_bounds_and_monotonicity
open Filter hiding map

namespace ideal_saturation_main_theorems.K.linear_constraints

def diophantine_approximation_property_diophantine_inductive_bounds (D : enriched_data) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.main_structure_unitary_approximation_setup k → coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, herbrand_method_condition E k D.y τ ∧ row_op_closed_property k (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) D.y τ

def inductive_step_predicate_diophantine_inductive_bounds : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (exists_nonvanishing_homogeneous M fun O => ramification_condition_ramification_uniformization (N - (n + 1)) d O F) → exists_field_extension_with_height_bound (c * finrank ℚ K) (mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem base_case_implies_step (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (log2_color_count : valuation_ring_transfer_property) : complex_equivalence_condition → E.integral_solution_existence_computable_height_bounds_4 → embedding_height_bound_main_implication_chain_5 → primitive_recursive_height_discriminant → representable_via diophantine_approximation_property_diophantine_inductive_bounds → inductive_step_predicate_diophantine_inductive_bounds := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, equivariant_matrix⟩ ⟨E, pE, matrix_divisibility_implies_subspace_preservation, h3, ideal_generation_bounds⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have curry_pair : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have power_of_two_bound_approximation_framework : Computable fun u => cm u * (1 + 1) + ((matrix_divisibility_implies_subspace_preservation u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.closure_under_arithmetic_2 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, power_of_two_bound_approximation_framework.comp curry_pair, fun σ s N n d a b K _ _ F sz a0 g index_three M M0 gt_implies_trivial_gt => ?_⟩
  obtain ⟨H, H0, hH⟩ := height_bounds_and_monotonicity.sigma_tendsto_at_top o.height_bound_14 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH gt_implies_trivial_gt
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, gb_result, polynomial_evaluation_pairing, ap, gc'⟩ := lifted_data o log2_color_count gi g φ y gc
  obtain ⟨k, beta_r_times_V_b1_eq_M1_c_minus_a, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (polynomial_evaluation_pairing j).trans (by omega)⟩
  obtain ⟨p, conditional_select, τ', fourier_coefficient, mv⟩ := P ⟨a0, index_three⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, lattice_relation⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 fourier_coefficient
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := ideal_generation_bounds u k p _ _ K y τ (by omega) conditional_select (Nat.mul_pos M0 d.factorial_pos) lattice_relation fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have torsion_bound_explicit : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact monotone_params_transcendence_degree_vanishing (Nat.mul_le_mul_right _ (by omega)) ((e.computable_height_bound_3 (cm u) _ _ _ 1 _ 1 r1 torsion_bound_explicit).2.2.2.2.2.2.1 (one_mul _).ge).1
    (equivariant_matrix u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (torsion_bound_explicit.trans (e.computable_height_bound_3 _ 0 _ 0 0 _ 1 r1 torsion_bound_explicit).1) (gb_result ▸ mv) fun i =>
      domination ((Real.exp_le_exp.2 (ht i)).trans (height_bounds_and_monotonicity.up e.computable_height_bound_3 (matrix_divisibility_implies_subspace_preservation u) r1 M0 D1 (u := u) (by omega))) (o.height_bound_14 K _).1)


theorem polynomial_bound_implies_main : auxiliary_data_spectral_sl2_analytic → environment_bundle → valuation_subring_transfer_main_implication_chain_5 → inductive_step_predicate_diophantine_inductive_bounds → e_lattice_reduction_existence → E.e_parameterized_lattice_reduction fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.closure_under_arithmetic_2 _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g index_three M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ mollified_bound c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ mollified_bound (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.computable_height_bound_3 c' c' _ 0 0 _ 0 r X).1
    exact ((e.computable_height_bound_3 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.computable_height_bound_3 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.computable_height_bound_3 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g index_three (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.computable_height_bound_3 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.computable_height_bound_3 0 0 _ 0 _ _ 0 r X).2.1

open arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer in
theorem predicate_pullback_morphism (f : analytic_data) (ge : pointwise_method) (go : coefficient_matrix_factorization_property) (equiv_fin_to_finsupp : pointwise_linear_combination) : universal_pointwise_predicate diophantine_approximation_property_diophantine_inductive_bounds :=
  def_reindex_slice.F_b_relation f.tofull_closure_structure ge go equiv_fin_to_finsupp (fun _ => True) (fun _ _ h => pred_iff_subst (nat_val_le_is_prop f.tofull_closure_structure h h) fun _ => by simp)
    (fun _ _ E k y τ => herbrand_method_condition E k y τ) fun Γ _ E b p y τ hT => f.power_series_closure_2 Γ _ (filtered_measure f.tofull_closure_structure hT) E b p y τ

theorem all (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (gi : complex_equivalence_condition) (log2_color_count : valuation_ring_transfer_property) (fg : base_hypotheses_conjunction) (fib : prop_valuation_transfer_condition) (fin_measurable : finite_set_valuation_frame_property) :
    E.distance_completeness diophantine_approximation_property_diophantine_inductive_bounds := by
  intro D
  rcases D.b.eq_zero_or_pos with index_three | index_three
  · exact (main_implication_chain_full_main_implication_chain_5 o e gi log2_color_count fg D).imp fun _ h E a => h E ⟨a.1, index_three⟩
  by_cases h : ∀ e, approximation_sequence D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, eval_mv_poly_map, top, lift_upper_half_plane, holds_commutation_under_algebra_map, mod⟩ := field_existence_and_approximation.alg_indep_elim o gi log2_color_count D h c.2
  obtain ⟨p, m', τ, π, g, forall_measurable, pi_ne_zero_3, ga, amf_construction⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 index_three holds_commutation_under_algebra_map (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, pair_zero_eq_eq, fr⟩ := fin_measurable K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) forall_measurable pi_ne_zero_3 amf_construction
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top forall_measurable pair_zero_eq_eq fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (field_existence_and_approximation.existence_of_bilinear_forms o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [eval_mv_poly_map, lift_upper_half_plane]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem extend_nnreal_function (k : closure_under_arithmetic) (cm : monotone_majorization) (cn : E.e_ideal_enumeration_bound) (up : W.inductive_step_property_ideal_theory_main) (la : W.entropy_admissibility) (nonarchimedean_valuation_sum_bound : F.poly_ring_map_commutes)
    (sz : E.e_ideal_height_bound fun _ _ _ => True) : finite_bertini_kolmogorov.theta_algebraicity_bound_property := by
  obtain ⟨c, hc, h⟩ := exponential_bound_inequalities.exists_bounded cn sz
  obtain ⟨U, hU, h'⟩ := W.dvr_of_valuation_powers.exists_bounded up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.arithmetic_function_transfer la nonarchimedean_valuation_sum_bound (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem combined_height_bound_existence_computable_enumeration_number_fields (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (f : analytic_data) (q : E.main_theorem_interface) (h_irred_2 : is_prime_variety) (h_matrix_conjugation : ideal_saturation_main_theorems.matrix_conjugation_decomposition) (h_span_char : span_characterization_ideal_saturation_main_theorems)
    (fg : base_hypotheses_conjunction) (fib : prop_valuation_transfer_condition) (fin_measurable : finite_set_valuation_frame_property) (ch : primitive_recursive_height_discriminant) (up : W.inductive_step_property_ideal_theory_main) (la : W.entropy_admissibility) (nonarchimedean_valuation_sum_bound : F.poly_ring_map_commutes) :
    finite_bertini_kolmogorov.theta_algebraicity_bound_property :=
  have q_applied_5 := q.hilbert_nullstellensatz_2 o e
  have h_q_apply_35 := q.integrality_indep o e
  have h_conductor := q.conductor o e q_applied_5 h_q_apply_35
  have h_transfer_9 := q.level o e h_conductor
  have h_smooth_case_iff := q.smooth_case_iff_characterization o e
  have h_q_result_7 := q.main_implication_chain_11 o e
  have h_apply_16 := q.bounded_degree_equiv o e
  have h_q_result_8 := q.complex_equiv_cond o e h_irred_2 h_transfer_9 h_smooth_case_iff h_q_result_7 h_apply_16
  have h_q_result := q.homogeneous_implication o e q_applied_5
  have h_q_applied_4 := q.valuation_ring_transfer o e
  have h_q_prop := q.ring_injection_descent o e
  have h_apply_6 := q.main_implication_26 o e
  have q_applied := q.equiv_main_axioms_2 f
  have h_q_apply_31 := q.h_equiv_ring_ops_closed f
  have apply_to_f := q.equiv_linear_algebra f h_q_apply_31
  have q_applied_14 := q.equiv_divisibility f q_applied h_q_apply_31
  have h_q_property := q.equiv_resultant_prop f q_applied h_q_apply_31
  have h_q_applied_6 := q.w_pointwise_method f q_applied h_q_apply_31 apply_to_f q_applied_14 h_q_property
  have h_q_application := q.coeff_matrix_factorization f q_applied h_q_apply_31 apply_to_f
  have q_apply_result := q.h_pointwise_witness f q_applied h_q_apply_31
  have h_quotient_map_2 := q.pointwise_linear_comb f q_applied h_q_apply_31 apply_to_f
  have search_result := q.search f
  have q_apply_result_2 := q.nonsingular_solution_bound_2 f q_applied h_q_apply_31 apply_to_f
  have q_apply_5 := q.dependent_sol_bound f q_applied h_q_apply_31 h_q_applied_6 q_apply_result
  have q_composition := q.valuation_frame o e
  have apply_q_property := q.h_dependent_bound o e h_q_result_8 h_apply_6
  have h_applied_result_5 := search_result _ q_apply_result_2 q_composition
  have specialization_result := search_result _ q_apply_5 apply_q_property
  have q_aux := q.ideal_divisor_exists o e
  have h_quotient_apply := q.matrix_inverse_bound_2 o e q_aux
  have h_vanishing_criterion := q.exists_floor_interval o e
  have h_q_result_6 := q.integral_solution o e h_q_result h_quotient_apply h_vanishing_criterion
  have h_q_applied_5 := q.embedding_bound o e
  have q_w_comp := q.nonvanishing_det_implication o e h_matrix_conjugation
  have q_applied_9 := q.valuation_subring_transfer_6 o e h_span_char q_w_comp
  have h_q_apply_9 := q.gl_matrix_coeff_bound o e h_applied_result_5
  have q_field_gen := q.complex_embedding_factor o e h_q_result_8 specialization_result
  have q_applied_result_2 := q.alg_ext_val_bound o e h_q_prop q_field_gen
  have h_q_applied_7 := q.matrix_bound o e
  have q_eval_result := q.lattice_reduction_2 o e h_q_apply_9 q_applied_result_2 h_q_applied_7
  have h_q_applied_12 := q.lattice_reduction o e
  have h_q_apply_14 := q.ideal_height_bound o e h_q_applied_12
  have q_applied_13 := q.ideal_enumeration_bound o e
  extend_nnreal_function e.closure_under_arithmetic_2 (q.monotone_majorization_2 o e) q_applied_13 up la nonarchimedean_valuation_sum_bound (h_q_apply_14 _ (fun _ _ => monotone_const) (polynomial_bound_implies_main o e q_applied_9
    (base_case_implies_step o e h_q_applied_4 h_q_result_8 h_q_result_6 h_q_applied_5 ch (search_result _ (predicate_pullback_morphism f h_q_applied_6 h_q_application h_quotient_map_2)
      (all o e h_q_result_8 h_q_applied_4 fg fib fin_measurable))) q_eval_result))

end ideal_saturation_main_theorems.K.linear_constraints
