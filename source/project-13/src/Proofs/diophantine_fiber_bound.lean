import Proofs.diophantine_approximation_2
import Proofs.transvection_cancellation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.lattice_weighted_bounds NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice separates_points_by_algebra_maps)

namespace lattice_step_insertion
theorem fiber_count_bound_diophantine_approximation_parameters {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    count_nonzero_order top o ≤ ∑ α, o α := by
  classical
  rw [count_nonzero_order, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem diophantine_approximation_main_diophantine_approximation_parameters_3 (density_zero_filter : is_sieve) (house : height_log_max_one_inequalities) {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
    (hN : L.large_parameters_hypotheses) {K k : ℕ}
    (un : parameter_constraints_structure_lattice_approximation_construction L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.step_function_structure_matrix_step_filtration_foundations (K + 2) L.ρ (K + 2) N u) {s : A.computable_with_exp_bound}
    {q m : ℕ} (hq : 0 < q) (q_pair : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : log_house s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.almost_every_def L.μ₁ fun P => ∃ t : witt_vector_over_Zp P.1, IsUnit ((q ^ m : ℕ) : witt_vector_over_Zp P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.fiber_map_x P (scaled_approximation C s (q ^ m)))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (u v))
                                     (constant_term_to_one_point t)) ≤ 1 := by
  have M := density_zero_filter L.S
  have analytic_function_properties := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.invariant_2.1.red C
  have int := (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.computable_with_exp_bound) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.computable_with_exp_bound) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (q_pair.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.ae_bound_2 below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.h_eta_pos_3)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.sieve_constant.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : witt_vector_over_Zp P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : witt_vector_over_Zp P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.valuation_subring_triple_property.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end lattice_step_insertion
open lattice_step_insertion

set_option maxHeartbeats 600000 in
theorem main_result_assembly_main_estimates_and_descent : conjecture_variant_4_statement := by
  intro density_zero_filter house point move box_existence_main metric gram sup_icIci_family finish order half_module full aux hypothesis_single_2_2 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c lemma_nat_inequality uniform_height_bound_for_genus_at_least_two sieve_swap_invariance hs hY off lift Z indexed_family_indep
  obtain ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, hD⟩, rep⟩ := lift Z indexed_family_indep
  obtain ⟨K, k, un⟩ : ∃ K k, parameter_constraints_structure_lattice_approximation_construction L K k := ⟨_, _, lattice_invariant_bounds hN⟩
  have M := density_zero_filter L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o lemma_nat_inequality.order
  obtain ⟨h0, un_height_component, hT, below, errs, -, hensel_lift_main, diophantine_approximation_and_covering⟩ := un.height
  obtain ⟨-, h_lattice_bound_2, h_sieve_constant, space⟩ := un.sieve_constant
  obtain ⟨m_theorem, ae_exists_of_option, ae_exists_of_split_prod, x1, h_mem_9⟩ := un.range
  have sep : separates_points_by_algebra_maps top bot := ⟨fun β β' h =>
      Sum.inl_injective (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have param_bound : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast lemma_nat_inequality.complexity_card_filter
  have C_r2_times_combined_plus_T_pow : ∑ α, o α ≤ L.U := le_of_add_le_left lemma_nat_inequality.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left lemma_nat_inequality.card
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have h_radius := un.valuation_subring_triple_property.1
  have mu_is_nonzero : 0 ≤ L.μ₁ := by linarith
  have h_mul_le_11 : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound (by linarith))
  have h_homogeneous_dynamics : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound mu_is_nonzero)
  have flat_case_split : ∀ p, L.π ≤ p → L.S.good_tuple_structure_truncated_gauge_approximation Z p :=
      fun p hp P hP => ((box_existence_main Z _ L.x indexed_family_indep).1 L.S lemma_nat_inequality.lam_ge_100 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.normalized_squared_norm).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, polynomial_vanishes_on_weight_matrix P w → ∀ t, polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := flat_case_split _ le_rfl P hP
    ((point L.S P w E hP f hE.1).shear_map top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).shear_map top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have drop_first_var_aeval := L.S.kappa_nonneg
  have h_sum_le_lu : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 C_r2_times_combined_plus_T_pow
  have order_count_bound : count_nonzero_order top o * L.S.κ ≤ weighted_distance L.S (equiv_from_composition o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (fiber_count_bound_diophantine_approximation_parameters sep.1 o)) drop_first_var_aeval
  have projective_bounded_module : weighted_distance L.S (equiv_from_composition o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right h_sum_le_lu drop_first_var_aeval
  obtain ⟨small, h_small_bound, error_bound_expression_approximation_error_bounds_3_3, holds_scheme_height_bounds⟩ := un.norm (weighted_distance L.S (equiv_from_composition o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left drop_first_var_aeval (by exact_mod_cast pos)) projective_bounded_module
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have poly_f : 0 < weighted_distance L.S (equiv_from_composition o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have eval2_hom_from_base := un.weight.1
  have vertex_budget_sum : ∑ v : Fin (K + 2), weight_nnratio v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, weight_nnratio_sum, NNReal.coe_natCast, eval2_hom_from_base])
  have obj : A.equivariant_module L.ρ L.top y := ⟨fin, approximation_step_frobenius_approximation_convergence, hD.trans (below D c lemma_nat_inequality.ht (by linarith))⟩
  have valuation_subring_integral := h0.trans hT
  have khatri_rao_transpose : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.equivariant_module (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.main_arithmetic_geometry_results x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans m_theorem),
        h.2.2.trans (hX.trans hensel_lift_main)⟩
  have T_r_determine_point : twisted_all_steps_in_complement (transformed_process 1 (canonical_choice id Z)) Z L.π :=
    le_trans (show probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [probabilistic_independence_bounds.probability_x]) pi_ne_zero_3.le
  have shift_matrix_factorization : compatible_weight_pair id (extend_weight_by_correction top bot (fun _ => s) w) (extend_weight_by_correction top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, distance_map_preserves⟩ := sieve_swap_invariance Z indexed_family_indep
  have label : ∀ P ∈ L.S.W, L.S.approximation_property_sieve_approximation_properties_3 P Z w (equiv_from_composition o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction top bot (fun _ => N) w) (equiv_from_composition o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := distance_map_preserves N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ indexed_family_indep.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ log_house s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have height_bound_3 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast ae_exists_of_split_prod
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ lemma_nat_inequality.order C_r2_times_combined_plus_T_pow uniform_height_bound_for_genus_at_least_two obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (height_bound_3.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨boolean_component_pair, lie_algebra_data⟩ := hC₀ s (by linarith) fun v boolean_component_weight => off _ (by exact_mod_cast node boolean_component_weight)
  obtain ⟨y', obj', aeval_support_subset_expansion⟩ := finish L hN Z Z id _ _ (equiv_from_composition o) (C₀.ef s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) boolean_component_pair.1
    (boolean_component_pair.2.2.trans_eq (by push_cast; ring)) (M.mono lie_algebra_data le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (flat_case_split _ le_rfl) indexed_family_indep.1 T_r_determine_point
    shift_matrix_factorization card (weights.trans h_sum_le_lu)
  have h_sup_le : L.S.main_arithmetic_geometry_results y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have h_right_2 : L.S.main_arithmetic_geometry_results y' := low (R := 1) (by rwa [one_mul]) (by omega) khatri_rao_transpose
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (flat_case_split _ (by linarith)) h_sup_le h_sup_le rep rep
      (by linarith)).2.2.1
  have abs_le_metric := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (flat_case_split _ (by linarith)) h_right_2 h_right_2 aeval_support_subset_expansion aeval_support_subset_expansion
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, q_property, qx, frobenius_composition, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c indexed_family_indep
    ⟨lemma_nat_inequality.card, lemma_nat_inequality.lam_ge_100, lemma_nat_inequality.order, lemma_nat_inequality.sum, le_trans (by simp) lemma_nat_inequality.ht,
        le_of_add_le_right lemma_nat_inequality.complexity_card_filter⟩
    (le_of_add_le_left lemma_nat_inequality.complexity_card_filter) uniform_height_bound_for_genus_at_least_two obj rep distance_map_preserves hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans height_bound_3) ae_exists_of_split_prod (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [abs_le_metric.2]) sne (by linarith)
  have q_bracket_bound : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := exists_power_in_interval (a := NumberField.house (s : A.F)) q_bracket_bound
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have structure_property_gamma : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul ae_exists_of_option (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (log_house s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have implies_sieve_eventually : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans structure_property_gamma
  have map_int_poly_to_rat : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans structure_property_gamma).trans
        (Real.exp_le_exp.2 hY)
  have h_log_nonneg_2 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨valuation_bound_4, of_target⟩ := twist m m0
  obtain ⟨N, norm_times_unit⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have valuation_bound_submodule : ∀ v, N v ≠ 0 := fun v => by rw [norm_times_unit]; simp only; omega
  have valuation_integrality_criterion : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, norm_times_unit]
    exact implies_sieve_eventually v
  choose p meet_step_sub close using scalar_multiple_approximation_diophantine_approximation_parameters fin approximation_step_frobenius_approximation_convergence un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → exists_renaming_subgroup, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.f_is_additive.def_X.sieve_bilinear_field (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [norm_times_unit] at h; simp only at h; omega))
        (fun v => by rw [norm_times_unit]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(meet_step_sub v).1.map_scalar_mult _, asymptotic_bounds_and_scaling.group_action_preserves_predicate (meet_step_sub v).2.1 _⟩
  have h_sum_d_bound : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.degree_invariant_under_torsor (G v) (meet_step_sub v).1).trans_le (meet_step_sub v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, weight_nnratio_sum, eval2_hom_from_base]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => house_not_multiple (pow_pos q.2.pos m) (valuation_bound_submodule v) (by exact_mod_cast lo)
  have bound_scaled_by_degree := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (diophantine_approximation_main_diophantine_approximation_parameters_3 density_zero_filter house hN un C q.2.pos qx (h_sum_d_bound.trans bound_scaled_by_degree)
      (by linarith) ne fun v =>
    (valuation_integrality_criterion v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨h_elimination_result, elimination_result⟩ := hN.invariant_2.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (weight_nnratio v • G v • y) ≤ 2 := fun v => by
    rw [show (weight_nnratio v • G v • y : A.M.F) =
        G v • weight_nnratio v • y from (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul _ _ _).symm, _root_.dist_smul]
    exact close v
  have pair_from_finset : ∀ P ∈ L.S.W, L.S.approximation_property_sieve_approximation_properties_3 P Z w (equiv_from_composition o) y (c * L.ε) (100 * L.π) → ∀ E,
      good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.fiber_map_x P (G v • y))
        (L.S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * ((q : ℕ) ^ m : ℕ)) w) (equiv_from_composition o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.fiber_map_x P (G v • p v)) (weight_nnratio v • A.fiber_map_x P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨norm_times_unit ▸ neg_succ_injective_zmod ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (valuation_integrality_criterion v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← masking_structure.proj_smul_x]
      exact ((masking_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have h_hom_structure : L.S.multiplicative_homomorphism_structure Z (extend_weight_by_correction top bot (fun _ => s) w) ((k : ℝ≥0) • equiv_from_composition o)
      (scaled_approximation C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := pair_from_finset P hP h E hE
      have := dist_bound_via_injective_map l₁ l₂ hx inj
          (((half_module L.S P w E top bot o hP h.1 hE.1 uniform_height_bound_for_genus_at_least_two lemma_nat_inequality.order).fibre K _ N weight_nnratio s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold weight_nnratio; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (order_count_bound.trans projective_bounded_module) zero_le_two)))
      rw [vertex_budget_sum, ← eval2_hom_from_base] at this
      rw [algebraic_cocycle_data.scaled_y0, (L.S.cont P hP).construct_jacket_instance.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.valuation_subring_triple_property.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.sieve_bilinear_field (M.and (M.and good aeval_support_subset_expansion)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := flat_case_split (90 * L.π) (by linarith) P hP
  have h_k_exists : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := pair_from_finset P hP h E hE
  have f_is_additive := half_module L.S P w E top bot o hP h.1 hE.1 uniform_height_bound_for_genus_at_least_two lemma_nat_inequality.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (equiv_from_composition o) (equiv_from_composition o)).2
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ (a : exists_renaming_subgroup) (x : A.M.F), norm_from_origin (a • x) = norm_from_origin x := fun a x =>
    (pow_left_inj₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1
        (by rw [← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq]; exact A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_distance_admissible_group_action a x x)
  have lower := energy_inequality_diophantine_approximation_parameters (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      sup_icIci_family poly_f small
    (fun v => (masking_structure.map_preserves_lattice_configuration_box_element_4 P _).trans (indicator_weighted_sum_circuit_complexity_encoding _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (f_is_additive.def_X _ _ N _ s t unit ht inj nodes)
  rw [← commutes_with_map_lift_construction_approximation_2, masking_structure.map_preserves_lattice_configuration_box_element_4] at lower
  have upper : norm_from_origin (scaled_approximation C s ((q : ℕ) ^ m)).shift_by_neg_mean ≤ k * (weighted_distance L.S (equiv_from_composition o) 0 + L.U * L.ε) := by
    have d := dist_bound_via_injective_map l₁ l₂ hx inj
        ((f_is_additive.fibre K _ N weight_nnratio s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold weight_nnratio; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (order_count_bound.trans projective_bounded_module) zero_le_two)))
    have triangular_map : norm_from_origin (A.fiber_map_x P (scaled_approximation C s ((q : ℕ) ^ m))) ≤ _ + normed_smul_metric_space.norm_from_origin
        ((∑ v : Fin (K + 2), weight_nnratio v) •
      L.S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) := dist_triangle _ _ 0
    rw [masking_structure.map_preserves_lattice_configuration_box_element_4, norm_smul_normed_cone_structure, (hr s).1] at triangular_map
    rw [vertex_budget_sum, ← eval2_hom_from_base] at d
    rw [vertex_budget_sum, NNReal.coe_natCast] at triangular_map
    linarith [step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (scaled_approximation C s ((q : ℕ) ^ m)), un.valuation_subring_triple_property.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi : ∑ v, norm_from_origin (G v • p v).shift_by_neg_mean ≤ (2 + K / 2) * norm_from_origin y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * norm_from_origin y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triangular_map : norm_from_origin (p v) ≤ _ + normed_smul_metric_space.norm_from_origin (weight_nnratio v • y) := dist_triangle (p v) (weight_nnratio v • y) 0
      rw [norm_smul_normed_cone_structure] at triangular_map
      linarith [step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (G v • p v), indicator_weighted_sum_circuit_complexity_encoding (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  have prod := triangle_inequality_distance_diophantine_approximation_parameters P (e := L.U * L.ε) ((h.2 E h_k_exists).trans (by linarith))
      ((h'.2 E h_k_exists).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (equiv_from_composition o) (equiv_from_composition o)).2.2.1
  have gram_result := f_is_additive.gram s us
  simp only [show extend_weight_by_correction top bot (fun _ => (0 : A.computable_with_exp_bound)) w = w by funext α l; simp [extend_weight_by_correction]] at gram_result
  rw [gram_result, (hr s).1] at prod
  obtain ⟨h_small_2, h_small⟩ := un.small
  have μ₀ : 0 ≤ count_nonzero_order top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) drop_first_var_aeval
  generalize count_nonzero_order top o * L.S.κ = μ at *
  generalize weighted_distance L.S (equiv_from_composition o) 0 = r at order_count_bound small h_small_bound error_bound_expression_approximation_error_bounds_3_3 holds_scheme_height_bounds poly_f ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have h_norm_bound_10 := mul_le_mul_of_nonneg_right (show norm_from_origin y.shift_by_neg_mean ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg poly_f.le e1
  have power_param := h_S_h_upper_bound (S := ∑ v, norm_from_origin (G v • p v).shift_by_neg_mean)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (norm_nonneg_normed_cone_structure_2 _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi poly_f.le, mul_le_mul_of_nonneg_left h_small poly_f.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.invariant_2.1.power_param C q m R s x f l
      (by have := un.weight.2.2.1; omega) valuation_bound_submodule
    frobenius_composition.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left power_param h_log_nonneg_2) errs))
  have ceiling_quotient_formula : (1 : ℝ) ≤ k := by linarith
  have uniform_zero_bound := mul_le_mul_of_nonneg_right ceiling_quotient_formula h0
  have main_arith_result_4 : L.S.main_arithmetic_geometry_results (scaled_approximation C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (approximation_step_frobenius_approximation_convergence.smul 0)
    simp only [masking_structure.dual_weighted_def, Nat.cast_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, theory_with_continuous_lub.zero_is_origin, theory_with_continuous_lub.bilinear_form_at_zero, mul_zero,
        sub_zero] at flat
    refine low ⟨h_elimination_result, elimination_result, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul map_int_poly_to_rat
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans holds_scheme_height_bounds) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left diophantine_approximation_and_covering (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have h_main_result_6 : L.S.main_arithmetic_geometry_results ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.scaling_preserves_dimension _ 0, A.D_smul_scaling, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have reduced_matrix_construction := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (flat_case_split _ (by linarith)) main_arith_result_4 h_main_result_6 h_hom_structure
      (M.mono aeval_support_subset_expansion le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at reduced_matrix_construction
  have total := hypothesis_single_2_2 q y y' _ _ G weight_nnratio m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (approximation_step_frobenius_approximation_convergence.smul m)) rfl
    close' (fun v => by rw [hG, norm_times_unit, Nat.cast_pow]; exact of_target v (implies_sieve_eventually v)) (by
      rw [vertex_budget_sum, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) valuation_bound_4
  rw [vertex_budget_sum, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - norm_from_origin y.shift_by_neg_mean ^ 2 + 2 *
      (5 * (L.U * L.ε)) * norm_from_origin y.shift_by_neg_mean) +
      (K + 2 : ℕ) * 2 * norm_from_origin y.shift_by_neg_mean ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ norm_from_origin y.shift_by_neg_mean by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * norm_from_origin y.shift_by_neg_mean ≤ k * (norm_from_origin y.shift_by_neg_mean * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (norm_nonneg_normed_cone_structure_2 _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (norm_nonneg_normed_cone_structure_2 _) e1) ceiling_quotient_formula)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (scaled_approximation C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.lift_scale_factor + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket h_log_nonneg_2
    have b := mul_le_mul_of_nonneg_right map_int_poly_to_rat (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.lift_scale_factor = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) un_height_component]
  obtain ⟨x, x_exists, h_result_5⟩ := finish L hN Z Z id _ _ (equiv_from_composition o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le ceiling_quotient_formula) h_elimination_result height
    h_hom_structure (flat_case_split _ le_rfl) indexed_family_indep.1 T_r_determine_point shift_matrix_factorization card (weights.trans h_sum_le_lu)
  refine ⟨x, x_exists, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_result_5

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
