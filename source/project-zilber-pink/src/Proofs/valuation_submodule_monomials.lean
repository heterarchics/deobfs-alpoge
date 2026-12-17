module

public import Proofs.subobject_measure_approximation
public import Proofs.submodule_seminorm_lattice

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weighted_sum_expansion_valuation_counting_bounds (p : ℕ) (ω : ι → ℝ) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = ∑ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_le_submodule_valuation_counting_bounds_3 {K : Type} [Field K] {s : Set (graded_ideal_witt_constructions.spanning_communicator_condition dep)} {U : Submodule
    K (graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem evaluation_of_truncated_monomial (T : Finset ι) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : (Z_F_family (gen_set_at_j dep T) β : ℝ) =
    graded_ideal_witt_constructions.coefficients_small_mod_p T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [Z_F_family, gen_set_at_j, graded_ideal_witt_constructions.coefficients_small_mod_p, h]

theorem sum_indicator_mul_eq_finset_sum {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (Z_F_family T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [Z_F_family, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : full_setup_structure dep)

def exists_subalgebra_with_measure_equality (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (peirce_condition S.p)
    (graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition S.p) dep) where
  carrier := {φ | (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.sub_map_by_endomorphism_add_le _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.sub_map_by_endomorphism_zero]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.submodule_map_smul_le_submodule_lattice_operations_2 _ _ _).trans hφ

private theorem mem_valuation_submodule_iff_valuation_counting_bounds {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ exists_subalgebra_with_measure_equality S t L ↔ (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ φ) ≤ L := Iff.rfl

theorem prime_positive : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem q_pow_ge_one (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem weight_add_decomposition (d w : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    S.height_data_distance (d + w) β = S.height_data_distance d β + w β / (S.p : ℝ) ^ (S.indicator_vec + β.1.2) := by
  simp [full_setup_structure.height_data_distance, unitary_approximation_setup.height_data_distance, add_div]
theorem card_delta_bound_valuation_counting_bounds_3 : Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.epsilon_at_most_one_over_hundred S.ratio_pos_x.le
  have := mul_pos S.ok.ε_pos S.ratio_pos_x
  rw [S.ok.equiv_preserves_discriminant]
  nlinarith

private theorem linear_pi_bound :
    Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule
        dep) * S.P.Δ) := by
  nlinarith [S.delta_at_least_eight, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))]

variable {S} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ}
theorem weight_two_sided_bound_valuation_counting_bounds_3 (h : S.field_data t C₀) {s : graded_ideal_witt_constructions.spanning_communicator_condition dep} {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ}
    (hd : d ∈ S.cons_bit (t + s)) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.height_data_distance d β ∧ S.height_data_distance d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.lie_algebra_galois_descent.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (q_pow_ge_one S _) (pow_pos (prime_positive S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem ideal_le_valuation_submodule (h : S.field_data t C₀) : graded_ideal_witt_constructions.weight_ge_submodule_graded_ideal_witt_constructions_3 S.p dep (peirce_condition S.p) 1 S.P.N ≤ exists_subalgebra_with_measure_equality S t
    (S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P)) := by
  refine restrict_support_le_submodule_valuation_counting_bounds_3 fun a ha => (S.valuation_rho_bound a t).trans
    ((S.m.a.G.indicator_submodule_mono fun d hd _ => ?_).trans S.measure_lower_bound_large_sum)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (weight_two_sided_bound_valuation_counting_bounds_3 h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, weighted_sum_expansion_valuation_counting_bounds] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := linear_pi_bound S
  show _ ≤ _
  linarith

theorem valuation_of_monomial_combination_valuation_counting_bounds_3 {Z : S.Ω.Sub Unit} {v : separating_model_data S.p dep S.P.N → peirce_condition S.p}
    (boolean_component_weight : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ exists_subalgebra_with_measure_equality S t (S.m.lift Z)) : (S.div_nat_map t).vec_single_of_vanishing v ≤
                              S.sub_with_lift t Z := by
  refine le_inf (Sub.le_iff_forall_b_le.2 fun x hx => ?_) (Sub.le_iff_forall_b_le.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.mem_smul_map_unit.1 hx
  · exact Sub.mem_sub_pow.2 fun i => by simpa [Pi.smul_def] using (S.div_nat_map t).1.smul_mem (v i) hw
  · have := Sub.le_iff_forall_b_le.1 ((mem_valuation_submodule_iff_valuation_counting_bounds S).1 boolean_component_weight) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [matrix_endomorphism_apply, full_setup_structure.evaluated_function, map_sum, map_smul]

theorem lift_monotone_join (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) := by
  exact (S.m.lift_meet_join_eq Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.leq_frobenius_weighted_sandwich))

theorem bound_N_times_T_inv {f : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : f ∈ graded_ideal_witt_constructions.span_power S.p (peirce_condition S.p) (dep :=
    graded_ideal_witt_constructions.shifted_j dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.indicator_vec + β.1.2)) (U : S.m.N.Sub Unit) :
    U.sub_map_by_endomorphism f ≤ S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) := by
  refine (Sub.monotone_in_sub_submodule_rank_support f le_top).trans ?_
  rw [← S.m.a.G.indicator_submodule_univ_top]
  refine (S.valuation_bound_shifted_set hf _).trans ((S.m.a.G.indicator_submodule_mono fun d hd _ => ?_).trans S.measure_lower_bound_large_sum)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.height_data_distance d' β := fun β => by simp only [full_setup_structure.height_data_distance, unitary_approximation_setup.height_data_distance]; positivity
  have := linear_pi_bound S
  have := card_delta_bound_valuation_counting_bounds_3 S
  show _ ≤ _
  simp only [weight_add_decomposition, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.h_five_n_le_r, S.cut, S.ratio_pos_x,
      S.delta_at_least_eight]

theorem valuation_monomial_product_bound_valuation_counting_bounds_3 (h : S.field_data t C₀) (z : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    graded_ideal_witt_constructions.spanning_communicator_condition dep}
    (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p (graded_ideal_witt_constructions.coefficients_small_mod_p T) a ≤ θ - 3 * Fintype.card
        (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) {J : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ graded_ideal_witt_constructions.span_power S.p (peirce_condition S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T fun w =>
                                  ∀ β, w β ≤ 2 * S.p ^ (S.indicator_vec + β.1.2)) :
    (S.div_nat_map t).sub_map_by_endomorphism
        (graded_ideal_witt_constructions.val (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T (graded_ideal_witt_constructions.int_to_witt_vector S.p (peirce_condition
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (Z_F_family (gen_set_at_j dep T)) 0 ((gen_set_at_j dep T).card * S.P.A - θ)) := by
  rw [Sub.sub_map_by_endomorphism_mul, Sub.sub_map_by_endomorphism_mul]
  refine (Sub.monotone_in_sub_submodule_rank_support _ (Sub.monotone_in_sub_submodule_rank_support _ (S.valuation_rho_bound a t))).trans
    ((Sub.monotone_in_sub_submodule_rank_support _ (S.valuation_bound_shifted_set left_kernel_of_one_minus_eps _)).trans (S.m.a.G.seminorm_sub_le_add fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.indicator_vec + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (prime_positive S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ gen_set_at_j dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ gen_set_at_j dep T, (S.P.A + S.P.Δ - 3 - S.height_data_distance (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (weight_two_sided_bound_valuation_counting_bounds_3 h hd' β).2; rw [weight_add_decomposition]; linarith [hb β]
  rw [← hs, weighted_sum_expansion_valuation_counting_bounds] at ha
  simp only [← evaluation_of_truncated_monomial, sum_indicator_mul_eq_finset_sum] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((gen_set_at_j dep T).card : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.delta_at_least_eight
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem mul_left_map_le_valuation_submodule (h : S.field_data t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_3 S.p dep (peirce_condition S.p) (graded_ideal_witt_constructions.coefficients_small_mod_p T) (θ - 3 * Fintype.card
        (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).map
      (LinearMap.mulLeft (peirce_condition S.p) (S.h.e z)) ≤ exists_subalgebra_with_measure_equality S t (S.m.lift (S.omega_sub_with_z z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine restrict_support_le_submodule_valuation_counting_bounds_3 fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, left_kernel_of_one_minus_eps, h_sum_bound_4⟩ := S.h.lift.point z
  refine (mem_valuation_submodule_iff_valuation_counting_bounds S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.sub_map_by_endomorphism_add_le _ _ _).trans (sup_le ((Sub.sub_map_by_endomorphism_mul _ _ _).le.trans
    ((bound_N_times_T_inv h_sum_bound_4 _).trans (S.m.mono le_sup_right)))
    ((valuation_monomial_product_bound_valuation_counting_bounds_3 h (fun β => z β.1.1) T ha left_kernel_of_one_minus_eps).trans (lift_monotone_join _)))

theorem measurable_set_ratio_ge_valuation_counting_bounds_3 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : OpSubgroupStructure B | c ≤ linear_combination_of_evaluations s t ω} := by
  exact measurableSet_le measurable_const (measurable_pair_nnreal_function s t)

theorem entropy_bound_via_lift (h : S.field_data t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    graded_ideal_witt_constructions.weight_ge_submodule_graded_ideal_witt_constructions_3 S.p dep (peirce_condition S.p) (fun l => ω l) γ ≤ exists_subalgebra_with_measure_equality S t (S.m.lift (S.omega_sub_with_weights ω γ)) := by
  refine restrict_support_le_submodule_valuation_counting_bounds_3 fun a ha => (S.valuation_rho_bound a t).trans (S.m.a.G.tag_submodule_bounded_by_filtration fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.lower_bound_single_approximation d).trans ((lift_monotone_join _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.transition_matrix_zero_u]
  have hy := S.P.measurable_y_map (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  refine S.X.C.cell_monotone_ae_subset (S.P.measurable_set_band_measure_sets_5.inter (by measurability)) (measurable_set_ratio_ge_valuation_counting_bounds_3 _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨boolean_component_weight, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, weighted_sum_expansion_valuation_counting_bounds] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (weight_two_sided_bound_valuation_counting_bounds_3 h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (boolean_component_weight β).1
  simp only [valid_params_probabilistic_independence_bounds.y, abs_ev] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (NNReal.coe_nonneg _)

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
