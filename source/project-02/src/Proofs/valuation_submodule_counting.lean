module

public import Proofs.measure_lift_approximation
public import Proofs.submodule_map_lattice

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weight_decompose_as_singleton_sum (p : ℕ) (ω : ι → ℝ) (a : graded_ideal_witt_constructions.grid_index_type dep) :
    graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = ∑ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_le_submodule_valuation_counting_bounds_2 {K : Type} [Field K] {s : Set (graded_ideal_witt_constructions.grid_index_type dep)} {U : Submodule K (graded_ideal_witt_constructions.computable_with_exp_bound K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem truncation_coefficient_identity (T : Finset ι) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : (finset_sum_zf (gen_set_at_j dep T) β : ℝ) = graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [finset_sum_zf, gen_set_at_j, graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions, h]

theorem sum_indicator_weight_eq_finset_sum {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (finset_sum_zf T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [finset_sum_zf, h]]
  exact Finset.sum_congr rfl fun β h => by simp [finset_sum_zf, h]

variable (S : full_setup_structure dep)

def valuation_submodule_valuation_counting_bounds_2 (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup S.p) dep) where
  carrier := {φ | (S.stab_sup_pi t).map_algEndo (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.map_algEndo_add_le _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.map_algEndo_zero]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.sub_map_smul_le_submodule_lattice_operations_2 _ _ _).trans hφ

theorem prime_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem q_pow_ge_one (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem weight_nonneg_valuation_counting_bounds (d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : 0 ≤ S.height_data_distance d β := by
  have := prime_pos S
  unfold full_setup_structure.height_data_distance unitary_approximation_setup.height_data_distance
  positivity
theorem weight_add_decompose (d w : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    S.height_data_distance (d + w) β = S.height_data_distance d β + w β / (S.p : ℝ) ^ (S.one_then_delta + β.1.2) := by
  simp only [full_setup_structure.height_data_distance, unitary_approximation_setup.height_data_distance, Pi.add_apply, Nat.cast_add, add_div]
theorem card_delta_bound_valuation_counting_bounds_2 : Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.epsilon_upper_bound_one_over_hundred
  have := S.ok.ε_pos
  have := S.ratio_pos_x
  rw [S.ok.equiv_preserves_discriminant]
  nlinarith

variable {S} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ}
theorem weight_two_sided_bound_valuation_counting_bounds_2 (h : S.good_element_structure_derivation_valuation_approximation t C₀) {s : graded_ideal_witt_constructions.grid_index_type dep} {d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (hd : d ∈ S.cons_bit (t + s)) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.height_data_distance d β ∧ S.height_data_distance d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.membership_digit_char.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (q_pow_ge_one S _) (pow_pos (prime_pos S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem hilbert_series_le_valuation_submodule (h : S.good_element_structure_derivation_valuation_approximation t C₀) : graded_ideal_witt_constructions.weight_ge_submodule_graded_ideal_witt_constructions_3 S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) 1 S.P.N ≤ valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift (S.X.computable_with_exp_bound S.P)) := by
  refine restrict_support_le_submodule_valuation_counting_bounds_2 fun a (ha : S.P.N ≤ _) => ?_
  refine (S.valuation_bound_by_translated_set a t).trans (le_trans (S.m.a.G.fixed_points_monotone ?_) S.g_upper_bound_lift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (weight_two_sided_bound_valuation_counting_bounds_2 h hd β).1
  rw [← hs, weight_decompose_as_singleton_sum] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem valuation_of_monomial_combination_valuation_counting_bounds_2 {Z : S.Ω.Sub Unit} {v : extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N → alg_closure_zmod_p_unitary_approximation_setup S.p}
    (frame_derivative_formula : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift Z)) : (S.stab_sup_pi t).mod_index v ≤ S.sub_with_lift t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.mem_vector_image_iff.1 hx
  refine ⟨Sub.mem_sub_pow.2 fun a => (S.stab_sup_pi t).1.smul_mem (v a) hg, frame_derivative_formula ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [matrix_linear_map_apply_algebraic_endomorphism_submodule, full_setup_structure.evaluated_function]

theorem lift_submodule_inequality (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.computable_with_exp_bound S.P) := by
  rw [← S.m.lift_meet_join_eq Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.trace_divisibility_bounded_by_vertical_submodule _)

theorem real_inequality_linear_bound {f : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : f ∈ graded_ideal_witt_constructions.chart_scheme S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.one_then_delta + β.1.2)) (U : S.m.N.Sub Unit) :
    U.map_algEndo f ≤ S.m.lift (S.X.computable_with_exp_bound S.P) := by
  refine (Sub.sub_map_le_of_le f (le_top.trans S.m.a.G.fixed_points_univ.ge)).trans ((S.valuation_bound_from_relation_frobenius_weighted_sandwich hf _).trans ?_)
  refine le_trans (S.m.a.G.fixed_points_monotone ?_) S.g_upper_bound_lift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.height_data_distance d β := Finset.sum_nonneg fun β _ => weight_nonneg_valuation_counting_bounds S d β
  show _ ≤ _
  simp only [weight_add_decompose, Finset.sum_add_distrib]
  linarith [card_delta_bound_valuation_counting_bounds_2 S, S.cut, S.ok.h_five_n_le_r, S.delta_at_least_eight, S.ratio_pos_x]

theorem combined_size_depth_exponential_bound (h : S.good_element_structure_derivation_valuation_approximation t C₀) (z : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℤ) (T : Finset ι) {θ : ℝ} {a : graded_ideal_witt_constructions.grid_index_type dep}
    (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) a ≤ θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) {J : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ graded_ideal_witt_constructions.chart_scheme S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.one_then_delta + β.1.2)) :
    (S.stab_sup_pi t).map_algEndo
        (graded_ideal_witt_constructions.val (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T (graded_ideal_witt_constructions.int_to_witt_vector S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (finset_sum_zf (gen_set_at_j dep T)) 0 ((gen_set_at_j dep T).card * S.P.A - θ)) := by
  rw [Sub.map_algEndo_mul, Sub.map_algEndo_mul]
  refine (Sub.sub_map_le_of_le _ ((Sub.sub_map_le_of_le J (S.valuation_bound_by_translated_set a t)).trans (S.valuation_bound_from_relation_frobenius_weighted_sandwich left_kernel_of_one_minus_eps _))).trans ?_
  refine S.m.a.G.sub_map_sub_le ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have reindex_valuation : ∀ β ∈ gen_set_at_j dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.height_data_distance (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.one_then_delta + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (prime_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [weight_add_decompose S d w β, (weight_two_sided_bound_valuation_counting_bounds_2 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum reindex_valuation)
  rw [← hs, weight_decompose_as_singleton_sum] at ha
  simp only [← truncation_coefficient_identity, sum_indicator_weight_eq_finset_sum] at ha
  have card : ((gen_set_at_j dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.delta_at_least_eight]) (by linarith [S.delta_at_least_eight])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem map_mul_left_le_valuation_submodule (h : S.good_element_structure_derivation_valuation_approximation t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_3 S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).map
      (LinearMap.mulLeft (alg_closure_zmod_p_unitary_approximation_setup S.p) (S.h.e z)) ≤ valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift (S.sub_from_integer_weights z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (restrict_support_le_submodule_valuation_counting_bounds_2 fun a ha => ?_)
  obtain ⟨J, left_kernel_of_one_minus_eps, err⟩ := S.h.lift.point z
  have main := (combined_size_depth_exponential_bound h (fun β => z β.1.1) T ha left_kernel_of_one_minus_eps).trans (lift_submodule_inequality _)
  have small := (real_inequality_linear_bound err ((S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.sub_from_integer_weights z T θ))
  rw [← Sub.map_algEndo_mul] at small
  have total := (Sub.map_algEndo_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurable_set_ratio_ge_valuation_counting_bounds_2 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : growth_parameters B | c ≤ valuation_eventually_max s t ω} := measurableSet_le measurable_const (measurable_pair_of_nnreal_functions s t)

theorem hilbert_series_le_valuation_submodule_omega (h : S.good_element_structure_derivation_valuation_approximation t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    graded_ideal_witt_constructions.weight_ge_submodule_graded_ideal_witt_constructions_3 S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) (fun l => ω l) γ ≤ valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift (S.sub_from_real_weights ω γ)) := by
  refine restrict_support_le_submodule_valuation_counting_bounds_2 fun a (ha : γ ≤ _) => ?_
  refine (S.valuation_bound_by_translated_set a t).trans (S.m.a.G.height_bound_sub ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.singleton_measure_lower_bound d).trans (le_trans (S.m.mono ?_) (lift_submodule_inequality _))
  have lp_element_measurable : MeasurableSet {x : growth_parameters (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) | ∀ β, |S.P.y x β - S.height_data_distance d β| ≤ 2} := by
    have := S.P.measurable_P_y (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.transition_matrix_zero_u]
  refine S.X.C.cell_monotone_ae (S.P.measurableSet_P_band_measure_sets_5.inter lp_element_measurable) (measurable_set_ratio_ge_valuation_counting_bounds_2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, of_target⟩
  rw [← hs, weight_decompose_as_singleton_sum] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.height_data_distance d β := (abs_le.1 (of_target β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(weight_two_sided_bound_valuation_counting_bounds_2 h hd β).1, S.delta_at_least_eight]) (ω _).2

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
