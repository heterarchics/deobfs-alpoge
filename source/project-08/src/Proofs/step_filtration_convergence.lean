module

public import Proofs.frobenius_manin_valuation
public import Proofs.submodule_index_structure
public import Proofs.gauss_sum_ring_hom
import Proofs.embedding_valuation_properties
import Proofs.distinguished_subset
import Proofs.step_function_infimum

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights

section Limits
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem limit_preserves_step_relation {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, valued_lattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (step_function_structure_entropy_decomposition_determinant.step_distance_lower_bound (x n) x₀ a hr)

theorem tendsto_scaled_to_x_teichmuller_eval_continuity_2 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (step_function_truncate R z) z) atTop (𝓝 0) := by
  refine (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [(exists_bounded_of_nat R z).1 a, truncated_step_explicit, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tail_measure_vanishes (G : orthogonal_decomposition_probabilistic_independence_bounds M) :
    Tendsto (fun R : ℕ => finite_strict_complete_distance.rank_in_subset (1 - G.probability_x (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.one_minus_sum_pi_tendsto_zero.comp lim).congr fun R => ?_
  refine congrArg (fun e => finite_strict_complete_distance.rank_in_subset (1 - e)) (G.right_cancellation_x fun i => ?_)
  rw [sum_pi_mul_pi_eq_ite, G.indicator_mul_pi_indicator_submodule_annihilator]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem relation_bound_by_complement {u e : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {P B : M.Sub Unit} (h : ∀ v ∈ submodule_of_sub P, e.1 v = v → u.1 v ∈ submodule_of_sub B) :
    valued_lattice.rel (P.map_algEndo u : M.Sub Unit) B ≤ finite_strict_complete_distance.rank_in_subset (1 - e) := by
  have le : (P ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.comap_algEndo (1 - e) ⊥).map_algEndo u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 hx.2) ()
    exact sub_unit_le_implies_mem le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := mul_rel_monotone u inf_le_left le
  rw [val_bot_eq_zero_matroid_filtration_valuation, entropy_comap_add (1 - e) P] at this
  linarith [rank_mono_2 (support_action_le_support (1 - e) P), support_eq_lifted_degree_bound (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

@[simp] theorem ternary_at_zero (a b c : M.F) : one_point_case_split_module_map_teichmuller a b c ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = a := by simp [one_point_case_split_module_map_teichmuller]
@[simp] theorem ternary_at_one (a b c : M.F) : one_point_case_split_module_map_teichmuller a b c ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = b := by simp [one_point_case_split_module_map_teichmuller]
@[simp] theorem ternary_at_infinity (a b c : M.F) : one_point_case_split_module_map_teichmuller a b c OnePoint.infty = c := by simp [one_point_case_split_module_map_teichmuller]

theorem mem_frobenius_orbit_set {v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} :
    v ∈ three_point_finset p ↔ v = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ∨ v = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ∨ v = OnePoint.infty := by simp [three_point_finset]

theorem finsum_frobenius_orbit_set (f : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → ℝ) :
    ∑ v ∈ three_point_finset p, f v = f (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + f (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + f OnePoint.infty := by
  classical
  rw [three_point_finset, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem frobenius_manin_eval_eq (T : triple_complementary_flag M) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller T.x₀ T.x₁ T.x') t = T.subtype_structure_instance.mk_step_function_data.ef (t, 1) := by
  refine eq_of_divisor_data_no_bound p _ _ _ T.subtype_structure_instance ![(0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), OnePoint.infty, (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [mem_frobenius_orbit_set]
    tauto
  · fin_cases v <;> simp [matrix_step_function_data_structure.linear_2, triple_complementary_flag.subtype_structure_instance, triple_complementary_flag.sl3_generators, scaled_base_point]
  · fin_cases v <;> simp [triple_complementary_flag.subtype_structure_instance]

theorem frobenius_manin_lipschitz (a b c a' b' c' : M.F) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    dist (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) s) (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [finsum_frobenius_orbit_set] using dist_agg_le_sum_dist p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) (one_point_case_split_module_map_teichmuller a' b' c') s

theorem frobenius_manin_step_shift {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (r : ℝ) :
    (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) s).step r ≤ (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → ℝ := fun v => if v = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) then α else if v = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) then β else γ
  have sum : ∑ v ∈ three_point_finset p, k v = α + β + γ := by simp [finsum_frobenius_orbit_set, k]
  rw [← step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, ← sum, ← agg_linear_map]
  refine agg_step_monotone p _ _ _ s (fun v boolean_component_weight => ?_) r
  rcases mem_frobenius_orbit_set.1 boolean_component_weight with rfl | rfl | rfl <;> simpa [k]

theorem frobenius_manin_frobenius_twist (a b c : M.F) (e : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) (t ^ p ^ e : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (onepoint_embedding_zmodp_to_k p) = three_point_finset p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, ring_hom_preserves_zero_in_zmod, ring_hom_preserves_one_in_zmod, ring_hom_preserves_infinity, three_point_finset]
  have h := agg_scaled_by_prime_power_zmod p (one_point_case_split_module_map_teichmuller a b c) ((chain_threshold_structure.iterated_frobenius (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [tensor_decomposition_full, chain_threshold_structure.down_up_id_one_point, nodes, embedding_weighted_sum_approximation.frobenius_up_power_embedding_weighted_sum_approximation_2] at h
  rw [← h]
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  rcases mem_frobenius_orbit_set.1 boolean_component_weight with rfl | rfl | rfl <;> simp

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem frobenius_manin_limit_convergence (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    Tendsto (fun R => (approximation_step_frobenius_approximation_convergence G b R).subtype_structure_instance.mk_step_function_data.ef (t, 1)) atTop (𝓝 (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (conditional_on_K_parameters G) b (step_function_half G)) t)) := by
  have lim := ((tendsto_scaled_to_x_teichmuller_eval_continuity_2 (z := conditional_on_K_parameters G) fun a => by rw [step_neg_half_eval, step_neg_half_eval, Int.ceil_intCast]).add
    (tendsto_scaled_to_x_teichmuller_eval_continuity_2 int)).add (tendsto_scaled_to_x_teichmuller_eval_continuity_2 (z := step_function_half G) fun a => by rw [step_half_eval, step_half_eval, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← frobenius_manin_eval_eq]
  exact frobenius_manin_lipschitz ..

theorem frobenius_manin_unit_factorization (low : ∀ n, shifted_antitone_bound (fun l : ℤ => b.step l) n (G.over_of_apply (binomial_coefficient_sequence (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (-1) (-1) n))) {t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} (hu : u.1 = G.over_of_apply fun H => t⁻¹ ^ H) :
    limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (conditional_on_K_parameters G) b (step_function_half G)) t = unit_action_on_F u b := by
  have norm_embedding_le_one : ∀ l : ℤ, (b.step l).map_algEndo u.1 ≤ (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (conditional_on_K_parameters G) b (step_function_half G)) t).step l := fun l => by
    refine limit_preserves_step_relation (frobenius_manin_limit_convergence G int t) (tail_measure_vanishes G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact relation_bound_by_complement fun v hb boolean_component_weight => hu ▸ step_membership_transfer G low boolean_component_weight hR hb h₀ h₁
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [unit_action_step_eq_mul, int]
    exact (norm_embedding_le_one _).trans (step_function_structure_entropy_decomposition_determinant.anti _ (Int.le_ceil a))
  · rw [agg_component_eq_sum, finsum_frobenius_orbit_set, ternary_at_zero, ternary_at_one, ternary_at_infinity, add_right_comm, step_functions_sum_zero, zero_add]
    rw [unit_action_on_F, finite_strict_complete_distance.cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.map_mean_preserved]

end entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
