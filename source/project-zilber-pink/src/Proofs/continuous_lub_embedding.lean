module

public import Proofs.continuous_lub_selection
public import Proofs.filter_shift_convexity
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {A B n : T.Sub Unit}

theorem rel_finite_for_unit_lattice (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) ⟨A, hA⟩ ⟨B, hB⟩

theorem antisymm_via_valuation (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (boolean_component_weight : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 B ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := rel_toReal_eq_diff hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (rel_finite_for_unit_lattice hB hA)

theorem rel_le_all_eps_imp_le (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem rel_neg_epsilon_eq_epsilon (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.nat_poly_bound_growth_bound_predicates (-ε) n) n).toReal = ε := by
  have hC := T.pointwise_bound _ hn
  have le : n ≤ T.nat_poly_bound_growth_bound_predicates (-ε) n := (shift_zero_eq_id_shift_lift_convexity hC).ge.trans (antitone_in_time (by linarith) hC)
  rw [rel_toReal_eq_diff (eval_of_le_member_in_le _ hn) hn le, translate_degree_shift _ hn]
  simp

theorem le_of_le_neg_epsilon_all (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.nat_poly_bound_growth_bound_predicates (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.nat_poly_bound_growth_bound_predicates (-ε) n) n ≠ ∞ := fun ε =>
    rel_finite_for_unit_lattice (eval_of_le_member_in_le _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.nat_poly_bound_growth_bound_predicates (-ε) n) n := fun ε hε => by
    simpa only [T.rel_zero_of_le (h ε hε), zero_add] using T.rel_triangle_ineq A (T.nat_poly_bound_growth_bound_predicates (-ε) n) n
  refine rel_le_all_eps_imp_le (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← rel_neg_epsilon_eq_epsilon hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem main_estimates_and_descent.nat_poly_bound_growth_bound_predicates {φ : ℝ} (h : T.main_estimates_and_descent n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.main_estimates_and_descent (T.nat_poly_bound_growth_bound_predicates t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := zero_in_cone
  exact ⟨(antitone_in_time (by linarith [le_abs_self t]) ho).trans
      ((add_apply_2 t φ ho).trans_le ((strict_mono_iff t (T.power_in_span _ _ ho) hn).2 h.1)),
    ((strict_mono_iff t hn (T.power_in_span _ _ ho)).2 h.2).trans
      ((add_apply_2 t (-φ) ho).symm.trans_le (antitone_in_time (by linarith [neg_abs_le t]) ho))⟩

end ring_like_structure_on_relation

namespace theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {y : step_function_structure_entropy_decomposition_determinant 𝔏} {R φ δ : ℝ}

theorem sup_step_le_n (hy : y.bounded_support_step R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau (y.step β)) ≤ n) : (v.step_function_map y).pt.1 ≤ n := by
  refine ring_like_structure_on_relation.rel_le_all_eps_imp_le (ring_like_structure_on_relation.rel_finite_for_unit_lattice (v.step_function_map y).pt.2 hn) fun δ hδ => ?_
  set z := y.quantize_step δ 0 hδ
  have hz : (v.step_function_map z).pt.1 ≤ n := (v.range_finite_2 z (hy.step_approx_finite_range hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((ring_like_structure_on_relation.strict_mono_iff _ (v.pure _).1 (v.pure _).1).2 (v.conjugate_tau.mono (step_function_structure_entropy_decomposition_determinant.step_approx_le_step y hδ β))).trans
        (h β)
  have three_way_shifted_sum : v.T.rel (v.step_function_map y).pt.1 n ≤ v.T.rel (v.step_function_map y).pt.1 (v.step_function_map z).pt.1 := by
    simpa only [v.T.rel_zero_of_le hz, add_zero] using v.T.rel_triangle_ineq _ (v.step_function_map z).pt.1 n
  refine (ENNReal.toReal_mono (ring_like_structure_on_relation.rel_finite_for_unit_lattice (v.step_function_map y).pt.2 (v.step_function_map z).pt.2) three_way_shifted_sum).trans
    <| (ring_like_structure_on_relation.relation_bounded_by_distance _ _).trans <| (v.lipschitz_one.dist_le_mul y z).trans ?_
  simpa [v.sub_unit_trivial] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) hδ y

theorem b_lipschitz_in_y_continuous_lub_embedding_3 (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) {n} (h0 : v.atom_2 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n chain_of_boxes.o := by
  have key := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n chain_of_boxes.o h0 v.rank_zero_eq_zero
  simp only [v.b_at_origin_is_zero, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact step_function_structure_entropy_decomposition_determinant.dist_proj_le_two_dist v.sub_unit_trivial y y'

theorem b_lipschitz_in_n_continuous_lub_embedding_3 (y : step_function_structure_entropy_decomposition_determinant 𝔏) {n n'} (h0 : v.atom_2 n = 0) (k_nonneg : v.atom_2 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * p_adic_norm_formula y * dist n n' := by
  have prime_pl_coeff_zero : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.b_scales_linearly 0 0 0 m
  have key := (v.g_lipschitz_and_bilinear_bound y 0).2.2.2.2 n n' h0 k_nonneg
  simp only [prime_pl_coeff_zero, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact step_function_structure_entropy_decomposition_determinant.dist_proj_le_two_dist v.sub_unit_trivial y 0

theorem integral_bot_zero (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : v.T.limit_under_at_top_def (v.conjugate_tau ⊥) n.pt.1 = 0 := by
  rw [v.lattice_map_bot_is_bot]
  exact ring_like_structure_on_relation.height_of_bot_is_zero n.pt.2

theorem integral_top_zero_at_vanishing {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (h0 : v.atom_2 n = 0) :
    v.T.limit_under_at_top_def (v.conjugate_tau ⊤) n.pt.1 = 0 := by
  have e := ring_like_structure_on_relation.height_of_full_pow (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at e
  rw [v.matrix_sub_top_eq_pow, e, show v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n.pt.1 = 0 from h0, mul_zero]

theorem integral_difference_bound_continuous_lub_embedding {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hb : v.T.main_estimates_and_descent n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.limit_under_at_top_def (v.conjugate_tau S') n.pt.1 - v.T.limit_under_at_top_def (v.conjugate_tau S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.h_rank_eq_val] using
    ring_like_structure_on_relation.height_lipschitz_in_divisor (v.pure S) (v.pure S') (v.conjugate_tau.mono h) n.pt.2 hb

theorem bessel_function_step_approximation_bound (hy : y.bounded_support_step R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (h0 : v.atom_2 n = 0) (hb : v.T.main_estimates_and_descent n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limit_under_at_top_def (v.conjugate_tau (C i)) n.pt.1| ≤
      δ * (2 * dist n chain_of_boxes.o + φ) := by
  set z := y.quantize_step δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limit_under_at_top_def (v.conjugate_tau (y.step (i * δ))) n.pt.1 := by
    rw [v.b_as_integral_over_steps z (hy.step_approx_finite_range hδ) n h0]
    exact hy.integral_step_approx_eq_sum hδ (fun S => v.T.limit_under_at_top_def (v.conjugate_tau S) n.pt.1) (v.integral_bot_zero n)
      (v.integral_top_zero_at_vanishing h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n chain_of_boxes.o :=
    (v.b_lipschitz_in_y_continuous_lub_embedding_3 y z h0).trans (by
    gcongr; simpa [v.sub_unit_trivial] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) hδ y)
  have polynomial_vanishing_bound_instance := telescoping_sum_Ioc_entropy_decomposition_determinant_3 (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at polynomial_vanishing_bound_instance
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [valued_complete_lattice.val_le_diameter a, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 b, v.sub_unit_trivial]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.limit_under_at_top_def (v.conjugate_tau (y.step (i * δ))) n.pt.1 - v.T.limit_under_at_top_def (v.conjugate_tau (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.integral_difference_bound_continuous_lub_embedding hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, polynomial_vanishing_bound_instance]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end theory_with_continuous_lub

end entropy_decomposition_determinant
