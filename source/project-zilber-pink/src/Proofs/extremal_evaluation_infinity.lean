module

public import Proofs.bounded_linear_equivalence
public import Proofs.probabilistic_covering_selection
public import Proofs.admissible_valuation_limit
public import Proofs.ultrafilter_sum_approximation
public import Proofs.valuation_preserving_map
import Proofs.orthogonal_norm_expansion
import Proofs.zmod_gauss_sum_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open Classical in
def evaluate_at_infty (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  limit_of_frobenius_twists p (Finset.univ.map (proportional_entries_from p)) (fun v => z (Function.invFun (proportional_entries_from p) v)) t
def norm_at_infty (z : OnePoint (ZMod p) → M.F) : ℝ := p_adic_norm_formula (evaluate_at_infty z OnePoint.infty)
namespace full_equivalence_data
def star (X : full_equivalence_data a) (l : ℝ≥0) (t : OnePoint K) : M.F := evaluate_at_infty (fun s => l • X.half_sum_def s) t
def S (X : full_equivalence_data a) : ℝ := p_adic_norm_formula (X.star 1 OnePoint.infty)
def is_extremal_condition (X : full_equivalence_data a) : Prop :=
  p_adic_norm_formula (X.star 1 OnePoint.infty) = (p - 1) * p_adic_norm_formula (X.half_sum_def OnePoint.infty)
def compose_with_map (X : full_equivalence_data a) : M.F := evaluate_at_infty (fun s => X.F (one_point_to_finsupp s)) OnePoint.infty
def scaled_length (X : full_equivalence_data a) : ℝ := p_adic_norm_formula X.compose_with_map ^ 2
def val_power_bound (X L : full_equivalence_data a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.half_sum_def OnePoint.infty) ((2 : ℝ≥0) • L.half_sum_def OnePoint.infty)
structure good_pair_structure_bounded_linear_combination_extremality (X P : full_equivalence_data a) : Prop where
  compat : all_four_evals_vanish X P
  lift_to_non_T_sigma : P.is_extremal_condition
  eq : X.S = val_power_bound X P
end full_equivalence_data

section indexing_map_density_and_fiber_bounds
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem inv_fun_left_id_one_point (s : OnePoint (ZMod p)) : Function.invFun (proportional_entries_from (K := K) p) (proportional_entries_from p s) = s :=
    Function.leftInverse_invFun (proportional_entries_from p).injective s

theorem projective_line_cardinality_probabilistic_independence_bounds : (Finset.univ.map (proportional_entries_from (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, onepoint_image_card_eq_k]

theorem sum_reindex_bijection {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (proportional_entries_from (K := K) p), f (Function.invFun (proportional_entries_from p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [inv_fun_left_id_one_point]

private theorem projective_line_card_at_least_three : 3 ≤ (Finset.univ.map (proportional_entries_from (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [projective_line_cardinality_probabilistic_independence_bounds]; omega

private theorem projective_line_card_minus_two : ((Finset.univ.map (proportional_entries_from (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [projective_line_cardinality_probabilistic_independence_bounds]; push_cast; ring

private theorem constant_norm_implies_weighted_sum_property {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, p_adic_norm_formula (z s) = n) : pairwise_separated_equal_norm (Finset.univ.map (proportional_entries_from p)) (fun v => z (Function.invFun (proportional_entries_from
        p) v)) n := ⟨by simpa [inv_fun_left_id_one_point] using ho, by simpa [inv_fun_left_id_one_point] using hn⟩

private theorem full_equivalence_data.constant_norm_for_element_evaluation (X : full_equivalence_data a) : pairwise_separated_equal_norm (Finset.univ.map (proportional_entries_from p))
    (fun v => X.half_sum_def (Function.invFun (proportional_entries_from p) v)) (p_adic_norm_formula (X.half_sum_def OnePoint.infty)) := constant_norm_implies_weighted_sum_property (fun _
        _ h => X.distinct_index_orthogonality h) fun s => X.norm_independent_of_point_bounded_linear_combination_extremality s OnePoint.infty

end indexing_map_density_and_fiber_bounds
theorem degree_equals_weighted_sum_of_norms (z : OnePoint (ZMod p) → M.F) :
    norm_at_infty z = p_adic_norm_formula (omega_comap p (Finset.univ.map (proportional_entries_from p)) fun v => z (Function.invFun (proportional_entries_from p) v)) := (circumcenter_eq_via_one_point
        p _ _ OnePoint.infty).symm

theorem height_invariant_under_homomorphism (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) =
    finite_strict_complete_distance.theta_log_map A)
    (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => finite_strict_complete_distance.lift_filter_from_submodule φ h (z s)) = norm_at_infty z := by
  simp only [norm_at_infty, evaluate_at_infty]
  rw [commorphism_preserves_weighted_sum]
  set x := limit_of_frobenius_twists p (Finset.univ.map (proportional_entries_from (K := K) p)) (fun v => z (Function.invFun (proportional_entries_from p) v))
      OnePoint.infty
  exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ x x).2

theorem height_invariant_under_gl2_action (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => z (γ • s)) =
    norm_at_infty z := by
  classical
  set gamma_inv_map := (γ⁻¹).map (algebraMap (ZMod p) K) with h_intro_5
  have hr : ∀ s, proportional_entries_from (K := K) p (γ⁻¹ • s) = gamma_inv_map • proportional_entries_from p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (proportional_entries_from (K := K) p)).image (gamma_inv_map • ·) = Finset.univ.map (proportional_entries_from p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((gamma_inv_map • ·) ∘ proportional_entries_from (K := K) p) = proportional_entries_from p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [norm_at_infty, evaluate_at_infty]
  symm
  rw [← sum_gl_invariant p _ (fun v => z (Function.invFun (proportional_entries_from p) v)) OnePoint.infty gamma_inv_map,
    norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ (gamma_inv_map • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg p_adic_norm_formula (sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  have e : gamma_inv_map⁻¹ • proportional_entries_from (K := K) p s = proportional_entries_from p (γ • s) := by
    rw [h_intro_5, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, inv_fun_left_id_one_point]

theorem height_scaling_by_p (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => (p : ℝ≥0) • z s) = p * norm_at_infty z := by
  have h := sum_scaling_zmod (p := p) (z := fun v => z (Function.invFun (proportional_entries_from p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [norm_at_infty, evaluate_at_infty]
  rw [norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ OnePoint.infty (factorization_exponent_stability_result p 1 OnePoint.infty), h, norm_smul_nnreal, NNReal.coe_natCast]

theorem full_equivalence_data.S_equals_height_of_underlying (X : full_equivalence_data a) : X.S = norm_at_infty X.half_sum_def := by simp only [S, star, norm_at_infty, _root_.one_smul]

theorem full_equivalence_data.S_characterization_via_infty (X : full_equivalence_data a) : X.is_extremal_condition ↔ X.S = (p - 1) * p_adic_norm_formula (X.half_sum_def
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem height_monotone_under_map_probabilistic_independence_bounds (hM : M.lift_sum_formula = 1) (d : finite_strict_complete_distance.chain_transfer_class M N) (z : OnePoint (ZMod p) → M.F) :
    norm_at_infty z ≤ norm_at_infty fun s => d.to_module_map (z s) := valuation_monotone_under_morphism p _ _ _ d _

theorem height_triangle_inequality_probabilistic_independence_bounds (hM : M.lift_sum_formula = 1) (z z' : OnePoint (ZMod p) → M.F) :
    norm_at_infty z ≤ norm_at_infty z' + ∑ s, dist (z s) (z' s) := by
  set A := limit_of_frobenius_twists p (Finset.univ.map (proportional_entries_from (K := K) p)) (fun v => z (Function.invFun (proportional_entries_from p) v))
      OnePoint.infty
  set B := limit_of_frobenius_twists p (Finset.univ.map (proportional_entries_from (K := K) p)) (fun v => z' (Function.invFun (proportional_entries_from p) v))
      OnePoint.infty
  have t : p_adic_norm_formula A ≤ p_adic_norm_formula B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := sum_dist_le_sum_dist p (Finset.univ.map (proportional_entries_from (K := K) p)) (fun v => z (Function.invFun (proportional_entries_from p) v))
    (fun v => z' (Function.invFun (proportional_entries_from p) v)) OnePoint.infty
  rw [sum_reindex_bijection (fun s => dist (z s) (z' s))] at l
  simp only [norm_at_infty, evaluate_at_infty]
  linarith

theorem height_squared_upper_bound (hM : M.lift_sum_formula = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, p_adic_norm_formula
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → fin_sum_inclusion (z s) (z s') = t) : norm_at_infty z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        norm_sq_bound_equal_inner_products_probabilistic_independence_bounds_3 (z := fun v => z (Function.invFun (proportional_entries_from p) v)) projective_line_cardinality_probabilistic_independence_bounds
    (Fact.out : p.Prime).pos (by simpa [inv_fun_left_id_one_point] using hn) (by simpa [inv_fun_left_id_one_point] using ht) _

theorem height_squared_translation_formula (hM : M.lift_sum_formula = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
    n n')
    (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z s)) (h0 : ∑ s, fin_sum_inclusion (z s) n = 0) :
    norm_at_infty (fun s => z s ⊞₂ n) ^ 2 = norm_at_infty z ^ 2 + (p + 1) ^ 2 * p_adic_norm_formula n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (proportional_entries_from (K := K) p), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z (Function.invFun (proportional_entries_from p)
      v)) :=
    fun v _ => hk _
  have e := sum_add_smul_eq p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, projective_line_cardinality_probabilistic_independence_bounds] at e
  have i0 := inner_product_sum_decomposition_probabilistic_independence_bounds_3 h hk' OnePoint.infty
  rw [sum_reindex_bijection (fun s => fin_sum_inclusion (z s) n), h0] at i0
  simp only [norm_at_infty, evaluate_at_infty]
  rw [e, norm_sq_expansion, inner_smul_right_normed_cone_structure, i0, norm_smul_nnreal]
  push_cast
  ring

theorem height_vanishing_after_scaling (hM : M.lift_sum_formula = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, p_adic_norm_formula (z s) = n) (h : (p - 1) * n ≤ norm_at_infty z) : norm_at_infty (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [degree_equals_weighted_sum_of_norms]
  refine (constant_norm_implies_weighted_sum_property ho hn).vanishing_sum_when_card_theta_eq_two projective_line_card_at_least_three (by rw [projective_line_card_minus_two, ← degree_equals_weighted_sum_of_norms]; exact h)
      ?_
  rw [projective_line_cardinality_probabilistic_independence_bounds]; push_cast; field_simp

namespace full_equivalence_data
variable {X Y Z L : full_equivalence_data a} (hM : M.lift_sum_formula = 1)
include hM
theorem star_scaling_law_bounded_linear_combination_extremality_3 (X : full_equivalence_data a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, smul_measure_commute, _root_.one_smul]

theorem star_norm_equals_S (X : full_equivalence_data a) (l : ℝ≥0) (t) : p_adic_norm_formula (X.star l t) = (l • X).S := by
  rw [star_scaling_law_bounded_linear_combination_extremality_3 hM, S, star, star, evaluate_at_infty, evaluate_at_infty, norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [full_equivalence_data.star, h.half_sum_def]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [full_equivalence_data.S, full_equivalence_data.S, Eqv.star hM h]

theorem star_commutes_with_isomorphism (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) (l t) : (X.map_isometry_bounded_linear_combination_extremality_2 i).star l t = i.to_module_map (X.star l t)
    := by
  simp only [star, evaluate_at_infty, commute_bounded_linear_combination_extremality_3, equivariant_morphism_structure.to_module_map, ← map_preserves_smul]
  rw [commorphism_preserves_weighted_sum]

theorem S_invariant_under_isomorphism (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : (X.map_isometry_bounded_linear_combination_extremality_2 i).S = X.S := by
  rw [S, S, star_commutes_with_isomorphism hM]
  exact isometry_preserves_norm_probabilistic_independence_bounds_4 i.hom (i.theta_log_map Unit) _

theorem size_of_wrap_eq_size (X : full_equivalence_data a) : X.dual_rep.S = X.S := by
  obtain ⟨γ, hγ⟩ := exists_GL2_element_commutes_with (K := K) (p := p)
  rw [S_equals_height_of_underlying, S_equals_height_of_underlying, show X.dual_rep.half_sum_def = fun s => X.half_sum_def (γ • s) from funext (hγ X), height_invariant_under_gl2_action]

theorem size_of_shift_eq_size (X : full_equivalence_data a) (ι) : (X.lift_zmod_equidistribution_approximation ι).S = X.S := by
  obtain ⟨g, hg⟩ := exists_embedding_factorization (a := a) ι
  rw [S_equals_height_of_underlying, S_equals_height_of_underlying, show (X.lift_zmod_equidistribution_approximation ι).half_sum_def = fun s => a.to_module_map g (X.half_sum_def s) from funext (hg X)]
  exact height_invariant_under_homomorphism _ _ _

theorem size_monotone_under_map {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : d.perm_preserves_agreement_sets X X') : X.S ≤ X'.S := by
  rw [S_equals_height_of_underlying, S_equals_height_of_underlying, show X'.half_sum_def = fun s => d.to_module_map (X.half_sum_def s) from funext h.half_sum_def]
  exact height_monotone_under_map_probabilistic_independence_bounds hM d.tochain_transfer_class X.half_sum_def

theorem size_squared_decomposition (X : full_equivalence_data a) : X.scaled_length = (p + 1) ^ 2 * p_adic_norm_formula (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.compose_with_map = evaluate_at_infty (fun s => X.half_sum_def s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [compose_with_map]; congr 1; funext s; exact (X.half_convolution_decomposition s).1.symm
  have key := height_squared_translation_formula hM X.half_sum_def (X.V_V_prime_orthogonal.smul (1 / 2))
    (fun s => X.V_V_prime_orthogonal.mirror_smul_pair ((reflexive_bounded_linear_combination_extremality X).equivalent_pair_V_orthogonality s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.cone_line_eval_V_zero s)
  rw [scaled_length, e]
  change norm_at_infty _ ^ 2 = _
  rw [key, ← S_equals_height_of_underlying, norm_smul_nnreal, mul_pow, volume_squared_identity]
  push_cast
  ring

theorem s_le_t_pow (X : full_equivalence_data a) : X.S ≤ (p - 1) * p_adic_norm_formula (X.half_sum_def OnePoint.infty) := by
  rw [S_equals_height_of_underlying, degree_equals_weighted_sum_of_norms, ← projective_line_card_minus_two (K := K)]
  exact X.constant_norm_for_element_evaluation.three_point_perturbation_bound (by have := projective_line_card_at_least_three (K := K) (p := p); omega)

theorem size_triangle_inequality_bounded_linear_combination_extremality (X Y : full_equivalence_data a) : X.S ≤ Y.S + (p + 1) * dist (X.half_sum_def OnePoint.infty) (Y.half_sum_def
    OnePoint.infty) := by
  rw [S_equals_height_of_underlying, S_equals_height_of_underlying]
  refine (height_triangle_inequality_probabilistic_independence_bounds hM X.half_sum_def Y.half_sum_def).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => distance_independent_of_point X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    onepoint_image_card_eq_k, nsmul_eq_mul]
  push_cast
  ring

theorem size_smul_linear (X : full_equivalence_data a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [S_equals_height_of_underlying, S_equals_height_of_underlying, ← height_scaling_by_p, show ((p : ℝ≥0) • X).half_sum_def = fun s => (p : ℝ≥0) • X.half_sum_def s from funext
      (smul_measure_commute _ X)]

omit [IsAlgClosed K] hM in
theorem distance_squared_formula_bounded_linear_combination_extremality_3 (h : all_four_evals_vanish X L) : val_power_bound X L ^ 2 =
    ((p + 1) ^ 2 * p_adic_norm_formula (X.f 0) ^ 2 - 4 * (p + 1) * f_zero_distance X L + 4 * p_adic_norm_formula (L.f 0) ^ 2) / 2 := by
  rw [val_power_bound, dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, norm_smul_nnreal, bracket_group_invariant, mul_pow, mul_pow, norm_squared_half_of_f_zero, norm_squared_half_of_f_zero,
    h.inner_product_half_of]
  push_cast
  ring

theorem is_extremal_condition.size_of_scaled_special_is_zero (h : L.is_extremal_condition) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [S_equals_height_of_underlying, show ((2 / ((p : ℝ≥0) + 1)) • L).half_sum_def = fun s => (2 / ((p : ℝ≥0) + 1)) • L.half_sum_def s from
    funext (smul_measure_commute _ L)]
  exact height_vanishing_after_scaling hM L.half_sum_def (fun _ _ hst => L.distinct_index_orthogonality hst) (fun s => L.norm_independent_of_point_bounded_linear_combination_extremality s OnePoint.infty)
    (by rw [← S_equals_height_of_underlying]; exact h.ge)

theorem size_le_distance_to_special (X : full_equivalence_data a) (h : L.is_extremal_condition) : X.S ≤ val_power_bound X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (size_triangle_inequality_bounded_linear_combination_extremality hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.size_of_scaled_special_is_zero hM, zero_add, val_power_bound, smul_measure_commute]
  conv_rhs => rw [← hc, ← _root_.smul_smul, normed_smul_metric_space.dist_smul_nnreal]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem is_extremal_condition.extremal_existence (h : X.is_extremal_condition) : ∃ w : linear_recurrence_and_polynomial_bounds p M, extremal_vector_structure (Finset.univ.map
    (proportional_entries_from p))
    (fun v => X.half_sum_def (Function.invFun (proportional_entries_from p) v)) (p_adic_norm_formula (X.half_sum_def OnePoint.infty)) w :=
        X.constant_norm_for_element_evaluation.extremal_existence projective_line_card_at_least_three
    (by rw [projective_line_card_minus_two, ← degree_equals_weighted_sum_of_norms, ← S_equals_height_of_underlying]; exact h.ge)

theorem size_lower_bound_implies_special (h : (p - 1) * p_adic_norm_formula (X.half_sum_def OnePoint.infty) ≤ X.S) : X.is_extremal_condition :=
    le_antisymm (s_le_t_pow hM X) h

theorem size_squared_lower_bound_implies_special (h : (p - 1) ^ 2 * p_adic_norm_formula (X.half_sum_def OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.is_extremal_condition := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine size_lower_bound_implies_special hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (norm_nonneg_normed_cone_structure_3 _)

open Classical in
theorem is_extremal_condition.scaled_cardinality (h : X.is_extremal_condition) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    limit_of_frobenius_twists p (T.map (proportional_entries_from p)) (fun v => X.half_sum_def (Function.invFun (proportional_entries_from p) v)) (proportional_entries_from p s) = X.half_sum_def s := by
  obtain ⟨w, hw⟩ := h.extremal_existence
  have hT' : T.map (proportional_entries_from p) ⊆ Finset.univ.map (proportional_entries_from (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (proportional_entries_from (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← limit_component_identity, (hw.mono hT').cost_of_constrained_map_eq_scaled_phi (X.constant_norm_for_element_evaluation.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.box_sum_over_finite_set (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.norm_independent_of_point_bounded_linear_combination_extremality _ _),
      inv_fun_left_id_one_point]

theorem is_extremal_condition.congr (h : X.is_extremal_condition) (e : Eqv X Y) : Y.is_extremal_condition := by
  unfold is_extremal_condition at *
  rwa [← Eqv.star hM e, ← e.half_sum_def]

theorem special_iff_smul : ((p : ℝ≥0) • X).is_extremal_condition ↔ X.is_extremal_condition := by
  rw [S_characterization_via_infty, S_characterization_via_infty, size_smul_linear hM, smul_measure_commute, norm_smul_nnreal, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * p_adic_norm_formula (X.half_sum_def OnePoint.infty)) = p * ((p - 1) * p_adic_norm_formula (X.half_sum_def
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem is_extremal_condition.scalar_mul_nnreal_preserves_property (h : X.is_extremal_condition) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).is_extremal_condition := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]
    exact (special_iff_smul hM).2 ih
  | pred k ih =>
    refine (special_iff_smul hM).1 ?_
    rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem zero_scalar_mul_preserves_property (X : full_equivalence_data a) : ((0 : ℝ≥0) • X).is_extremal_condition := by
  rw [S_characterization_via_infty, S_equals_height_of_underlying, show ((0 : ℝ≥0) • X).half_sum_def = fun _ => 0 from
    funext fun s => by rw [smul_measure_commute, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]]
  simp only [norm_at_infty, evaluate_at_infty, P_at_zero_equals_zero, norm_zero_normed_cone_structure_3, mul_zero]

theorem is_extremal_condition.approx_limit_filtration_pair_tov_chain_3 {X : ℕ → full_equivalence_data a} (h : ∀ n, (X n).is_extremal_condition)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.is_extremal_condition := by
  have hd : Tendsto (fun n => dist ((X n).half_sum_def OnePoint.infty) (Y.half_sum_def OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => midpoint_distance_bound_bounded_linear_combination_extremality _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := size_triangle_inequality_bounded_linear_combination_extremality hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [size_triangle_inequality_bounded_linear_combination_extremality hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem is_extremal_condition.distance_pair_transfer {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : X.is_extremal_condition) (hd : d.perm_preserves_agreement_sets X X') :
    X'.is_extremal_condition := by
  refine size_lower_bound_implies_special (d.tochain_transfer_class.lift_sum_formula.trans hM) ?_
  rw [hd.half_sum_def, equivariant_matroid_morphism.to_module_map, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm]
  exact h.ge.trans (size_monotone_under_map hM hd)

theorem coordinate_projection_iff_property (i : equivariant_morphism_structure a b) : (X.map_isometry_bounded_linear_combination_extremality_2 i).is_extremal_condition ↔ X.is_extremal_condition := by
  rw [S_characterization_via_infty, S_characterization_via_infty, S_invariant_under_isomorphism hM, commute_bounded_linear_combination_extremality_3, equivariant_morphism_structure.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_4 i.hom (i.theta_log_map Unit)]

theorem is_extremal_condition.dual_rep (h : X.is_extremal_condition) : X.dual_rep.is_extremal_condition := by
  obtain ⟨γ, hγ⟩ := exists_GL2_element_commutes_with (K := K) (p := p)
  rw [S_characterization_via_infty, size_of_wrap_eq_size hM, hγ, X.norm_independent_of_point_bounded_linear_combination_extremality (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem is_extremal_condition.lift_zmod_equidistribution_approximation (h : X.is_extremal_condition) (ι) : (X.lift_zmod_equidistribution_approximation ι).is_extremal_condition := by
  obtain ⟨g, hg⟩ := exists_embedding_factorization (a := a) ι
  rw [S_characterization_via_infty, size_of_shift_eq_size hM, hg, group_action_on_matroid.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_4 (a.hom g) (a.theta_log_map g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem structured_height_bound.norm_squared_half_of_f_zero (h : structured_height_bound X Y Z) (h0 : full_equivalence_data.f_zero_distance X Y = 0) (s) :
    p_adic_norm_formula (Z.half_sum_def s) ^ 2 = p_adic_norm_formula (X.half_sum_def s) ^ 2 + p_adic_norm_formula (Y.half_sum_def s) ^ 2 := by
  rw [h.half_sum_def, norm_sq_expansion, h.1.midpoint_pairing_vanishes h0 s s]
  ring

theorem is_extremal_condition.height_sum_le_bounded_arithmetic_instances_3 (h : structured_height_bound X Y Z) (h0 : f_zero_distance X Y = 0) (hX : X.is_extremal_condition) (hY : Y.is_extremal_condition) :
    Z.is_extremal_condition := by
  obtain ⟨h_approx_bound_25, as_ideal_in_x⟩ := hX.extremal_existence
  obtain ⟨lift_map_x, h_w_eq_ty⟩ := hY.extremal_existence
  refine size_squared_lower_bound_implies_special hM ?_
  rw [structured_height_bound.norm_squared_half_of_f_zero h h0, S_equals_height_of_underlying, degree_equals_weighted_sum_of_norms, ← projective_line_card_minus_two (K := K)]
  simpa only [h.half_sum_def] using
    as_ideal_in_x.squared_lower_bound_on_sum_of_pairwise_sum h_w_eq_ty X.constant_norm_for_element_evaluation Y.constant_norm_for_element_evaluation projective_line_card_at_least_three fun _ _ _ _ => h.1.midpoint_pairing_vanishes h0 _ _

theorem is_extremal_condition.index_var (h : structured_height_bound X Y Z) (h0 : f_zero_distance X Y = 0) (one_point_weighted_sum_probabilistic_independence_bounds : Z.is_extremal_condition) : X.is_extremal_condition := by
  have key := norm_sq_bound_orthogonal_perturbation (p := p) (z := fun v => X.half_sum_def (Function.invFun (proportional_entries_from p) v)) hM
      Y.constant_norm_for_element_evaluation
    (by have := projective_line_card_at_least_three (K := K) (p := p); omega) (fun _ _ _ _ => h.1.midpoint_pairing_vanishes h0 _ _)
        OnePoint.infty
  simp only [← h.half_sum_def, projective_line_card_minus_two] at key
  change norm_at_infty Z.half_sum_def ^ 2 ≤ norm_at_infty X.half_sum_def ^ 2 + _ at key
  rw [← S_equals_height_of_underlying, ← S_equals_height_of_underlying, (S_characterization_via_infty Z).1 one_point_weighted_sum_probabilistic_independence_bounds, mul_pow, structured_height_bound.norm_squared_half_of_f_zero h h0] at key
  exact size_squared_lower_bound_implies_special hM (by linarith)

theorem energy_bound_implies_property (h : (p ^ 2 + 1) * p_adic_norm_formula (X.f 0) ^ 2 ≤ X.scaled_length) : X.is_extremal_condition := by
  refine size_squared_lower_bound_implies_special hM ?_
  rw [size_squared_decomposition hM] at h
  rw [norm_squared_half_of_f_zero]
  nlinarith

theorem good_pair_structure_bounded_linear_combination_extremality.distance_pair_transfer {d : equivariant_matroid_morphism a b} {P : full_equivalence_data a} {X' P' : full_equivalence_data b} (h : good_pair_structure_bounded_linear_combination_extremality X P) (hX :
    d.perm_preserves_agreement_sets X X')
    (hP : d.perm_preserves_agreement_sets P P') : good_pair_structure_bounded_linear_combination_extremality X' P' := by
  have hP' := h.lift_to_non_T_sigma.distance_pair_transfer hM hP
  refine ⟨(hX.sub_right_in hP h.compat).1, hP', le_antisymm (size_le_distance_to_special (d.tochain_transfer_class.lift_sum_formula.trans hM) X' hP')
      ?_⟩
  have hg : val_power_bound X' P' ≤ val_power_bound X P := by
    rw [val_power_bound, val_power_bound, hX.half_sum_def, hP.half_sum_def, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, ← finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul, ←
        finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul]
    exact (d.tochain_transfer_class.determinant_lipschitz_one.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (size_monotone_under_map hM hX))

end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
