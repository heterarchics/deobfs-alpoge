module
public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
import Proofs.matrix_degree_log_bound
import Proofs.companion_matrix_inverse

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem nonneg_entropy_decomposition_determinant_5 (m : ℕ) : 0 ≤ entropy_bound_m m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [entropy_bound_m]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem entropy_bound_m_is_monotone : Monotone entropy_bound_m := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [entropy_bound_m] using nonneg_entropy_decomposition_determinant_5 b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem adjugate_entry_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < product_of_denominators_entropy_decomposition_determinant t := integer_matrix_height_bounds.adjugate_entry_nonneg t
theorem adjugate_smul_identity {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    matrix_map_int_to_ring ℚ (clear_denominators_matrix t) = (product_of_denominators_entropy_decomposition_determinant t : ℚ) • t := integer_matrix_height_bounds.adjugate_smul_identity t

namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3 integer_matrix_height_bounds
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem degree_bot_eq_zero_height_and_prime_bounds_2 : d.deg (⊥ : A.M.Sub ι) = 0 := integer_matrix_height_bounds.degree_bot_eq_zero_height_and_prime_bounds_2 d
theorem degree_top_eq_zero_height_and_prime_bounds_2 : d.deg (⊤ : A.M.Sub ι) = 0 := integer_matrix_height_bounds.degree_top_eq_zero_height_and_prime_bounds_2 d
theorem degree_union_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) : d.deg (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, d.deg (U j) :=
  integer_matrix_height_bounds.degree_union_sum d h
theorem degree_subprod_eq_sum {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.sub_module_closure_inductive (S j)) :
    d.deg (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := integer_matrix_height_bounds.degree_subprod_eq_sum d J S h

private theorem denominator_rat_ne_zero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (product_of_denominators_entropy_decomposition_determinant t : ℚ) ≠ 0 := by
  exact_mod_cast (integer_matrix_height_bounds.adjugate_entry_nonneg t).ne'
private theorem denominator_int_ne_zero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (product_of_denominators_entropy_decomposition_determinant t : ℤ) ≠ 0 := by
  exact_mod_cast (integer_matrix_height_bounds.adjugate_entry_nonneg t).ne'

private theorem denominator_mul_matrix_product {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : matrix_map_int_to_ring ℚ (clear_denominators_matrix s * clear_denominators_matrix t) = ((product_of_denominators_entropy_decomposition_determinant s * product_of_denominators_entropy_decomposition_determinant t : ℤ) : ℚ) • (s * t) := by
  rw [integer_matrix_height_bounds.map_mul_matrix_submodule_elimination_and_entropy, integer_matrix_height_bounds.adjugate_smul_identity, integer_matrix_height_bounds.adjugate_smul_identity, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem height_scaling_integer_matrix (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : matrix_map_int_to_ring ℚ t' = (q : ℚ) • t) :
    d.entropy_adjusted_by_matrix S t = d.lub_value S t' - finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • clear_denominators_matrix t = (product_of_denominators_entropy_decomposition_determinant t : ℤ) • t' := integer_matrix_height_bounds.map_int_matrix_injective_integer_matrix_height_bounds_3 <| by
    rw [integer_matrix_height_bounds.map_int_matrix_smul_integer_matrix_height_bounds_3, integer_matrix_height_bounds.map_int_matrix_smul_integer_matrix_height_bounds_3, integer_matrix_height_bounds.adjugate_smul_identity, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.lub_value S) key
  rw [integer_matrix_height_bounds.degree_scalar_mul_add_log d hS hq, integer_matrix_height_bounds.degree_scalar_mul_add_log d hS (denominator_int_ne_zero t), integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t),
    integer_matrix_height_bounds.val_eq_under_mutual_morphism (by exact_mod_cast hq) h] at v
  rw [show Real.log |((product_of_denominators_entropy_decomposition_determinant t : ℤ) : ℝ)| = Real.log (product_of_denominators_entropy_decomposition_determinant t) by simp] at v
  unfold entropy_adjusted_by_matrix
  linarith
theorem height_coe_integer_matrix (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) : d.entropy_adjusted_by_matrix S (matrix_map_int_to_ring ℚ t) = d.lub_value S t := by
  rw [d.height_scaling_integer_matrix hS one_ne_zero (t' := t) (by simp)]
  simp
theorem height_scalar_mult_height_and_prime_bounds (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.entropy_adjusted_by_matrix S (q • t) = d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := integer_matrix_height_bounds.exists_int_matrix_clear_denominators t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : matrix_map_int_to_ring ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [integer_matrix_height_bounds.map_int_matrix_smul_integer_matrix_height_bounds_3, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.height_scaling_integer_matrix hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.height_scaling_integer_matrix hS hr hu, integer_matrix_height_bounds.degree_scalar_mul_add_log d hS hn,
    integer_matrix_height_bounds.val_eq_under_mutual_morphism (by exact_mod_cast hr) hu, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem height_identity_matrix_zero [DecidableEq ι] (hS : A.sub_module_closure_inductive S) : d.entropy_adjusted_by_matrix S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← integer_matrix_height_bounds.map_matrix_one_is_one, d.height_coe_integer_matrix hS, integer_matrix_height_bounds.degree_right_inverse_formula d (s := 1) (Matrix.one_mul _)]
  simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, integer_matrix_height_bounds.map_matrix_one_is_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, sub_self]
theorem height_trivial_submodule_zero (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.entropy_adjusted_by_matrix S t = 0 := by
  unfold entropy_adjusted_by_matrix
  rw [h, finite_strict_complete_distance.rank_bot_zero, integer_matrix_height_bounds.degree_trivial_column_space d (by rw [integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t)]; exact h)]; simp
theorem height_congruent_mod_submodule (hS : A.sub_module_closure_inductive S) {t t' : Matrix κ ι ℚ} (h : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t - t') ⊥) :
    d.entropy_adjusted_by_matrix S t = d.entropy_adjusted_by_matrix S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := integer_matrix_height_bounds.exists_common_denominator_two_matrices t t'
  rw [d.height_scaling_integer_matrix hS hq hu, d.height_scaling_integer_matrix hS hq hu', integer_matrix_height_bounds.map_congr_on_fg h, integer_matrix_height_bounds.strong_word_scaling_relation d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_smul_eq_comap (Ne.isUnit (by exact_mod_cast hq))]
theorem height_block_diagonal_additive_height_and_prime_bounds {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (Matrix.fromBlocks t 0 0 t') = d.entropy_adjusted_by_matrix S t + d.entropy_adjusted_by_matrix S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := integer_matrix_height_bounds.exists_common_denominator_two_matrices t t'
  have hb : matrix_map_int_to_ring ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [integer_matrix_height_bounds.map_from_blocks, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.height_scaling_integer_matrix (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type hS hS') hq hb, d.height_scaling_integer_matrix hS hq hu, d.height_scaling_integer_matrix hS' hq hu',
    integer_matrix_height_bounds.degree_block_diagonal_additive_integer_matrix_height_bounds_3 d hS hS', matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromBlocks_eq_prod, finite_strict_complete_distance.rank_direct_sum_additive]
  ring
theorem index_relabeling_invariance_height_and_prime_bounds {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.sub_module_closure_inductive S)
    (t : Matrix κ ι ℚ) : d.entropy_adjusted_by_matrix (equiv_index e S) (t.submatrix f.symm e.symm) = d.entropy_adjusted_by_matrix S t := by
  obtain ⟨q, u, hq, hu⟩ := integer_matrix_height_bounds.exists_int_matrix_clear_denominators t
  have hp : matrix_map_int_to_ring ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.height_scaling_integer_matrix (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hS) hq hp, d.height_scaling_integer_matrix hS hq hu, integer_matrix_height_bounds.degree_submatrix_reindexing_invariance d e f hS, integer_matrix_height_bounds.equiv_map_submatrix_commute,
    integer_matrix_height_bounds.val_invariant_under_reindexing]
theorem group_action_invariance_height_and_prime_bounds (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix ((A.act.hom g).app ι S) t = d.entropy_adjusted_by_matrix S t := by
  have h2 := integer_matrix_height_bounds.degree_group_action_invariance d g hS ((2 : ℤ) • clear_denominators_matrix t)
  rw [integer_matrix_height_bounds.degree_scalar_mul_add_log d (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_group_action g hS) two_ne_zero, integer_matrix_height_bounds.degree_scalar_mul_add_log d hS two_ne_zero, integer_matrix_height_bounds.degree_group_action_invariance d g hS,
    integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t), integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold entropy_adjusted_by_matrix
  rw [integer_matrix_height_bounds.degree_group_action_invariance d g hS, e]
theorem left_multiplication_log_det_shift [DecidableEq κ] (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.entropy_adjusted_by_matrix S (p * t) = d.entropy_adjusted_by_matrix S t + Real.log |(p.det : ℝ)| := by
  have hc := denominator_mul_matrix_product p t
  have det_bound_divisibility : ((clear_denominators_matrix p).det : ℚ) = (product_of_denominators_entropy_decomposition_determinant p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (integer_matrix_height_bounds.adjugate_smul_identity p)
  have hP : (clear_denominators_matrix p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at det_bound_divisibility
    exact (mul_ne_zero (pow_ne_zero _ (denominator_rat_ne_zero p)) hp) det_bound_divisibility.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ht]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_map_eq_top (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.height_scaling_integer_matrix hS (mul_ne_zero (denominator_int_ne_zero p) (denominator_int_ne_zero t)) hc,
    integer_matrix_height_bounds.degree_matrix_mul_add_log_det d hS (by rw [integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t)]; exact ht) hP,
    d.height_scaling_integer_matrix hS (denominator_int_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t), htop, ht, finite_strict_complete_distance.rank_top_formula, A.mass, ← Rat.cast_intCast, det_bound_divisibility]
  have h_k_exists_2 : (product_of_denominators_entropy_decomposition_determinant p : ℝ) ≠ 0 := by exact_mod_cast denominator_rat_ne_zero p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul h_k_exists_2 (by exact_mod_cast denominator_rat_ne_zero t),
    Real.log_mul (pow_ne_zero _ h_k_exists_2) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem matrix_product_height_identity (hS : A.sub_module_closure_inductive S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix S (s * t) + d.entropy_adjusted_by_matrix (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (s * t) ⊥) t = d.entropy_adjusted_by_matrix S t + d.entropy_adjusted_by_matrix (S.map t : A.M.Sub κ) s := by
  have hc := denominator_mul_matrix_product s t
  have h_one_le_pow_7 := mul_ne_zero (denominator_int_ne_zero s) (denominator_int_ne_zero t)
  have v := integer_matrix_height_bounds.degree_product_identity d hS (clear_denominators_matrix s) (clear_denominators_matrix t)
  rw [integer_matrix_height_bounds.integer_matrix_inf_eq_scaled_rational (by exact_mod_cast h_one_le_pow_7) hc S, integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t)] at v
  rw [d.height_scaling_integer_matrix hS h_one_le_pow_7 hc, d.height_scaling_integer_matrix (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet hS (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good)) (denominator_int_ne_zero t)
    (integer_matrix_height_bounds.adjugate_smul_identity t), d.height_scaling_integer_matrix hS (denominator_int_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t),
    d.height_scaling_integer_matrix (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hS) (denominator_int_ne_zero s) (integer_matrix_height_bounds.adjugate_smul_identity s)]
  have hl := finite_strict_complete_distance.rank_map_decomposition s (S.map t : A.M.Sub κ)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose] at hl
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast denominator_rat_ne_zero s) (by exact_mod_cast denominator_rat_ne_zero t)]
  linear_combination v + Real.log (product_of_denominators_entropy_decomposition_determinant t) * hl
theorem column_concatenation_height_formula [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (Matrix.fromCols t t') = d.entropy_adjusted_by_matrix S t -
      d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := integer_matrix_height_bounds.exists_common_denominator_two_matrices t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : matrix_map_int_to_ring ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [integer_matrix_height_bounds.map_from_cols, hu, hu']
    ext i j
    cases j <;> simp
  have alg_map_in_oval := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type hS hS'
  have v := integer_matrix_height_bounds.degree_column_concatenation_formula d hS hS' (t := u) (t' := u')
    (by rw [integer_matrix_height_bounds.val_eq_under_mutual_morphism hq' hu, integer_matrix_height_bounds.val_eq_under_mutual_morphism hq' hu']; exact h)
  rw [integer_matrix_height_bounds.integer_matrix_inf_eq_scaled_rational hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = matrix_map_int_to_ring ℚ (Matrix.fromCols 0 1) by
      rw [integer_matrix_height_bounds.map_from_cols, integer_matrix_height_bounds.map_int_matrix_zero, integer_matrix_height_bounds.map_matrix_one_is_one],
    d.height_coe_integer_matrix (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet alg_map_in_oval (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good)), d.height_scaling_integer_matrix alg_map_in_oval hq hc,
    d.height_scaling_integer_matrix hS hq hu, v, matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, sup_eq_left.2 h]
  ring

theorem height_upper_bound_height_and_prime_bounds (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : matrix_bounded_by_entropy_decomposition_determinant t N) :
    d.entropy_adjusted_by_matrix S t ≤ finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S.map t) * Real.log N + 2 * entropy_bound_m (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.height_trivial_submodule_zero hS h0, h0, finite_strict_complete_distance.rank_bot_zero, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (nonneg_entropy_decomposition_determinant_5 _)
  have hD : (0 : ℝ) < product_of_denominators_entropy_decomposition_determinant t := by exact_mod_cast integer_matrix_height_bounds.adjugate_entry_nonneg t
  have h_p_divides : ∀ k i, ((clear_denominators_matrix t k i).natAbs : ℝ) ≤ product_of_denominators_entropy_decomposition_determinant t * N := fun k i => by
    have e : ((clear_denominators_matrix t k i : ℚ) : ℝ) = (product_of_denominators_entropy_decomposition_determinant t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (integer_matrix_height_bounds.adjugate_smul_identity t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(product_of_denominators_entropy_decomposition_determinant t : ℝ) * N⌋₊ ≠ 0 := fun zero_character_bounded_denominator => h0 <| by
    have hz : clear_denominators_matrix t = 0 := by ext k i; simpa [zero_character_bounded_denominator] using Nat.le_floor (h_p_divides k i)
    have := integer_matrix_height_bounds.adjugate_smul_identity t
    rw [hz, integer_matrix_height_bounds.map_int_matrix_zero] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (denominator_rat_ne_zero t)]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot S
  have hle := integer_matrix_height_bounds.log_tendsto_lower_bound d hS hq (t := clear_denominators_matrix t) fun k i => Nat.le_floor (h_p_divides k i)
  rw [integer_matrix_height_bounds.val_eq_under_mutual_morphism (denominator_rat_ne_zero t) (integer_matrix_height_bounds.adjugate_smul_identity t)] at hle
  have nonvanishing_log_representation : Real.log ⌊(product_of_denominators_entropy_decomposition_determinant t : ℝ) * N⌋₊ ≤ Real.log (product_of_denominators_entropy_decomposition_determinant t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold entropy_adjusted_by_matrix
  nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := A.M) (S.map t : A.M.Sub κ))]
theorem sup_subspace_bound (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.delta_i (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (add_bounded_sub_properties S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ S S' := by simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.eq_identity_cols]
  linarith [integer_matrix_height_bounds.sup_subspace_bound d hS hS']

private theorem height_lower_bound_from_inverse [DecidableEq ι] (hS : A.sub_module_closure_inductive S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : matrix_bounded_by_entropy_decomposition_determinant t (|(c : ℝ)| ^ e)) :
    finite_strict_complete_distance.is_pow_of_succ S * Real.log |(c : ℝ)| - 2 * entropy_bound_m (Fintype.card κ + Fintype.card ι) ≤ d.entropy_adjusted_by_matrix S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.matrix_product_height_identity hS t l
  rw [h, d.height_scalar_mult_height_and_prime_bounds hS _ hce, d.height_identity_matrix_zero hS, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_smul_eq_comap (Ne.isUnit hce),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, inf_bot_eq, d.height_trivial_submodule_zero matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.height_upper_bound_height_and_prime_bounds (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (Ne.isUnit hce), matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem matrix_entry_abs_bound {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem ht_equals_log_abs {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem approx_le_div {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    finite_strict_complete_distance.is_pow_of_succ S * ht p - 2 * entropy_bound_m (2 * e + 1) ≤ d.entropy_adjusted_by_matrix S (matrix_step_filtration_foundations.bidiagonal_matrix (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.height_lower_bound_from_inverse hS (l := matrix_step_filtration_foundations.bidiagonal_matrix (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • matrix_step_filtration_foundations.sylvester_upper_matrix (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, matrix_step_filtration_foundations.companion_matrix_identity_alpha, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, matrix_step_filtration_foundations.sylvester_upper_matrix, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact matrix_entry_abs_bound (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← ht_equals_log_abs h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.height_lower_bound_from_inverse hS (l := matrix_step_filtration_foundations.bidiagonal_matrix (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • matrix_step_filtration_foundations.sylvester_lower_matrix (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, matrix_step_filtration_foundations.companion_matrix_identity_beta, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, matrix_step_filtration_foundations.sylvester_lower_matrix, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact matrix_entry_abs_bound (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← ht_equals_log_abs h (Or.inr ⟨rfl, rfl⟩)] at key

end entropy_structure
end entropy_decomposition_determinant
