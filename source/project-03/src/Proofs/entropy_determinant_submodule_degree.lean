module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_lattice_preservation
import Proofs.matrix_determinant_degree_bound
import Proofs.sylvester_matrix_invertibility

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem nonneg_entropy_decomposition_determinant_3 (m : ℕ) : 0 ≤ entropy_bound_m m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem scaled_c0_times_lambda_sq_is_monotone : Monotone entropy_bound_m := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [entropy_bound_m] using nonneg_entropy_decomposition_determinant_3 n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
theorem denom_positive {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < product_of_denominators_entropy_decomposition_determinant t := integer_matrix_height_bounds.denom_positive t
theorem scale_by_denominator {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    matrix_map_int_to_ring ℚ (clear_denominators_matrix t) = (product_of_denominators_entropy_decomposition_determinant t : ℚ) • t := integer_matrix_height_bounds.scale_by_denominator t

namespace entropy_structure
open adelic_structure integer_matrix_height_bounds
variable {A : adelic_structure} (d : entropy_structure A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem degree_bot_eq_zero_height_and_prime_bounds_2 : d.deg (⊥ : A.M.Sub ι) = 0 := integer_matrix_height_bounds.degree_bot_eq_zero_height_and_prime_bounds_2 d
theorem degree_top_eq_zero_height_and_prime_bounds_2 : d.deg (⊤ : A.M.Sub ι) = 0 := integer_matrix_height_bounds.degree_top_eq_zero_height_and_prime_bounds_2 d
theorem degree_prod_eq_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) : d.deg (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, d.deg (U j) :=
  integer_matrix_height_bounds.degree_prod_eq_sum d h
theorem degree_subprod_eq_sum {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.sub_module_closure_inductive (S j)) :
    d.deg (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := integer_matrix_height_bounds.degree_subprod_eq_sum d J S h

theorem degree_scaling_log_correction (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : matrix_map_int_to_ring ℚ t' = (q : ℚ) • t) :
    d.entropy_adjusted_by_matrix S t = d.atom_2 S t' - finite_strict_complete_distance.log_cubed_bound (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (product_of_denominators_entropy_decomposition_determinant t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (denom_positive t).ne'
  have common : (product_of_denominators_entropy_decomposition_determinant t : ℤ) • t' = q • clear_denominators_matrix t := map_int_matrix_injective_integer_matrix_height_bounds_2 <| by
    rw [map_int_matrix_smul_integer_matrix_height_bounds_2, map_int_matrix_smul_integer_matrix_height_bounds_2, h, scale_by_denominator, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := degree_scalar_mult d hS hd t'
  rw [common, degree_scalar_mult d hS hq, valuation_antisymmetric (Int.cast_ne_zero.2 hq) h,
    valuation_antisymmetric (Nat.cast_ne_zero.2 (denom_positive t).ne') (scale_by_denominator t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [entropy_adjusted_by_matrix]
  linarith
theorem degree_coe_int_eq (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) : d.entropy_adjusted_by_matrix S (matrix_map_int_to_ring ℚ t) = d.atom_2 S t := by
  simpa using d.degree_scaling_log_correction hS (t := matrix_map_int_to_ring ℚ t) (t' := t) one_ne_zero (by simp)
theorem degree_rational_scaling (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.entropy_adjusted_by_matrix S (q • t) = d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.log_cubed_bound (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := norm_le_one_clears_denominator t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : matrix_map_int_to_ring ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [map_int_matrix_smul_integer_matrix_height_bounds_2, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have nonvanishing_log_representation : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.degree_scaling_log_correction hS (mul_ne_zero ha hd) hu', d.degree_scaling_log_correction hS ha hu, degree_scalar_mult d hS hn,
    matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq hq.isUnit, valuation_antisymmetric (Int.cast_ne_zero.2 ha) hu, nonvanishing_log_representation, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem d_of_identity_eq_zero [DecidableEq ι] (hS : A.sub_module_closure_inductive S) : d.entropy_adjusted_by_matrix S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← int_matrix_map_one_gaussian_theta_transformations, d.degree_coe_int_eq hS, degree_of_right_inverse d (one_mul 1), adelic_structure.mapped_sub, int_matrix_map_one_gaussian_theta_transformations, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, sub_self]
theorem d_of_trivial_map_eq_zero (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.entropy_adjusted_by_matrix S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := norm_le_one_clears_denominator t
  rw [d.degree_scaling_log_correction hS hq hu, degree_trivial_rank d ((valuation_antisymmetric (Int.cast_ne_zero.2 hq) hu S).trans h), h, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, zero_mul,
    sub_zero]
theorem d_congruence_mod_kernel (hS : A.sub_module_closure_inductive S) {t t' : Matrix κ ι ℚ} (h : S ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t - t') ⊥) :
    d.entropy_adjusted_by_matrix S t = d.entropy_adjusted_by_matrix S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_integer_scaling_of_rational_matrices t t'
  have h' : S ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ u - matrix_map_int_to_ring ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.degree_scaling_log_correction hS hq hu, d.degree_scaling_log_correction hS hq hu', eval_weight_scaling d h', map_congr_on_submodule h]
theorem d_block_diagonal_additive {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (Matrix.fromBlocks t 0 0 t') = d.entropy_adjusted_by_matrix S t + d.entropy_adjusted_by_matrix S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_integer_scaling_of_rational_matrices t t'
  have h : matrix_map_int_to_ring ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [map_int_matrix_from_blocks_integer_matrix_height_bounds_2, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.degree_scaling_log_correction (vanishing_product hS hS') hq h, d.degree_scaling_log_correction hS hq hu, d.degree_scaling_log_correction hS' hq hu', degree_block_diagonal_additive_integer_matrix_height_bounds_2 d hS hS',
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromBlocks, finite_strict_complete_distance.entropy_of_sum_add]
  ring
theorem d_invariant_under_equiv {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.sub_module_closure_inductive S)
    (t : Matrix κ ι ℚ) : d.entropy_adjusted_by_matrix (bounded_equiv e S) (t.submatrix f.symm e.symm) = d.entropy_adjusted_by_matrix S t := by
  obtain ⟨q, u, hq, hu⟩ := norm_le_one_clears_denominator t
  have h : matrix_map_int_to_ring ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.degree_scaling_log_correction (vanishing_map_forward _ hS) hq h, d.degree_scaling_log_correction hS hq hu, invariant_under_index_equiv d e f hS, map_submatrix_commute, degree_invariant_under_equiv]
theorem d_invariant_under_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix ((A.act.hom g).app ι S) t = d.entropy_adjusted_by_matrix S t := by
  rw [entropy_adjusted_by_matrix, entropy_adjusted_by_matrix, invariant_under_group_action_integer_matrix_height_bounds d g hS, ← (A.act.hom g).graded_component_homomorphism_compat, A.log_bound_invariant]
theorem d_transform_by_invertible_matrix [DecidableEq κ] (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.entropy_adjusted_by_matrix S (p * t) = d.entropy_adjusted_by_matrix S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, boolean_component_weight⟩ := exists_integer_scaling_of_rational_matrices t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matrix_map_int_to_ring ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [int_matrix_map_mul_gaussian_theta_transformations, hu, boolean_component_weight, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have det_bound_divisibility : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← matrix_map_int_to_ring, boolean_component_weight, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (det_bound_divisibility ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) det_bound_divisibility
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ht]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_eq_top (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.degree_scaling_log_correction hS (mul_ne_zero hq hq) h, d.degree_scaling_log_correction hS hq hu,
    d_adds_log_det_of_invertible d hS ((valuation_antisymmetric (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, finite_strict_complete_distance.val_top_formula, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem d_product_formula (hS : A.sub_module_closure_inductive S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix S (s * t) + d.entropy_adjusted_by_matrix (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (s * t) ⊥) t = d.entropy_adjusted_by_matrix S t + d.entropy_adjusted_by_matrix (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, boolean_component_weight⟩ := exists_integer_scaling_of_rational_matrices t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matrix_map_int_to_ring ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [int_matrix_map_mul_gaussian_theta_transformations, hu, boolean_component_weight, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := d_matrix_product_exchange d hS v u
  rw [submodule_eq_span_monomial_top (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, valuation_antisymmetric hq' hu] at hmul
  have hlg := finite_strict_complete_distance.entropy_map_add_comap s (S.map t : A.M.Sub κ)
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map] at hlg
  rw [d.degree_scaling_log_correction hS (mul_ne_zero hq hq) h, d.degree_scaling_log_correction hS hq hu, d.degree_scaling_log_correction (vanishing_map_forward t hS) hq boolean_component_weight,
    d.degree_scaling_log_correction (vanishing_inter hS (vanishing_map_backward _ bot_vanishing)) hq hu, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem d_column_concatenation_formula [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (Matrix.fromCols t t') = d.entropy_adjusted_by_matrix S t -
      d.entropy_adjusted_by_matrix (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_integer_scaling_of_rational_matrices t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := vanishing_product hS hS'
  have hcols : matrix_map_int_to_ring ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [map_int_matrix_from_cols_integer_matrix_height_bounds_2, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.degree_scaling_log_correction hX hq hcols, d.degree_scaling_log_correction hS hq hu, d_column_concatenation d hS hS' (by rwa [valuation_antisymmetric hq' hu, valuation_antisymmetric hq' hu']),
    submodule_eq_span_monomial_top hq' hcols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, sup_eq_left.2 h, ← map_int_matrix_zero, ← int_matrix_map_one_gaussian_theta_transformations, ← map_int_matrix_from_cols_integer_matrix_height_bounds_2,
    d.degree_coe_int_eq (vanishing_inter hX (vanishing_map_backward _ bot_vanishing))]
  ring

theorem d_upper_bound (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : matrix_bounded_by_entropy_decomposition_determinant t N) :
    d.entropy_adjusted_by_matrix S t ≤ finite_strict_complete_distance.log_cubed_bound (M := A.M) (S.map t) * Real.log N + 2 * entropy_bound_m (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := norm_le_one_clears_denominator t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ matrix_max_abs_entry u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : matrix_max_abs_entry u = 0
  · have h_u0_le_u : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← valuation_antisymmetric hq' hu, h_u0_le_u, adelic_structure.mapped_sub, map_int_matrix_zero, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero]
    rw [d.d_of_trivial_map_eq_zero hS hbot, hbot, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (nonneg_entropy_decomposition_determinant_3 _)
  have pos_power_term : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (matrix_max_abs_entry u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) pos_power_term.le
  have nonvanishing_log_representation := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul pos_power_term.ne' hN.ne'] at nonvanishing_log_representation
  have hK := lower_bound_on_limit d hS h₀ entry
  rw [valuation_antisymmetric hq' hu] at hK
  have := mul_le_mul_of_nonneg_left nonvanishing_log_representation (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := A.M) (S.map t))
  rw [d.degree_scaling_log_correction hS hq hu]
  linarith
theorem deg_submodular_inequality (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [adic_val_eq_smith_invariant_identity]
  exact integer_matrix_height_bounds.deg_submodular_inequality d hS hS'
private theorem d_lower_bound_via_inverse [DecidableEq ι] (hS : A.sub_module_closure_inductive S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : matrix_bounded_by_entropy_decomposition_determinant t (|(c : ℝ)| ^ e)) :
    finite_strict_complete_distance.log_cubed_bound S * Real.log |(c : ℝ)| - 2 * entropy_bound_m (Fintype.card κ + Fintype.card ι) ≤ d.entropy_adjusted_by_matrix S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.d_product_formula hS t l
  rw [h, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq hu, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, inf_bot_eq, d.d_of_trivial_map_eq_zero bot_vanishing (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 l),
    d.degree_rational_scaling hS _ (pow_ne_zero _ hc), d.d_of_identity_eq_zero hS, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.d_upper_bound (vanishing_map_forward l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, h, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq hu, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem abs_n_le_abs_component_plus_one {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem div_le_of_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    finite_strict_complete_distance.log_cubed_bound S * ht p - 2 * entropy_bound_m (2 * e + 1) ≤ d.entropy_adjusted_by_matrix S (matrix_step_filtration_foundations.bidiagonal_matrix (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty S ⊥, d.d_of_trivial_map_eq_zero bot_vanishing (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 _), finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (nonneg_entropy_decomposition_determinant_3 _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine d_lower_bound_via_inverse d hS (Int.cast_ne_zero.2 h₂) (matrix_step_filtration_foundations.upper_sylvester_times_sylvester_eq_alpha_pow _ _ _) fun j m => ?_
    rw [matrix_step_filtration_foundations.sylvester_upper_matrix]
    split_ifs with hjm
    · exact abs_n_le_abs_component_plus_one hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine d_lower_bound_via_inverse d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (matrix_step_filtration_foundations.lower_sylvester_times_sylvester_eq_beta_pow _ _ _) fun j m => ?_
    rw [matrix_step_filtration_foundations.sylvester_lower_matrix]
    split_ifs with hjm
    · exact abs_n_le_abs_component_plus_one hle (by omega)
    · simp

end entropy_structure
end entropy_decomposition_determinant
