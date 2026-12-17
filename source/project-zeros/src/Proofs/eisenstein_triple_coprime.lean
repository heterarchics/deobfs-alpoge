module

public import Proofs.elliptic_height_prime_bounds
public import Proofs.truncated_binomial_matrix
public import Proofs.eisenstein_lattice_prime_factors

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_3 Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem exists_matrix_with_log_bound {k : ℕ} (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (fin : ∀ v, A.finite_step_range_condition (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (diagonal_product : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : bounded_matrix_family A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (parameterized_level_map v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, matrix_map_int_to_ring ℚ (parameterized_level_map v) 0 j = E.g v 0 j := fun v j => by
    rw [diagonal_product v]; fin_cases j <;> rfl
  have det_bound_divisibility : ∀ v, (matrix_map_int_to_ring ℚ (parameterized_level_map v)).det ≠ 0 := fun v => by
    rw [matrix_map_int_to_ring, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => matrix_map_int_to_ring ℚ (parameterized_level_map v), det_bound_divisibility, fun v w hvw => by simpa only [row] using E.reduced_matrix_construction hvw,
    E.z, E.R, E.int⟩, parameterized_level_map, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => matrix_max_abs_entry (parameterized_level_map v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [bounded_matrix_family.u, parameterized_level_map]⟩

structure four_distinct_indices (a b c : ℕ) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4) (R₀ R₁ : ℕ) (ν : geometric_data A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  bridge_backward_map : Nat.Coprime a b
  term_zrpoyv : 1 ≤ R₀
  h_one_le_r_2 : 1 ≤ R₁
  fin : ∀ v, A.finite_step_range_condition (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  diagonal_product : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace four_distinct_indices
variable {a b c : ℕ} {E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4} {R₀ R₁ : ℕ} {ν : geometric_data A} (h : four_distinct_indices a b c E R₀ R₁ ν)
include h

theorem total_rank_sum : E.total_rank_sum = 3 * R₀ + R₁ := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, h.range, Fin.sum_univ_four]; omega

theorem a_is_nonzero : a ≠ 0 := by have := h.a_pos; omega

theorem b_is_nonzero : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem c_is_nonzero : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem a_coprime_to_c : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.bridge_backward_map

theorem b_c_coprime_rank_three_eisenstein_bound : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.bridge_backward_map.symm

theorem z3_satisfies_R1 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v.castSucc) R₀ := by
  have boolean_component_weight := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using boolean_component_weight

theorem divisor_disjoint_from_supp {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_u0_le_u : u ≠ 0) :
    Disjoint (prime_factors_finset_eisenstein_lattice_construction u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((prime_divides_iff h_u0_le_u).1 hℓ).trans hu)

theorem E_property_at_1_neg1 : E.twisted_all_steps_in_complement (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_is_nonzero
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, congrFun h.diagonal_product v]
  fin_cases v <;> simp; linarith

theorem gen_set_at_j (d : entropy_structure A) {C : ℝ} (hC : d.main_inequality_property_height_and_prime_bounds C) :
    d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) +
        Real.log c * ((E.total_rank_sum + ∑ v, (E.z v).step_mean) * (R₁ - (E.z 3).step_mean)) ≤
      -d.corrected_integral_def ν (E.support_pair (1, -1)) + Real.log c * norm_from_origin (E.z 3).is_rat_of * norm_from_origin (E.support_pair (1, -1)).is_rat_of +
        Real.log 2 * (R₁ * E.total_rank_sum) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_is_nonzero
  have hu0 : a + c ≠ 0 := by have := h.c_is_nonzero; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    exists_matrix_with_log_bound E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.a_coprime_to_c.symm).neg_right])
    (fun v => by rw [congrFun h.diagonal_product v]; fin_cases v <;> simp)
  have hoff := h.E_property_at_1_neg1
  obtain ⟨h_y_bound_2, last_component_7⟩ := preserved_properties_under_equal_data (D' := E'.tomatrix_step_function_data_structure) hg hz hR hoff
  have h_grh_height := congruence_eisenstein_lattice_construction (D' := E'.tomatrix_step_function_data_structure) hg hz hR (2 * E.total_rank_sum)
  have h_matrix_eq : E'.total_rank_sum = E.total_rank_sum := by simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR]
  have hq : int_pair_to_rat_pair (1, -1) = (1, -1) := by simp [int_pair_to_rat_pair]
  have h_approx_bound_24 : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, prime_factors_finset_eisenstein_lattice_construction (a + c)]
  have h_lift_preserves_pair : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.divisor_disjoint_from_supp (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact h_y_bound_2) h_lift_preserves_pair hdisj).1
  rw [hq, last_component_7, h_matrix_eq, h_grh_height, hz, hR, h_approx_bound_24, zero_mul, add_zero] at key
  set y := E.support_pair ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have valuation_compat_expansion : E.R 3 = R₁ := by rw [h.range]; rfl
  have log_nonneg_6 : ∀ u, weighted_prime_log_sum_height_and_prime_bounds ∅ u = 0 := fun _ => Finset.sum_empty
  have prime_log_sum_eq : weighted_prime_log_sum_height_and_prime_bounds (prime_factors_finset_eisenstein_lattice_construction (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [weighted_prime_log_sum_height_and_prime_bounds, ← log_prime_factorization hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, prime_log_sum_eq, valuation_compat_expansion, log_nonneg_6, Finset.sum_empty,
    mul_zero, zero_add, ← integral_sum_formula hu0] at key
  have h_decomp : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y E.total_rank_sum := by rw [hy, ← E.step_id_on_valid hoff]; exact E.bound_at_infinity hoff.1
  have h_step_mean_eq_sum : y.step_mean = ∑ v, (E.z v).step_mean := by
    rw [hy, ← E.step_id_on_valid hoff]; exact E.equals_sum hoff.1
  have hP : 0 ≤ ((E.total_rank_sum : ℝ) + y.step_mean) * ((R₁ : ℝ) - (E.z 3).step_mean) :=
    mul_nonneg (by linarith [(abs_le.1 (absolute_value_leq_norm h_decomp)).1])
      (by linarith [(abs_le.1 (absolute_value_leq_norm h.z3_satisfies_R1)).2])
  have hG := (abs_le.1 (global_pairing_log_bound (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ norm_from_origin (E.z 3).is_rat_of * norm_from_origin y.is_rat_of := mul_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
  have complexification_tensor_lift : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← h_step_mean_eq_sum]
  linarith [mul_le_mul_of_nonneg_right complexification_tensor_lift hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (le_R h.z3_satisfies_R1) (le_R h_decomp) (norm_nonneg_normed_cone_structure_3 _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end four_distinct_indices
end eisenstein_lattice_construction
end entropy_decomposition_determinant
