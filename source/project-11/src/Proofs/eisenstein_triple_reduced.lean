module

public import Proofs.height_prime_bounds
public import Proofs.truncated_binomial_matrix
public import Proofs.prime_factor_eisenstein

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open normed_smul_metric_space adelic_structure Matrix
variable {A : adelic_structure}

theorem exists_reduced_eisenstein_lattice {k : ℕ} (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (fin : ∀ v, A.finite_step_range_condition (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (prodLift_x : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : bounded_matrix_family A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let degree_shifted_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (degree_shifted_map v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, matrix_map_int_to_ring ℚ (degree_shifted_map v) 0 = E.g v 0 := fun v => by
    rw [prodLift_x]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => matrix_map_int_to_ring ℚ (degree_shifted_map v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, degree_shifted_map, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => matrix_max_abs_entry (degree_shifted_map v), fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (degree_shifted_map v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [matrix_map_int_to_ring, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.reduced_matrix_construction h

structure four_distinct_indices (a b c : ℕ) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4) (R₀ R₁ : ℕ) (ν : geometric_data A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  frobenius_composition : Nat.Coprime a b
  term_xquooc : 1 ≤ R₀
  h_one_le_r : 1 ≤ R₁
  fin : ∀ v, A.finite_step_range_condition (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  prodLift_x : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace four_distinct_indices
variable {a b c : ℕ} {E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4} {R₀ R₁ : ℕ} {ν : geometric_data A} (h : four_distinct_indices a b c E R₀ R₁ ν)
include h

theorem total_rank_sum : E.total_rank_sum = 3 * R₀ + R₁ := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, h.range, Fin.sum_univ_four]
  ring
theorem parameter_a_is_nonzero : a ≠ 0 := by have := h.a_pos; omega
theorem parameter_b_is_nonzero : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem parameter_c_is_nonzero : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem a_and_c_are_coprime : Nat.Coprime a c := by rw [← h.add]; simpa using h.frobenius_composition
theorem b_and_c_are_coprime : Nat.Coprime b c := by rw [← h.add]; simpa using h.frobenius_composition.symm
theorem z3_satisfies_property_R1 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem disjoint_divisor_support {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_u0_le_u : u ≠ 0) : Disjoint (prime_count_in_range u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((mem_prime_factors_iff_dvd h_u0_le_u).1 h₁).trans hu)

theorem E_satisfies_property_at_1_neg1 : E.twisted_all_steps_in_complement (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, congrFun h.prodLift_x v]
  fin_cases v <;> simp [this]

theorem gen_set_at_j (d : entropy_structure A) {C : ℝ} (hC : d.main_inequality_property_height_and_prime_bounds C) :
    d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) + Real.log c * ((E.total_rank_sum + ∑ v, (E.z v).step_mean) * (R₁ - (E.z 3).step_mean)) ≤
      -d.deficiency_minus_weighted_log ν (E.support_pair (1, -1)) + Real.log c * norm_from_origin (E.z 3).shift_by_neg_mean * norm_from_origin (E.support_pair (1, -1)).shift_by_neg_mean +
        Real.log 2 * (R₁ * E.total_rank_sum) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := exists_reduced_eisenstein_lattice E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.a_and_c_are_coprime.symm).neg_right])
    (fun v => by rw [congrFun h.prodLift_x v]; fin_cases v <;> simp)
  have pt : int_pair_to_rat_pair (1, -1) = (1, -1) := by simp [int_pair_to_rat_pair]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := decomposition_membership_preserved hg hz hR h.E_satisfies_property_at_1_neg1
  have total_rank_sum : E'.total_rank_sum = E.total_rank_sum := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then prime_count_in_range (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases boolean_component_weight : v = 3 <;> simp [boolean_component_weight, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.disjoint_divisor_support (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : weighted_prime_log_sum_height_and_prime_bounds (prime_count_in_range (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [weighted_prime_log_sum_height_and_prime_bounds, ← log_factorization_identity_eisenstein_lattice_construction hac, mul_comm]
  have empty_sum_zero : ∀ u, weighted_prime_log_sum_height_and_prime_bounds ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, total_rank_sum, decomposition_eval_congr hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    empty_sum_zero, ht₀, ← multiplicative_function_euler_product hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.E_satisfies_property_at_1_neg1.1
  have approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.support_pair (1, -1)) E.total_rank_sum := E.step_identity_on_valid_points h.E_satisfies_property_at_1_neg1 ▸ E.stepped_point_is_nonzero hp
  have mean : (E.support_pair (1, -1)).step_mean = ∑ v, (E.z v).step_mean := E.step_identity_on_valid_points h.E_satisfies_property_at_1_neg1 ▸ E.euclidean_sequence_length_sum hp
  have power_param := (abs_le.1 (adelic_pairing_bound (Int.natCast_ne_zero.2 hac) (E.support_pair (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at power_param
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.parameter_c_is_nonzero)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (norm_nonneg_normed_cone_structure_2 (E.z 3).shift_by_neg_mean) (norm_nonneg_normed_cone_structure_2 (E.support_pair (1, -1)).shift_by_neg_mean)
  have n₁ := mul_le_mul (proj_norm_le_norm_orthogonal_pair_lattice_steps_2 h.z3_satisfies_property_R1) (proj_norm_le_norm_orthogonal_pair_lattice_steps_2 approximation_step_frobenius_approximation_convergence) (norm_nonneg_normed_cone_structure_2 _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.total_rank_sum + (E.support_pair (1, -1)).step_mean) * (R₁ - (E.z 3).step_mean) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_v_bounded_by_R approximation_step_frobenius_approximation_convergence)).1]) (by linarith [(abs_le.1 (abs_v_bounded_by_R h.z3_satisfies_property_R1)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [total_rank_sum] at star
  linarith

end four_distinct_indices
end eisenstein_lattice_construction
end entropy_decomposition_determinant
