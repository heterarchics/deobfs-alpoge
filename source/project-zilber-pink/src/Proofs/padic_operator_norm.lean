import Proofs.local_height_descent_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace coprime_operator_norm_boundedness

theorem coprime_pow_mul {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : not_divisible_by_linear_comb ℓ a b) (n : ℕ) :
    not_divisible_by_linear_comb ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem coprime_difference_in_span {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem inverse_error_bounded {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem operator_norm_finite {A : masking_structure} (h_degree_bound_47 : degree_bound_condition_algebraic_number_theory_minkowski A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) (S : A.M.Sub ι) (hS : A.B.sub_module_closure_inductive S) (ℓ : Nat.Primes) : A.B.relation_defect ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := inverse_error_bounded fun p i => log_house (t p i)
  exact (h_degree_bound_47 t S c ∅ hS hc hle).1 ℓ

theorem operator_norm_power_bound (A : masking_structure) (ℓ : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.filter_add_step ℓ).T.o ≤ lattice_sup_construction_main_estimates_and_descent_2 A ℓ a Z r :=
  le_sup_right

theorem sum_padic_val_bound (h_intro_67 : padic_val_relation_bound_main_estimates_and_descent_2) (h_pairwise_sum_bound : pairwise_relation_sum_bound) (auxiliary_inequality_main_result : operator_lattice_bound) {A : masking_structure} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (ℓ : Nat.Primes) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Q e : ℕ)
    (a : Fin k → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ divisibility_avoidance ℓ (a v) (s - N v * Q))
    (co_intertwining : Pairwise fun v w => not_divisible_by_linear_comb ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.theta_log_map U - finite_strict_complete_distance.theta_log_map ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U) (A.B.op ℓ (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e) (A.B.conjugate_tau ℓ (C.E.atom_collection e))) := by
  refine (Finset.sum_le_sum fun v _ => h_intro_67 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_pairwise_sum_bound A ℓ k (fun v => a v ^ (2 * R)) (fun v => lattice_sup_construction_main_estimates_and_descent_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => coprime_pow_mul ℓ.2 (co_intertwining hvw) (2 * R))
    fun v => ⟨operator_norm_power_bound _ _ _ _ _, auxiliary_inequality_main_result A C ℓ s (a v) Q e v (ha v).2⟩

end coprime_operator_norm_boundedness

open coprime_operator_norm_boundedness in
theorem main_result_assembled_main_estimates_and_descent : coprime_operator_norm_boundedness := by
  intro h_intro_67 h_pairwise_sum_bound auxiliary_inequality_main_result h_main_hypothesis_2 h_bounding_const bounding_constant_existence_2 A k R H N z C s Q h_main_hypothesis_6 kernel_nonzero hQ h_s_q_le_eta
  obtain ⟨-, h_degree_bound_47⟩ := h_main_hypothesis_6
  set u : Fin k → A.main_hypotheses_bundle_automorphic_transfer_framework_2 := fun v => s - (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (kernel_nonzero v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, coprime_difference_in_span h_s_q_le_eta _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, eval_homogeneous_division_equivalence, ha, co_intertwining, hx⟩ := h_main_hypothesis_2 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    eval_homogeneous_division_equivalence, hx, ?_⟩
  obtain ⟨-, hint, -, h_degree, -⟩ := bounding_constant_existence_2 A C s Q kernel_nonzero hQ
  set y := of_mem_x C s Q with hy
  have hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R := fun v => by
    have := C.E.int v
    rwa [C.scaled_ker_projection v, C.range v] at this
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, h_degree, -⟩ := bounding_constant_existence_2 A C s Q kernel_nonzero hQ
  have hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R := fun v => by
    have := C.E.int v
    rwa [C.scaled_ker_projection v, C.range v] at this
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.theta_log_map ((of_mem_x C s Q).step ((k * R : ℕ) - (j : ℝ))) - finite_strict_complete_distance.theta_log_map ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relation_defect ℓ (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)) (C.E.atom_collection (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := operator_norm_finite h_degree_bound_47 (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)) (C.E.atom_collection (j + 1))
      (C.E.unit_step_membership (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := sum_padic_val_bound h_intro_67 h_pairwise_sum_bound auxiliary_inequality_main_result C ℓ s Q (j + 1) (a ℓ) ((of_mem_x C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (co_intertwining ℓ)
    rw [← (h_degree j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_degree j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (of_mem_x C s Q).step_mean) * (R - (z v).step_mean) - p_adic_norm_formula (of_mem_x C s Q).is_rat_of * p_adic_norm_formula (z v).is_rat_of ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.theta_log_map ((of_mem_x C s Q).step ((k * R : ℕ) - (j : ℝ))) - finite_strict_complete_distance.theta_log_map ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_bounding_const A (of_mem_x C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (nonvanishing_log_representation ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.theta_log_map ((of_mem_x C s Q).step ((k * R : ℕ) - (j : ℝ))) - finite_strict_complete_distance.theta_log_map ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relation_defect ℓ (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)) (C.E.atom_collection (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (nonvanishing_log_representation ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [masking_structure.dim]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
