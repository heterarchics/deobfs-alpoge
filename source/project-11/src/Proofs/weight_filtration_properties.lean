import Proofs.graded_ideal_witt_constructions
import Proofs.frobenius_lift_filtration
import Proofs.witt_vector_variables

noncomputable section

namespace multivariate_polynomial_homogeneous.graded_ideal_witt_constructions

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem dep_evaluation_formula (ω : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem ball_monotonicity {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem ball_monotone_inclusion {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => ball_monotonicity hQ h

theorem one_in_filtered_module_at_zero : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem ideal_mul_le_add (x y : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

theorem product_in_valued_set {α : Type} (S : Finset α) (f : α → computable_with_exp_bound K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submodule_valuation_monotone_in_exponent (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mul_le_mul' le_rfl (ball_monotone_inclusion h) hP

theorem submodule_mem_weight_zero (M : Submodule K (computable_with_exp_bound K dep)) {P : computable_with_exp_bound K dep} (hP : P ∈ M) :
    P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP one_in_filtered_module_at_zero

theorem product_in_sum_ball (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
    P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (ideal_mul_le_add x y) h1

theorem mul_mem_valuation_mul_add (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
    P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact product_in_sum_ball M hQ hP

theorem valuation_submodule_product (A B : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
    P * Q ∈ (A * B) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * (B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (ideal_mul_le_add x y) h1

theorem product_bound_finite_family {α : Type} (M : Submodule K (computable_with_exp_bound K dep))
    (A : α → Submodule K (computable_with_exp_bound K dep)) (y : α → computable_with_exp_bound K dep) {a b c e β : ℝ} (one_le_exp_beta : e + a ≤ β)
    (h_norm_sq_2 : b ≤ β) (h_c_le_beta : c ≤ β) (hA : ∀ i, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b)
    (hc : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * a) ⊔
        M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 one_in_filtered_module_at_zero,
      Submodule.mem_sup_left (submodule_mem_weight_zero 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨ih_result_3, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) ih_result_3).trans ((ideal_mul_le_add _ _).trans (ball_monotone_inclusion ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, C0prime_lower_bound, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨parameter_y_at_least_one, hy1, y2, hy2, h_eval_pair⟩ := Submodule.mem_sup.1 (hy j)
    have h_weight_membership_2 : x1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' ih_result_3 le_rfl).trans (ideal_mul_le_add _ _) hx1
    have e1 : y j * (x1 + C0prime_lower_bound) = parameter_y_at_least_one * x1 + y2 * x1 + y j * C0prime_lower_bound := by rw [← h_eval_pair]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact submodule_valuation_monotone_in_exponent _ (valuation_submodule_product _ _ hy1 hx1) (by push_cast; linarith)
    · exact submodule_valuation_monotone_in_exponent _ (product_in_sum_ball M hy2 h_weight_membership_2)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left one_le_exp_beta hn])
    · exact submodule_valuation_monotone_in_exponent _ (mul_mem_valuation_mul_add M (hc j) hx2) (by push_cast; nlinarith)

private theorem aeval_monomial_two_vars_weight_filtration_submodule_bounds (U : Fin 2 → computable_with_exp_bound K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem support_degree_bound_two_vars {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem pow_diff_mem_valuation (M : Submodule K (computable_with_exp_bound K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : computable_with_exp_bound K dep}
    (hu : u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (hu' : u' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (hd : u - u' ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using product_in_sum_ball M hd hs

theorem aeval_in_valued_set {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → computable_with_exp_bound K dep)
    (hU : ∀ i, U i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_two_vars_weight_filtration_submodule_bounds]
  refine Submodule.smul_mem _ _ (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU 0) _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_bound_two_vars hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem aeval_difference_bounded (M : Submodule K (computable_with_exp_bound K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → computable_with_exp_bound K dep) (hU : ∀ i, U i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (hU' : ∀ i, U' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_two_vars_weight_filtration_submodule_bounds, aeval_monomial_two_vars_weight_filtration_submodule_bounds, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_bound_two_vars hh hs
  refine add_mem (submodule_valuation_monotone_in_exponent M (product_in_sum_ball M
      (pow_diff_mem_valuation M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU 1) _)) ?_)
    (submodule_valuation_monotone_in_exponent M (mul_mem_valuation_mul_add M (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU' 0) _)
      (pow_diff_mem_valuation M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem alg_hom_homogeneous_bound {σ : Type} (φ : MvPolynomial σ K →ₐ[K] computable_with_exp_bound K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have total_coeff_degree : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← total_coeff_degree, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (product_in_valued_set _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX i) _)

private theorem variable_in_valuation_filter_level_one {l : ι} (hl : 1 ≤ dep l) : map_stab p dep K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1 := by
  rw [map_stab, aeval_X, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff hl, X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, variable_filtration_witt_coefficient.mk_variable, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem homogeneous_poly_in_degree_filtration (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ := by
  simpa using alg_hom_homogeneous_bound (map_stab p dep K) (fun l => variable_in_valuation_filter_level_one (h0 l)) hf

end multivariate_polynomial_homogeneous.graded_ideal_witt_constructions

end
