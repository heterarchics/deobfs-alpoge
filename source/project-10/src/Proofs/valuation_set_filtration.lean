import Proofs.weight_bound_inductive_step
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

namespace filtered_module_valuation_bounds

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem valuation_of_sum_expansion (ω : ι → ℝ) (a : grid_index_type dep) :
    dual_vector_sum_formula p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem membership_monotone_in_upper_bound {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem one_in_filtered_module_at_zero : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem witt_polynomial_submultiplicative (x y : ℝ) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

theorem submodule_product_monotone_valuation_set_filtration_properties {M M' N N' : Submodule K (computable_with_exp_bound K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : computable_with_exp_bound K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem loc_height_bound_monotone {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := fun _ hQ => membership_monotone_in_upper_bound hQ h

theorem submodule_norm_set_product (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (witt_polynomial_submultiplicative x y) h1

theorem product_in_module_valuation_symm (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact submodule_norm_set_product M hQ hP

theorem product_two_module_valuations (A B : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) : P * Q ∈ (A * B) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * (B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (witt_polynomial_submultiplicative x y) h1

theorem valuation_module_monotone_filtered_module_valuation_bounds (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P : computable_with_exp_bound K dep} (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) :
    P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  submodule_product_monotone_valuation_set_filtration_properties le_rfl (loc_height_bound_monotone h) hP

theorem module_element_at_zero_level (M : Submodule K (computable_with_exp_bound K dep)) {P : computable_with_exp_bound K dep} (hP : P ∈ M) : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (one_in_filtered_module_at_zero (p := p) (ω := ω))

theorem product_in_valuation_ring_witt_valuation_ring_filtration {α : Type} (S : Finset α) (f : α → computable_with_exp_bound K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h j (Finset.mem_insert_self _ _)) (ih fun i substitute_two_var_weight_bound_inductive_estimates => h i (Finset.mem_insert_of_mem substitute_two_var_weight_bound_inductive_estimates))

end gen

section pair_set_from_generators
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem product_valuation_module_bound {α : Type} [DecidableEq α] (M : Submodule K (computable_with_exp_bound K dep)) (A : α → Submodule K (computable_with_exp_bound K dep))
    (y : α → computable_with_exp_bound K dep) {a b c e β : ℝ} (one_le_exp_beta : e + a ≤ β) (h_norm_sq_2 : b ≤ β) (h_c_le_beta : c ≤ β)
    (hA : ∀ i, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) (hc : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * a) ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_in_filtered_module_at_zero
    · have h1 : (1 : computable_with_exp_bound K dep) ∈ (1 : Submodule K (computable_with_exp_bound K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_in_filtered_module_at_zero (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ih_result_3, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hA j hx) (ih_result_3 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, C0prime_lower_bound, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨parameter_y_at_least_one, hy1, y2, hy2, h_eval_pair⟩ := Submodule.mem_sup.1 (hy j)
    have h_weight_membership : x1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v boolean_component_weight => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ih_result_3 hu) boolean_component_weight) hx1
    have e1 : y j * (x1 + C0prime_lower_bound) = parameter_y_at_least_one * x1 + y2 * x1 + y j * C0prime_lower_bound := by rw [← h_eval_pair]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact valuation_module_monotone_filtered_module_valuation_bounds _ (product_two_module_valuations _ _ hy1 hx1) (by push_cast; linarith)
    · exact valuation_module_monotone_filtered_module_valuation_bounds _ (submodule_norm_set_product M hy2 h_weight_membership) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left one_le_exp_beta hn])
    · exact valuation_module_monotone_filtered_module_valuation_bounds _ (product_in_module_valuation_symm M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_monomial_fin2 (U : Fin 2 → computable_with_exp_bound K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem support_degree_bound_fin2 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem homogeneous_poly_norm_bound_root_height_bounds_3 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → computable_with_exp_bound K dep) (hU : ∀ i, U i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin2]
  refine Submodule.smul_mem _ _ (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU 0) _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_bound_fin2 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem power_difference_in_ideal (M : Submodule K (computable_with_exp_bound K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : computable_with_exp_bound K dep}
    (hu : u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (hu' : u' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (hd : u - u' ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i substitute_two_var_weight_bound_inductive_estimates => membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 substitute_two_var_weight_bound_inductive_estimates
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using submodule_norm_set_product M hd hs

theorem multivariate_aeval_difference_valuation (M : Submodule K (computable_with_exp_bound K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → computable_with_exp_bound K dep)
    (hU : ∀ i, U i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e) (hU' : ∀ i, U' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin2, aeval_monomial_fin2, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_bound_fin2 hh hs
  refine add_mem (valuation_module_monotone_filtered_module_valuation_bounds M (submodule_norm_set_product M (power_difference_in_ideal M he (hU 0) (hU' 0) (hd 0) _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU 1) _)) ?_)
    (valuation_module_monotone_filtered_module_valuation_bounds M (product_in_module_valuation_symm M (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hU' 0) _) (power_difference_in_ideal M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end pair_set_from_generators

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem homogeneous_polynomial_valuation {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ :=
  witt_filtration_valuation_bound.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound h0 hf)

theorem aeval_commutes_with_algebra_map_filtered_module_valuation_bounds {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem witt_vector_coeff_zero_eq_constant_coeff {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem ev_of_X_eq_coeff_zero_pow {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : tree_truncation_data p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (map_stab p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [teichm_ller_lift, WittVector.coeff_mk]
  rw [map_stab, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X_eq_coeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem teichmuller_X_coeff_zero_pow {r m : ℕ} (l : index_type_convenience r) : map_stab p (ring_dim_constant r m) K (X l) = (teichm_ller_lift p (ring_dim_constant r m) K l).coeff 0 ^ p ^ m := by
  rw [map_stab, aeval_X]
  show (teichm_ller_lift p (ring_dim_constant r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def linear_substitution_pair (r : ℕ) : Fin 2 → MvPolynomial (index_type_convenience r) K := ![X index_type_convenience.a, X index_type_convenience.c - X index_type_convenience.a]
variable (K) in
def weighted_monomial_pair (r : ℕ) : Fin 2 → MvPolynomial (index_type_convenience r) K := ![X index_type_convenience.index_zero_index_type_convenience ^ r * X index_type_convenience.opaque_zero_le_t_minus_invR_times_J, X index_type_convenience.index_one_index_type_convenience ^ r * X index_type_convenience.index_three]

theorem eval_commutes_with_aeval_filtered_module_valuation_bounds {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (const_fin_fun 2 (m + 1)) (pair_of_elements p K r m) (map_stab p (const_fin_fun 2 (m + 1)) K h) = map_stab p (ring_dim_constant r m) K (aeval (weighted_monomial_pair K r) h) := by
  have key : (ev K (const_fin_fun 2 (m + 1)) (pair_of_elements p K r m)).comp (map_stab p (const_fin_fun 2 (m + 1)) K) =
      (map_stab p (ring_dim_constant r m) K).comp (aeval (weighted_monomial_pair K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, ev_of_X_eq_coeff_zero_pow]
    fin_cases i
    · simp only [pair_of_elements, weighted_monomial_pair, Fin.zero_eta, Matrix.cons_val_zero]
      rw [witt_vector_coeff_zero_eq_constant_coeff, map_mul, map_pow, ← witt_vector_coeff_zero_eq_constant_coeff, ← witt_vector_coeff_zero_eq_constant_coeff, map_mul, map_pow, teichmuller_X_coeff_zero_pow, teichmuller_X_coeff_zero_pow]
      ring
    · simp only [pair_of_elements, weighted_monomial_pair, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [witt_vector_coeff_zero_eq_constant_coeff, map_mul, map_pow, ← witt_vector_coeff_zero_eq_constant_coeff, ← witt_vector_coeff_zero_eq_constant_coeff, map_mul, map_pow, teichmuller_X_coeff_zero_pow, teichmuller_X_coeff_zero_pow]
      ring
  exact DFunLike.congr_fun key h

theorem rel_2_maps_to_linear_minus_weighted (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (index_type_convenience r) K) = linear_substitution_pair K r 0 - weighted_monomial_pair K r 0 := by
  simp [rel, linear_substitution_pair, weighted_monomial_pair]

theorem rel_3_4_maps_to_linear_minus_weighted (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (index_type_convenience r) K) = linear_substitution_pair K r 1 - weighted_monomial_pair K r 1 := by
  simp [rel, linear_substitution_pair, weighted_monomial_pair]
  ring

theorem componentwise_eval_equals_rename_aeval {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    substitute_two_var_weight_bound_inductive_estimates K d r h i = rename (fun y => (y, i)) (aeval (linear_substitution_pair K r) h) := by
  rw [aeval_commutes_with_algebra_map_filtered_module_valuation_bounds, substitute_two_var_weight_bound_inductive_estimates]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [linear_substitution_pair]

theorem linear_substitution_is_homogeneous_degree_1 {r : ℕ} (j : Fin 2) : (linear_substitution_pair K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem weighted_monomial_is_homogeneous_degree_r_plus_1 {r : ℕ} (j : Fin 2) : (weighted_monomial_pair K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem linear_substitution_in_weighted_norm_ball_1 {r m : ℕ} (j : Fin 2) : map_stab p (ring_dim_constant r m) K (linear_substitution_pair K r j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K 1 1 := by
  simpa using homogeneous_polynomial_valuation (p := p) (dep := ring_dim_constant r m) (fun _ => Nat.le_add_left 1 m) (linear_substitution_is_homogeneous_degree_1 (K := K) (r := r) j)

theorem weighted_monomial_in_weighted_norm_ball_r_plus_1 {r m : ℕ} (j : Fin 2) : map_stab p (ring_dim_constant r m) K (weighted_monomial_pair K r j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K 1 ((r : ℝ) + 1) := by
  simpa using homogeneous_polynomial_valuation (p := p) (dep := ring_dim_constant r m) (fun _ => Nat.le_add_left 1 m) (weighted_monomial_is_homogeneous_degree_r_plus_1 (K := K) (r := r) j)

end copy

section index_degree
variable {p : ℕ} [Fact p.Prime]

theorem difference_of_aevals_in_ideal_times_norm_ball (hR : frobenius_coefficient_identities) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h) - map_stab p (ring_dim_constant r m) _ (aeval (weighted_monomial_pair _ r) h) ∈
      submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [aeval_commutes_with_algebra_map_filtered_module_valuation_bounds, aeval_commutes_with_algebra_map_filtered_module_valuation_bounds]
  refine multivariate_aeval_difference_valuation _ (by positivity) _ _ (fun i => membership_monotone_in_upper_bound (linear_substitution_in_weighted_norm_ball_1 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => weighted_monomial_in_weighted_norm_ball_r_plus_1 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show linear_substitution_pair (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r ((fun i => i) ⟨0, by omega⟩) - weighted_monomial_pair _ r ((fun i => i) ⟨0, by omega⟩) =
      linear_substitution_pair _ r 0 - weighted_monomial_pair _ r 0 from rfl, ← rel_2_maps_to_linear_minus_weighted]
    exact module_element_at_zero_level _ (hR p r m k 2 hk)
  · rw [show linear_substitution_pair (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r ((fun i => i) ⟨1, by omega⟩) - weighted_monomial_pair _ r ((fun i => i) ⟨1, by omega⟩) =
      linear_substitution_pair _ r 1 - weighted_monomial_pair _ r 1 from rfl, ← rel_3_4_maps_to_linear_minus_weighted, map_add]
    exact module_element_at_zero_level _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end index_degree

section weighted_norm_combining_bound
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem weighted_norm_combining_bound {Q : computable_with_exp_bound K (ring_dim_constant r m)} (ω : index_type_convenience r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.opaque_zero_le_t_minus_invR_times_J}) A) (h2 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three}) A)
    (h3 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience}) B) (h4 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience}) B)
    (h5 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K (indicator_function_graded_ideal_witt_constructions ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ)) 0) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K ω (ω index_type_convenience.opaque_zero_le_t_minus_invR_times_J * A + ω index_type_convenience.index_three * A + ω index_type_convenience.index_zero_index_type_convenience * B + ω index_type_convenience.index_one_index_type_convenience * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω index_type_convenience.opaque_zero_le_t_minus_invR_times_J * indicator_function_graded_ideal_witt_constructions {index_type_convenience.opaque_zero_le_t_minus_invR_times_J} x + ω index_type_convenience.index_three * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three} x + ω index_type_convenience.index_zero_index_type_convenience * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience} x +
      ω index_type_convenience.index_one_index_type_convenience * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience} x + (∑ y, ω y) * indicator_function_graded_ideal_witt_constructions ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω index_type_convenience.opaque_zero_le_t_minus_invR_times_J) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.opaque_zero_le_t_minus_invR_times_J} x)
    have shift_two := mul_nonneg (hω index_type_convenience.index_three) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_three} x)
    have degree_triple := mul_nonneg (hω index_type_convenience.index_zero_index_type_convenience) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_zero_index_type_convenience} x)
    have square_cubic_bound := mul_nonneg (hω index_type_convenience.index_one_index_type_convenience) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_one_index_type_convenience} x)
    have triple_product_cubic_bound := mul_nonneg hS (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x)
    by_cases hx : x ∈ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience} : Finset (index_type_convenience r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.opaque_zero_le_t_minus_invR_times_J} (index_type_convenience.opaque_zero_le_t_minus_invR_times_J : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at n1 ⊢; linarith
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three} (index_type_convenience.index_three : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at shift_two ⊢; linarith
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience} (index_type_convenience.index_zero_index_type_convenience : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at degree_triple ⊢; linarith
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience} (index_type_convenience.index_one_index_type_convenience : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at square_cubic_bound ⊢; linarith
    · have : indicator_function_graded_ideal_witt_constructions ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x = 1 := by
        show (if x ∈ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ : Finset (index_type_convenience r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at triple_product_cubic_bound ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have e : dual_vector_sum_formula p (fun x => ω index_type_convenience.opaque_zero_le_t_minus_invR_times_J * indicator_function_graded_ideal_witt_constructions {index_type_convenience.opaque_zero_le_t_minus_invR_times_J} x + ω index_type_convenience.index_three * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three} x + ω index_type_convenience.index_zero_index_type_convenience * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience} x +
      ω index_type_convenience.index_one_index_type_convenience * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience} x + (∑ y, ω y) * indicator_function_graded_ideal_witt_constructions ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x) a =
      ω index_type_convenience.opaque_zero_le_t_minus_invR_times_J * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.opaque_zero_le_t_minus_invR_times_J}) a + ω index_type_convenience.index_three * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three}) a + ω index_type_convenience.index_zero_index_type_convenience * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience}) a +
      ω index_type_convenience.index_one_index_type_convenience * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience}) a + (∑ y, ω y) * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ)) a := by
    simp only [valuation_of_sum_expansion, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h1 a ha) (hω index_type_convenience.opaque_zero_le_t_minus_invR_times_J)
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h2 a ha) (hω index_type_convenience.index_three)
  have unit_shift_lemma := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h3 a ha) (hω index_type_convenience.index_zero_index_type_convenience)
  have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h4 a ha) (hω index_type_convenience.index_one_index_type_convenience)
  have pair_five_eq_inv := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h5 a ha) hS
  have := weighted_sum_monotone_in_weights (p := p) hle a
  rw [e] at this
  linarith

end weighted_norm_combining_bound

theorem degree_lower_bound_filtered_module_valuation_bounds {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (spectral_decomposition_core m * (l + s)) + 2 * (spectral_decomposition_core m * (l + 2 * s * r)) ≤ helper_expr_b r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : spectral_decomposition_core m * (l + 2 * s * r) ≤ spectral_decomposition_core m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (spectral_decomposition_core m * (l + s)) + 2 * (spectral_decomposition_core m * (l + 2 * s * r))
      ≤ 2 * (spectral_decomposition_core m * (l + s)) + 2 * (spectral_decomposition_core m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (spectral_decomposition_core m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (spectral_decomposition_core m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = helper_expr_b r s l m := by unfold helper_expr_b; ring

def weighted_degree_sum_filtered_module_valuation_bounds (r s l m : ℕ) (τ : index_type_convenience r → ℝ) : ℝ :=
  τ index_type_convenience.opaque_zero_le_t_minus_invR_times_J * ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + τ index_type_convenience.index_three * ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) +
    τ index_type_convenience.index_zero_index_type_convenience * ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) + τ index_type_convenience.index_one_index_type_convenience * ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ)

def good_set_definition (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : index_type_convenience r → ℝ) : Set (computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)) :=
  {Q | Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {variable_to_truncated_witt_vector p _ r m index_type_convenience.teichmuller_product ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
      submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (helper_expr_b r s l m) ∧
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (helper_expr_b r s l m) ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ τ (weighted_degree_sum_filtered_module_valuation_bounds r s l m τ)}

section section_start_11
variable {p : ℕ} [Fact p.Prime]

theorem coefficient_membership (r m : ℕ) (j : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m j) := by
  have hu : ∀ y : index_type_convenience r, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) := fun y =>
    (graded_ideal_coefficient_property (n := m + 1) Finset.univ y m).approx_eq_gamma (by simp)
  fin_cases j
  · exact (((hu index_type_convenience.index_zero_index_type_convenience).pow r).mul (hu index_type_convenience.opaque_zero_le_t_minus_invR_times_J)).approx_eq_gamma (by push_cast; ring)
  · exact (((hu index_type_convenience.index_one_index_type_convenience).pow r).mul (hu index_type_convenience.index_three)).approx_eq_gamma (by push_cast; ring)

theorem evaluation_in_span_product_module (h_eval_factor : evaluation_factorization_weight_bound_inductive_estimates) (remainder_containment : remainder_submodule_containment) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : helper_expr_b r s l m ≤ k) (τ : index_type_convenience r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))}
    (hx : x ∈ span_product_submodule p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p _ r m) x ∈
      Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (good_set_definition p r s l m k τ) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (2 * helper_expr_a r s l m + ((r : ℝ) + 1) * δ) := by
  have homogeneous_submodule_as_span : span_product_submodule p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (good_set_definition p r s l m k τ) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (2 * helper_expr_a r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨tree_truncation_data, hE, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := h_eval_factor p r s l m P hr hl hp hP
    have hK := remainder_containment p r s l m k P tree_truncation_data hr hl hp hk hP hE
    have h_sum_bound_8 := weighted_norm_combining_bound (p := p) 1 (fun _ => zero_le_one) exponential_size_bound product_le_exponential card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold
    have h_log_le_sub_one := degree_lower_bound_filtered_module_valuation_bounds s l m hr
    have h_bound_28 : tree_truncation_data ∈ good_set_definition p r s l m k τ := by
      refine ⟨hK, membership_monotone_in_upper_bound h_sum_bound_8 ?_, weighted_norm_combining_bound τ hτ exponential_size_bound product_le_exponential card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (spectral_decomposition_core m * (l + s)) + 2 * (spectral_decomposition_core m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (helper_expr_b r s l m : ℝ) := by
        exact_mod_cast h_log_le_sub_one
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : index_type_convenience r, variable_to_truncated_witt_vector p _ r m y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := fun y => by
      show map_stab p (ring_dim_constant r m) _ (X y) ∈ _
      simpa using homogeneous_polynomial_valuation (p := p) (dep := ring_dim_constant r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y)
    have hab : variable_to_truncated_witt_vector p _ r m index_type_convenience.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m index_type_convenience.index_one_index_type_convenience ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + 1) :=
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX index_type_convenience.index_zero_index_type_convenience) (hX index_type_convenience.index_one_index_type_convenience)
    have eval_valuation_bound := witt_filtration_valuation_bound.eval_maps_valuation_set (p := p) (dep := ring_dim_constant r m) (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := pair_of_elements p _ r m) (coefficient_membership r m) hA
    rw [show (variable_to_truncated_witt_vector p _ r m index_type_convenience.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m index_type_convenience.index_one_index_type_convenience) ^ helper_expr_a r s l m * tree_truncation_data *
        ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p _ r m) A =
        tree_truncation_data * ((variable_to_truncated_witt_vector p _ r m index_type_convenience.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m index_type_convenience.index_one_index_type_convenience) ^ helper_expr_a r s l m *
          ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span h_bound_28) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hab _) eval_valuation_bound) ?_)
    push_cast; linarith
  exact homogeneous_submodule_as_span hx

end section_start_11

section power_two_le_n
variable {p : ℕ} [Fact p.Prime]

theorem alg_hom_maps_product_submodule {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem nullspace_membership_step {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} {j : ℕ} {x : computable_with_exp_bound K fun _ : ι => n}
    (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U j) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
  rw [bounded_height_framework.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem map_of_module_le_target_module (witt_vector_rename : witt_vector_map_rename_properties) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 x).map (alg_hom_extension p _ d r m i).toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (witt_vector_rename p d r m k i).2.2 1 x Q hQ

theorem linear_map_preserves_span_product (witt_vector_rename : witt_vector_map_rename_properties) (d r m k : ℕ) (i : Fin d) (S : Set (computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)))
    (a b : ℝ) {x : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)}
    (hx : x ∈ Submodule.span _ S * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 a ⊔ submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 b) :
    alg_hom_extension p _ d r m i x ∈ Submodule.span _ ((alg_hom_extension p _ d r m i).toLinearMap '' S) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 a ⊔
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 b := by
  obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := alg_hom_maps_product_submodule (alg_hom_extension p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (map_of_module_le_target_module witt_vector_rename d r m k i a) this
  · exact submodule_product_monotone_valuation_set_filtration_properties (witt_vector_rename p d r m k i).1 (map_of_module_le_target_module witt_vector_rename d r m k i b) (alg_hom_maps_product_submodule _ boolean_component_weight)

theorem polynomial_power_membership_under_map (witt_vector_rename : witt_vector_map_rename_properties) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)}
    (hQ : Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {variable_to_truncated_witt_vector p _ r m index_type_convenience.teichmuller_product ^ G} ⊔ submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 x) :
    alg_hom_extension p _ d r m i Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (constant_ring_dimension_map d r m) _ (X (index_type_convenience.teichmuller_product, i)) ^ G} ⊔
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 x := by
  refine submodule_product_monotone_valuation_set_filtration_properties ?_ (map_of_module_le_target_module witt_vector_rename d r m k i x) (alg_hom_maps_product_submodule (alg_hom_extension p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (witt_vector_rename p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, variable_to_truncated_witt_vector, (witt_vector_rename p d r m k i).2.1, rename_X]

theorem variable_in_valuation_ball (d r m : ℕ) (y : index_type_convenience r × Fin d) :
    map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X y) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  simpa using homogeneous_polynomial_valuation (p := p) (dep := constant_ring_dimension_map d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y)

theorem product_of_elements_in_module {d r s l m κ k : ℕ} (τ : index_type_convenience r → ℝ)
    (hk : d * (helper_expr_b r s l m + spectral_decomposition_core m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_ring_dimension_map d r m))
    (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (helper_expr_b r s l m) ∧
      g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun x => τ x.1) (weighted_degree_sum_filtered_module_valuation_bounds r s l m τ) ∧
      g i ∈ (Submodule.span _ {map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_convenience.teichmuller_product, i)) ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
        submodule_product_weight_bound_inductive_estimates p _ d r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (helper_expr_b r s l m)) :
    ∏ i, g i ∈ null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((spectral_decomposition_core m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (helper_expr_b r s l m : ℝ) := Nat.cast_nonneg _
  have h_k_le_d : (d : ℝ) * ((helper_expr_b r s l m : ℝ) + ((spectral_decomposition_core m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_convenience.teichmuller_product, i)) ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 ((spectral_decomposition_core m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (membership_monotone_in_upper_bound (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_ball d r m (index_type_convenience.teichmuller_product, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_convenience.teichmuller_product, i)) ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (helper_expr_b r s l m) ⊔ submodule_product_weight_bound_inductive_estimates p _ d r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (helper_expr_b r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (product_valuation_module_bound (submodule_product_weight_bound_inductive_estimates p _ d r m k) _ g (β := ((spectral_decomposition_core m * (l - (2 * s + 1)) : ℕ) : ℝ) + helper_expr_b r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_convenience.teichmuller_product, i)) ^ (spectral_decomposition_core m * (l - (2 * s + 1))) =
      (∏ i, map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_to_variable r 0, i))) ^ degree_sequence d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine nullspace_membership_step (rr := eval_rel_product p _ d r m) (τ := fun x => τ x.1) (γ := indicator_nnreal_module_map_teichmuller d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, map_stab p (constant_ring_dimension_map d r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_to_variable r j, i))) ^ degree_sequence d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine membership_monotone_in_upper_bound (product_in_valuation_ring_witt_valuation_ring_filtration _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg moller_character_formula hG]
  · refine membership_monotone_in_upper_bound (product_in_valuation_ring_witt_valuation_ring_filtration _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, indicator_nnreal_module_map_teichmuller, weighted_degree_sum_filtered_module_valuation_bounds]
    push_cast; ring
  · obtain ⟨u, hu, v, boolean_component_weight, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (submodule_product_monotone_valuation_set_filtration_properties ?_ (loc_height_bound_monotone (by nlinarith [mul_nonneg moller_character_formula hG])) hu)
      (submodule_product_monotone_valuation_set_filtration_properties (le_sup_right.trans le_sup_left) (loc_height_bound_monotone (by linarith)) boolean_component_weight)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end power_two_le_n

theorem degree_bound_inequality_filtered_module_valuation_bounds {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (helper_expr_b r s l m + 2 * helper_expr_a r s l m + (r + 1) * δ) ≤ threshold_k d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : helper_expr_b r s l m = 36 * (r ^ 4 * (spectral_decomposition_core m * (l + s))) := by unfold helper_expr_b; ring
  have hg : helper_expr_a r s l m ≤ r ^ 4 * (spectral_decomposition_core m * l) := by
    unfold helper_expr_a
    calc spectral_decomposition_core m * ((r - 1) * l - s * r) ≤ spectral_decomposition_core m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (spectral_decomposition_core m * l) := by ring
      _ ≤ r ^ 4 * (spectral_decomposition_core m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (spectral_decomposition_core m * l) ≤ r ^ 4 * (spectral_decomposition_core m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (spectral_decomposition_core m * (l + s)) ≤ r ^ 4 * (spectral_decomposition_core m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h_iso : κ + 1 ≤ exists_renaming_subgroup d κ (d + 1) := by
    unfold exists_renaming_subgroup
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * exists_renaming_subgroup d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) h_iso)
  have e2 : threshold_k d r s l m κ / 2 = d * (50 * (r ^ 4 * (spectral_decomposition_core m * (l + s + 1))) + 50 * r ^ 4 * exists_renaming_subgroup d κ (d + 1)) := by
    unfold threshold_k
    rw [show 100 * d * r ^ 4 * (spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (spectral_decomposition_core m * (l + s + 1))) + 50 * r ^ 4 * exists_renaming_subgroup d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem degree_bound_inequality_simplified {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (helper_expr_b r s l m + spectral_decomposition_core m * (l - (2 * s + 1))) ≤ threshold_k d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : helper_expr_b r s l m = 36 * (r ^ 4 * (spectral_decomposition_core m * (l + s))) := by unfold helper_expr_b; ring
  have h0 : spectral_decomposition_core m * (l - (2 * s + 1)) ≤ r ^ 4 * (spectral_decomposition_core m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (spectral_decomposition_core m * (l + s)) ≤ r ^ 4 * (spectral_decomposition_core m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : threshold_k d r s l m κ = d * (100 * (r ^ 4 * (spectral_decomposition_core m * (l + s + 1))) + 100 * (r ^ 4 * exists_renaming_subgroup d κ (d + 1))) := by
    unfold threshold_k; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end filtered_module_valuation_bounds

open filtered_module_valuation_bounds in
theorem main_result_instance_weight_bound_inductive_estimates : main_submodule_inclusion := by
  intro h_param_ineq hR witt_vector_rename h_eval_factor remainder_containment s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ h_analytic_at_5 τ hτ
  obtain ⟨norm_inv_two_real_le_one, -, h_third_result⟩ := h_param_ineq s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have h_log_le_sub_one : helper_expr_b r s l m ≤ k := by omega
  have from_membership : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have house_one_le_one_house_function_and_theta_polynomials : map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h) ∈
      Submodule.span _ (good_set_definition p r s l m k τ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (2 * helper_expr_a r s l m + ((r : ℝ) + 1) * δ) ⊔
        submodule_single p _ r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := evaluation_in_span_product_module h_eval_factor remainder_containment hr hl hrp h_log_le_sub_one τ hτ δ h_analytic_at_5
    rw [eval_commutes_with_aeval_filtered_module_valuation_bounds] at hE
    rw [← sub_add_cancel (map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h)) (map_stab p (ring_dim_constant r m) _ (aeval (weighted_monomial_pair _ r) h))]
    exact add_mem (Submodule.mem_sup_right (difference_of_aevals_in_ideal_times_norm_ball hR r m k from_membership h δ htd)) (Submodule.mem_sup_left hE)
  have h_last_component_7 : map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (δ * 1) := by
    rw [aeval_commutes_with_algebra_map_filtered_module_valuation_bounds]; exact homogeneous_poly_norm_bound_root_height_bounds_3 zero_le_one _ (fun j => linear_substitution_in_weighted_norm_ball_1 j) h δ htd
  have hyi : ∀ i, map_stab p (constant_ring_dimension_map d r m) _ (substitute_two_var_weight_bound_inductive_estimates _ d r h i) =
      alg_hom_extension p _ d r m i (map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h)) := fun i => by
    rw [componentwise_eval_equals_rename_aeval]; exact ((witt_vector_rename p d r m k i).2.1 _).symm
  have h_le_hi : map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ 0) =
      ∏ i, alg_hom_extension p _ d r m i (map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [factored_polynomial]
  rw [h_le_hi]
  have hg0 : (0 : ℝ) ≤ helper_expr_a r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ helper_expr_b r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_delta_nonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_mul_nonneg_2 := mul_nonneg hr0 h_delta_nonneg
  have coeff_is_algebraic : ∀ i, Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((alg_hom_extension p _ d r m i).toLinearMap '' good_set_definition p r s l m k τ) ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (helper_expr_b r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (witt_vector_rename p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (product_valuation_module_bound (submodule_product_weight_bound_inductive_estimates p _ d r m k) (fun i => Submodule.span _ ((alg_hom_extension p _ d r m i).toLinearMap '' good_set_definition p r s l m k τ))
    (fun i => alg_hom_extension p _ d r m i (map_stab p (ring_dim_constant r m) _ (aeval (linear_substitution_pair _ r) h)))
    (β := (helper_expr_b r s l m : ℝ) + (2 * helper_expr_a r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) coeff_is_algebraic
    (fun i => linear_map_preserves_span_product witt_vector_rename d r m k i _ _ _ house_one_le_one_house_function_and_theta_polynomials) (fun i => (witt_vector_rename p d r m k i).2.2 1 _ _ h_last_component_7) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (degree_bound_inequality_filtered_module_valuation_bounds s l m κ δ hd hr hδ)
  push_cast at hb
  have evaluate_at_infty : ∏ i, Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((alg_hom_extension p _ d r m i).toLinearMap '' good_set_definition p r s l m k τ) ≤
      null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine product_of_elements_in_module τ ((degree_bound_inequality_simplified s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_mem_univ⟩ := hg (Finset.mem_univ i)
    rw [← h_mem_univ]
    exact ⟨(witt_vector_rename p d r m k i).2.2 1 _ Q hQ.2.1, (witt_vector_rename p d r m k i).2.2 τ _ Q hQ.2.2, polynomial_power_membership_under_map witt_vector_rename d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, boolean_component_weight, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (submodule_product_monotone_valuation_set_filtration_properties (evaluate_at_infty.trans le_sup_left) (loc_height_bound_monotone ?_) hu) (submodule_product_monotone_valuation_set_filtration_properties le_sup_right (loc_height_bound_monotone ?_) boolean_component_weight)
  · nlinarith [mul_nonneg moller_character_formula hK0]
  · nlinarith

end bounded_height_framework.A
