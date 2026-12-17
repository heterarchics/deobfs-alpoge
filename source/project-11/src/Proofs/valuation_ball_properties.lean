import Proofs.witt_vector_evaluation_2
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2.filtration_product_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem ball_monotone_membership {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem ball_monotone_inclusion {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => ball_monotone_membership hQ h

theorem one_in_filtered_module_at_zero : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem constant_in_valuation_filter {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x := by
  rw [← mul_one (C c : computable_with_exp_bound K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (ball_monotone_membership one_in_filtered_module_at_zero hx)

theorem norm_set_submultiplicative (x y : ℝ) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

theorem submodule_product_monotone_valuation_set_filtration_properties {M M' N N' : Submodule K (computable_with_exp_bound K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : computable_with_exp_bound K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem product_in_sum_ball (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
        P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (norm_set_submultiplicative x y) h1

theorem mul_mem_valuation_mul_add (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
        P * Q ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact product_in_sum_ball M hQ hP

theorem valuation_submodule_product (A B : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P Q : computable_with_exp_bound K dep}
    (hP : P ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hQ : Q ∈ B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) :
        P * Q ∈ (A * B) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * (B * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (norm_set_submultiplicative x y) h1

theorem mem_valuation_mono (M : Submodule K (computable_with_exp_bound K dep)) {x y : ℝ} {P : computable_with_exp_bound K dep}
    (hP : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x)
    (h : x ≤ y) : P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  submodule_product_monotone_valuation_set_filtration_properties le_rfl (ball_monotone_inclusion h) hP

theorem filtration_zero_contains_submodule (M : Submodule K (computable_with_exp_bound K dep)) {x : ℝ} (hx : 0 ≤ x) {P : computable_with_exp_bound K dep}
    (hP : P ∈ M) :
    P ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (ball_monotone_membership (one_in_filtered_module_at_zero (p := p) (ω := ω)) hx)

theorem product_in_valued_set {α : Type} (S : Finset α) (f : α → computable_with_exp_bound K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h j (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_product_submodule_bound {α : Type} [DecidableEq α] (M : Submodule K (computable_with_exp_bound K dep))
    (A : α → Submodule K (computable_with_exp_bound K dep))
    (y : α → computable_with_exp_bound K dep) {a b c e β : ℝ} (one_le_exp_beta : e + a ≤ β) (h_norm_sq_2 : b ≤ β) (h_c_le_beta : c ≤ β)
    (hA : ∀ i, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) (hc : ∀ i, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * a) ⊔ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω
        (S.card * β) := by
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
        ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hA j hx) (ih_result_3 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, C0prime_lower_bound, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨parameter_y_at_least_one, hy1, y2, hy2, h_eval_pair⟩ := Submodule.mem_sup.1 (hy j)
    have h_weight_membership_2 : x1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v boolean_component_weight => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ih_result_3 hu) boolean_component_weight) hx1
    have e1 : y j * (x1 + C0prime_lower_bound) = parameter_y_at_least_one * x1 + y2 * x1 + y j * C0prime_lower_bound := by rw [← h_eval_pair]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
        (Submodule.mem_sup_right ?_)
    · exact mem_valuation_mono _ (valuation_submodule_product _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_valuation_mono _ (product_in_sum_ball M hy2 h_weight_membership_2)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left one_le_exp_beta hn])
    · exact mem_valuation_mono _ (mul_mem_valuation_mul_add M (hc j) hx2) (by push_cast; nlinarith)

theorem finset_prod_diff_mem_valuation {α : Type} [DecidableEq α] (M : Submodule K (computable_with_exp_bound K dep)) (x y : α → computable_with_exp_bound K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have h_mem_filter_5 : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi))
        (fun i hi => hx i (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact mem_valuation_mono _ (mul_mem_valuation_mul_add M (hx j h_mem_filter_5) ih') (by linarith)
    · exact mem_valuation_mono _ (product_in_sum_ball M (hxy j h_mem_filter_5)
        (product_in_valued_set S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem pow_diff_mem_valuation (M : Submodule K (computable_with_exp_bound K dep)) {x y : computable_with_exp_bound K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (n : ℕ) :
    x ^ n - y ^ n ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b + n * c) := by
  have key := finset_prod_diff_mem_valuation M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => mem_valuation_mono M hxy (by linarith)) (fun _ _ => hx)
        (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section eval_finsupp_at_omega
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_difference_bounded (M : Submodule K (computable_with_exp_bound K dep)) (x y : Fin 2 → computable_with_exp_bound K dep) {b c : ℝ}
    (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b) (hx : ∀ j, x j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (hy : ∀ j, y j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := finset_prod_diff_mem_valuation M (fun j => x j ^ s j) (fun j => y j ^ s j) b
      (fun j => (s j : ℝ) * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => pow_diff_mem_valuation M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hx j) (s j))
    (fun j _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hy j) (s j))
  refine mem_valuation_mono M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem homogeneous_aeval_scaling_filtration_product_bounds {S : Type} [CommRing S] [Algebra K S]
    {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v j) h =
        g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def shear_substitution_valuation_filter_submodule_properties (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem elementary_op_aeval_identity {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K)
    (v : Fin 2 → S) :
    aeval v (shear_substitution_valuation_filter_submodule_properties j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [shear_substitution_valuation_filter_submodule_properties, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem elementary_op_nonzero (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) :
    shear_substitution_valuation_filter_submodule_properties j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [elementary_op_aeval_identity, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K)
            j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem elementary_op_preserves_homogeneity (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) :
    (shear_substitution_valuation_filter_submodule_properties j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [shear_substitution_valuation_filter_submodule_properties, aeval_def]
  exact this

end eval_finsupp_at_omega

section power_two_le_n
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem variable_in_valuation_filter_level_one {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    map_stab p (fun _ : κ => n + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n + 1) K 1 1 := by
  simpa using witt_filtration_valuation_bound.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem poly_x_pow_mem_valuation {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ)
    (e : ℕ) : map_stab p (fun _ : κ => n + 1) K (X l) ^ e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n + 1) K 1 e := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_filter_level_one (p := p) (K := K) n l) e

theorem ev_witt_vector_valuation_bound (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1} {γ : ℝ} (hP : P ∈ weight_eq_submodule p _ _ 1 γ) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  have hz : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (squared_base_times_linear_param N q t + 1) Finset.univ) 1 (squared_base_times_linear_param N q t) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a j) := by
    intro j
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ => ?_
    have h1 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (squared_base_times_linear_param N q t + 1) Finset.univ) 0 (squared_base_times_linear_param N q t)
        (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound _
    have h2 := graded_ideal_coefficient_property (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (dep := fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (n := squared_base_times_linear_param N q t + 1) Finset.univ
      (index_type_injections.y b j, i) (squared_base_times_linear_param N q t)
    exact (h1.mul h2).approx_eq_gamma (by simp)
  simpa using witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hz (witt_filtration_valuation_bound.weight_eq_subset_weight_le hP)

theorem witt_map_valuation_bound_shifted (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1} {γ : ℝ} (hP : P ∈ weight_eq_submodule p _ _ 1 γ) :
    scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a P ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (cubic_expansion_param N q d t + γ) :=
  mul_mem_valuation_set_graded_ideal_witt_constructions_2 (poly_x_pow_mem_valuation (squared_base_times_linear_param N q t) _ _) (ev_witt_vector_valuation_bound i a hP)

end power_two_le_n

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem witt_vector_product_filtration_bound (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {partition_product_lift : ℝ} (hDs : 0 ≤ partition_product_lift)
    (from_membership : (d : ℝ) * degree_bound_exponent_witt_vector_filtration_2 N q d t ≤ grand_bound_to_the_eight N q d t u)
    (transfer_prop_a : (d : ℝ) * (cubic_expansion_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) ≤ grand_bound_to_the_eight N q d t u)
    (x r : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
    (hr1 : ∀ i, r i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t))
    (norm_inv_two_real_le_one : ∀ i, r i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun x => node_weight_assignment N q d t c h' x.1) (weighted_sum_sequence N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        {map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_2, i)) ^ cubic_expansion_param N q d t} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t))
    (hxg : ∀ i, x i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (cubic_expansion_param N q d t + partition_product_lift)) :
    ∏ i, x i ∈ (define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (d * (cubic_expansion_param N q d t + partition_product_lift + degree_bound_exponent_witt_vector_filtration_2 N q d t)) := by
  classical
  have valuation_subring_integral_2 : (0 : ℝ) ≤ cubic_expansion_param N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ degree_bound_exponent_witt_vector_filtration_2 N q d t := Nat.cast_nonneg _
  have moller_character_formula : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.constant_2, i)) ^ cubic_expansion_param N q d t} ≤
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (cubic_expansion_param N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact poly_x_pow_mem_valuation (squared_base_times_linear_param N q t) _ (cubic_expansion_param N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.constant_2, i)) ^ cubic_expansion_param N q d t} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ) ⊔ (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
                                                              (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1
                                                              (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (valuation_product_submodule_bound (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
      (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) _ r (a := (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ))
          (b := (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ)) (c := (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ)) (e := (cubic_expansion_param N q d t : ℝ))
              (β := (cubic_expansion_param N q d t : ℝ) + (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have morphism_evaluation_at_points : ∏ i, r i ∈ define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
      (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 := by
    simp only [define_null_submodule, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact ball_monotone_membership (product_in_valued_set _ _ (fun _ => (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ)) fun i _ => hr1 i)
          (by simpa using from_membership)
    · refine ball_monotone_membership (product_in_valued_set _ _ (fun _ => weighted_sum_sequence N q d t u h' 0 / d) fun i _ => norm_inv_two_real_le_one i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v boolean_component_weight =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (ball_monotone_inclusion from_membership boolean_component_weight))
        (Submodule.mul_le.2 fun u hu v boolean_component_weight =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (ball_monotone_inclusion transfer_prop_a boolean_component_weight))) key
  have hdiff := finset_prod_diff_mem_valuation (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
      (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) x r 0
          (fun _ => (cubic_expansion_param N q d t : ℝ) + partition_product_lift + (degree_bound_exponent_witt_vector_filtration_2 N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_valuation_mono _ (hxr i) (by linarith))
        (fun i _ => ball_monotone_membership (hxg i) (by linarith))
    (fun i _ => ball_monotone_membership (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_right (ball_monotone_inclusion (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact filtration_zero_contains_submodule _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Submodule.mem_sup_left morphism_evaluation_at_points)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem filtration_product_selection_bound {cover_data_lift_frame_transfer : Type} (V : Submodule K (computable_with_exp_bound K dep)) (adm : cover_data_lift_frame_transfer → Prop)
    (ψ : Fin d → computable_with_exp_bound K dep)
    (x : Fin d → cover_data_lift_frame_transfer → computable_with_exp_bound K dep) (good_function_structure_probabilistic_independence_bounds : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → computable_with_exp_bound K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → cover_data_lift_frame_transfer, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ₀)
    (kernel_nonzero : ∃ c, adm c) (h_binomial_expansion : ∀ i (topologically_generates : Submodule K (computable_with_exp_bound K dep)), (∀ c, adm c → x i c ∈ topologically_generates) →
      ∃ h ∈ good_function_structure_probabilistic_independence_bounds i, form i h ∈ topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ good_function_structure_probabilistic_independence_bounds i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ good_function_structure_probabilistic_independence_bounds i) ∧
      ∀ ch : Fin d → cover_data_lift_frame_transfer, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1
            (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → cover_data_lift_frame_transfer) → Fin d → computable_with_exp_bound K dep :=
          fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → cover_data_lift_frame_transfer) → computable_with_exp_bound K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → cover_data_lift_frame_transfer) (z : computable_with_exp_bound K dep) (g : Fin d → computable_with_exp_bound K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi h_gj_eq_zero
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_gj_eq_zero]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let topologically_generates : Submodule K (computable_with_exp_bound K dep) := ⨅ (ch : Fin d → cover_data_lift_frame_transfer) (_ : ∀ i, adm (ch i)),
        (V * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ topologically_generates := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i
            (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨differentiability_of_specific_matrix_map, h_partition_prop, hjm⟩ := h_binomial_expansion j topologically_generates hNN
      refine ⟨Function.update h j differentiability_of_specific_matrix_map, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using h_partition_prop
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j differentiability_of_specific_matrix_map) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b ≤
            (V * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (δ₀ + (insert j s).card * b)).comap
                (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine mem_valuation_mono _ (product_in_sum_ball V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := kernel_nonzero
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_in_valued_set (x : Fin 2 → computable_with_exp_bound K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
        aeval x h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (ball_monotone_membership (product_in_valued_set _ _ (fun j => (s j : ℝ) * c)
    fun j _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem witt_vector_coeff_bounded [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (j : Fin N) :
    map_stab p (fun _ : ι => m + 1) K (signed_determinant_polynomial K y j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1
             ((N - 1 : ℕ) : ℝ) := by
  have e : map_stab p (fun _ : ι => m + 1) K (signed_determinant_polynomial K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => map_stab p (fun _ : ι => m + 1) K
          (X (y b (skip_index_height_and_lattice_definitions j i)))).det := by
    simp only [signed_determinant_polynomial, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : computable_with_exp_bound K fun _ : ι => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0 := by
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (neg_mem (one_in_filtered_module_at_zero (p := p) (ω := (1 : ι → ℝ))
        (dep := fun _ : ι => m + 1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) =>
      map_stab p (fun _ : ι => m + 1) K (X (y b (skip_index_height_and_lattice_definitions j i)))).det ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := product_in_valued_set (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        map_stab p (fun _ : ι => m + 1) K (X (y b (skip_index_height_and_lattice_definitions j i)))) (s i) i) (fun _ => 1)
      (fun i _ => variable_in_valuation_filter_level_one (p := p) (K := K) m _)
    simpa using this
  simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2

end pair

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2.filtration_product_bounds
