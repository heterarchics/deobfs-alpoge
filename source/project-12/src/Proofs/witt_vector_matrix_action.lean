module
public import Proofs.derivative_constraint_submodule
public import Proofs.witt_vector_divisibility_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrix_family_A (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def param_matrix (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem matrix_family_inverse (A : Type) [CommRing A] (v : Fin 3) : matrix_family_A A v * param_matrix A v = 1 := by
  fin_cases v
  · simp [matrix_family_A, param_matrix]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_family_A, param_matrix]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_family_A, param_matrix]

theorem witt_vector_matrix_action {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    valuation_weight_filtration.base_tag_true (matrix_family_A (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [matrix_family_A, valuation_weight_filtration.base_tag_true, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem ring_hom_witt_map {S : Type} [CommRing S] [Algebra K S] (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    main_hypothesis_structure_valuation_geometric_conditions_2.map φ (sig_pair_from_fin3 p K m v e) = valuation_weight_filtration.base_tag_true (matrix_family_A (WittVector p K) v)
      ![main_hypothesis_structure_valuation_geometric_conditions_2.map φ (teichm_ller_lift p _ K) 1 ^ e * main_hypothesis_structure_valuation_geometric_conditions_2.map φ (teichm_ller_lift p _ K) 2, main_hypothesis_structure_valuation_geometric_conditions_2.map φ (teichm_ller_lift p _ K) 0] := by
  rw [witt_vector_matrix_action]
  funext i
  fin_cases v <;> fin_cases i <;> simp [sig_pair_from_fin3, sig, main_hypothesis_structure_valuation_geometric_conditions_2.map]

variable (K m) in
def algebra_eval_extension : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] (computable_with_exp_bound K (const_fin_fun 3 (m + 1)))[X] :=
  aeval fun v => if v = canonical_index_one_zero m then Polynomial.X else Polynomial.C (X v)

theorem eval_x_recovers_poly (Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))) : (algebra_eval_extension K m Q).eval (X (canonical_index_one_zero m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [algebra_eval_extension]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, algebra_eval_extension, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem x_pow_divides_support_bound {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ algebra_eval_extension K m Q)
    {a : grid_index_type (const_fin_fun 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (canonical_index_one_zero m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (canonical_index_one_zero m) ^ M * R.eval (X (canonical_index_one_zero m)) := by
    rw [← eval_x_recovers_poly Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (canonical_index_one_zero m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev sieve_parameter_conditions : Type := FractionRing (computable_with_exp_bound K (const_fin_fun 3 (m + 1)))

variable (K m) in
def alg_hom_to_frac_poly : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] (sieve_parameter_conditions K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (sieve_parameter_conditions K m))).comp (algebra_eval_extension K m)

theorem alg_hom_eq_map (Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))) : alg_hom_to_frac_poly K m Q = (algebra_eval_extension K m Q).map (algebraMap _ (sieve_parameter_conditions K m)) := rfl

theorem x_pow_divides_alg_hom_bound {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ alg_hom_to_frac_poly K m Q)
    {a : grid_index_type (const_fin_fun 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (canonical_index_one_zero m) := by
  refine x_pow_divides_support_bound ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (sieve_parameter_conditions K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem map_coeff_zero_eq_phi {S : Type} [CommRing S] (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (l : Fin 3) :
    (main_hypothesis_structure_valuation_geometric_conditions_2.map φ (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem alg_hom_x_is_polynomial_x : alg_hom_to_frac_poly K m (X (canonical_index_one_zero m)) = Polynomial.X := by
  rw [alg_hom_eq_map, algebra_eval_extension, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem alg_hom_other_x_eval_nonzero {v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))} (boolean_component_weight : v ≠ canonical_index_one_zero m) : (alg_hom_to_frac_poly K m (X v)).eval 0 ≠ 0 := by
  rw [alg_hom_eq_map, algebra_eval_extension, aeval_X, ite_eq_right boolean_component_weight, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem support_bound_witt_vector [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (hP : valuation_weight_filtration.bounded_pole_structure (matrix_family_A (WittVector p K)) m μ₁ μ₂ T (rename (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : grid_index_type (const_fin_fun 2 (m + 1))) {a : grid_index_type (const_fin_fun 3 (m + 1))}
    (ha : a ∈ (ev K _ (sig_pair_from_fin3 p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (canonical_index_one_zero m) := by
  have : Infinite (sieve_parameter_conditions K m) := Infinite.of_injective _ (algebraMap K (sieve_parameter_conditions K m)).injective
  refine x_pow_divides_alg_hom_bound ?_ ha
  have kernel_nonzero_3 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) ≠ canonical_index_one_zero m :=
    fun l hl h => hl (congrArg (fun w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => w.1.1) h)
  rw [ev_map_commute, ring_hom_witt_map]
  refine divisibility_of_D_operator hP v (matrix_family_inverse _ v) he ?_ ?_ ?_ I
  · rw [map_coeff_zero_eq_phi]; exact alg_hom_x_is_polynomial_x
  · rw [map_coeff_zero_eq_phi]; exact alg_hom_other_x_eval_nonzero (kernel_nonzero_3 2 (by decide))
  · rw [map_coeff_zero_eq_phi]; exact alg_hom_other_x_eval_nonzero (kernel_nonzero_3 0 (by decide))

theorem valuation_weight_formula {d : ℕ} (I : grid_index_type (const_fin_fun d (m + 1))) : dual_vector_sum_formula p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [dual_vector_sum_formula, wt, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem singleton_weight_formula_matrix_witt_frobenius_action {d : ℕ} (i : Fin d) (a : grid_index_type (const_fin_fun d (m + 1))) :
    dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {i}) a =
      (Finsupp.weight (valuation_weight_filtration.weight_value_at p i) (a.mapDomain fun v : tree_node_tree_pullback_submodule (const_fin_fun d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [dual_vector_sum_formula, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [indicator_function_graded_ideal_witt_constructions, valuation_weight_filtration.weight_value_at, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [indicator_function_graded_ideal_witt_constructions, valuation_weight_filtration.weight_value_at, h]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action
