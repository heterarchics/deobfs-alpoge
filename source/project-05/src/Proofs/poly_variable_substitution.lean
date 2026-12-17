module
public import Proofs.divided_power_submodule
public import Proofs.saturation_derivation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev twisted_all_steps_in_complement (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem X_mem_supported_away {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ twisted_all_steps_in_complement K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (twisted_all_steps_in_complement K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, X_mem_supported_away h⟩

variable (K) in
def ε (y : σ) : Polynomial (twisted_all_steps_in_complement K y) →ₐ[twisted_all_steps_in_complement K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem theta_sends_Xy_to_X : θ K y (X y) = Polynomial.X := by simp [θ]

theorem theta_sends_Xu_to_C {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, X_mem_supported_away h⟩ := by simp [θ, h]

theorem theta_sends_subalgebra_to_C (a : twisted_all_steps_in_complement K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact theta_sends_Xu_to_C hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem eval_var_eq_X : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem eval_const_eq_id (a : twisted_all_steps_in_complement K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem eval_theta_inverse (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (theta_sends_subalgebra_to_C (algebraMap K (twisted_all_steps_in_complement K y) c))).trans (eval_const_eq_id _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, theta_sends_Xy_to_X, eval_var_eq_X]
    · rw [theta_sends_Xu_to_C h, eval_const_eq_id]

theorem theta_eval_inverse (f : Polynomial (twisted_all_steps_in_complement K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, eval_const_eq_id, eval_var_eq_X, theta_sends_subalgebra_to_C, theta_sends_Xy_to_X]

theorem theta_commutes_with_derivative_hasse_derivative_conjugation_saturation_2 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (twisted_all_steps_in_complement K y) c) := theta_sends_subalgebra_to_C (algebraMap K (twisted_all_steps_in_complement K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, theta_sends_Xy_to_X, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [theta_sends_Xu_to_C h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem monomial_erase_in_subring (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ twisted_all_steps_in_complement K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (X_mem_supported_away ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem theta_monomial_formula_hasse_derivative_conjugation_saturation_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_in_subring a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, theta_sends_Xy_to_X, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact theta_sends_subalgebra_to_C ⟨_, monomial_erase_in_subring a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem witt_vector_single_valuation (v : tree_node_tree_pullback_submodule dep) (k : ℕ) : dual_vector_sum_formula p ω (Finsupp.single v k) = k * (ω v.1.1 * monomial_weight p v) := by
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomial_in_weight_space {a : grid_index_type dep} {γ : ℝ} (h : dual_vector_sum_formula p ω a = γ) (c : K) : monomial a c ∈ weight_eq_submodule p dep K ω γ := by
  classical
  refine mem_valuation_set_iff_val_eq.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem prod_in_weight_space {κ : Type} (s : Finset κ) {f : κ → computable_with_exp_bound K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_eq_submodule p dep K ω (g i)) : ∏ i ∈ s, f i ∈ weight_eq_submodule p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomial_in_weight_space (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem det_in_weight_space {n : ℕ} {M : Matrix (Fin n) (Fin n) (computable_with_exp_bound K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ weight_eq_submodule p dep K ω (r i - c k)) : M.det ∈ weight_eq_submodule p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prod_in_weight_space _ fun i _ => h (s i) i) _

theorem coeff_weight_bound_hasse_derivative_conjugation_saturation_2 {y : tree_node_tree_pullback_submodule dep} {Q : computable_with_exp_bound K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (γ - k * (ω y.1.1 * monomial_weight p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [theta_monomial_formula_hasse_derivative_conjugation_saturation_2, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_in_weight_space ?_ _
    rw [← mem_valuation_set_iff_val_eq.1 h a ha, ← hk, ← witt_vector_single_valuation, eq_sub_iff_add_eq, ← weighted_sum_additive_in_finsupp, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
