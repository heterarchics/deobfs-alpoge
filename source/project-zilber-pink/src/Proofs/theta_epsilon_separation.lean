module
public import Proofs.graded_witt_derivations
public import Proofs.torsion_saturation_derivations

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev bounded_prime_predicate (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem variable_in_kernel_ideal {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ bounded_prime_predicate K y :=
  (supported_eq_range_rename _).ge ((AlgHom.mem_range _).2 ⟨X ⟨u, h⟩, rename_X _ _⟩)

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (bounded_prime_predicate K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, variable_in_kernel_ideal h⟩

variable (K) in
def ε (y : σ) : Polynomial (bounded_prime_predicate K y) →ₐ[bounded_prime_predicate K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem theta_sends_Xy_to_X : θ K y (X y) = Polynomial.X := by simp [θ]

theorem theta_maps_variable_to_constant {u : σ} (h : u ≠ y) :
    θ K y (X u) = Polynomial.C ⟨X u, variable_in_kernel_ideal h⟩ := by simp [θ, h]

theorem theta_on_ideal_element (a : bounded_prime_predicate K y) : θ K y a = Polynomial.C a := by
  let ι : MvPolynomial {u // u ≠ y} K →ₐ[K] bounded_prime_predicate K y := (rename Subtype.val).codRestrict _
    fun b => (supported_eq_range_rename _).ge (AlgHom.mem_range_self _ b)
  have key : (θ K y).comp (rename Subtype.val) = Polynomial.CAlgHom.comp ι := algHom_ext fun u => by
    rw [AlgHom.comp_apply, rename_X, theta_maps_variable_to_constant u.2]
    exact congrArg Polynomial.C (Subtype.ext (rename_X _ _).symm)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 ((supported_eq_range_rename _).le a.2)
  obtain rfl : ι b = a := Subtype.ext hb
  exact DFunLike.congr_fun key b

omit [DecidableEq σ] in
theorem epsilon_maps_polynomial_X : ε K y Polynomial.X = X y := by simp [ε]

omit [DecidableEq σ] in
theorem epsilon_maps_constant (a : bounded_prime_predicate K y) : ε K y (Polynomial.C a) = a := by simp [ε]

theorem epsilon_theta_left_inverse (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  refine DFunLike.congr_fun (f := ((ε K y).restrictScalars K).comp (θ K y)) (g := AlgHom.id K _)
    (algHom_ext fun u => ?_) Q
  by_cases h : u = y
  · subst h; exact (congrArg (ε K u) theta_sends_Xy_to_X).trans epsilon_maps_polynomial_X
  · exact (congrArg (ε K y) (theta_maps_variable_to_constant h)).trans (epsilon_maps_constant _)

theorem theta_epsilon_right_inverse (f : Polynomial (bounded_prime_predicate K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on with
  | C a => rw [epsilon_maps_constant, theta_on_ideal_element]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, epsilon_maps_polynomial_X, theta_sends_Xy_to_X]

theorem theta_commutes_with_derivative_hasse_derivative_conjugation_saturation_3 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.derivative_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P u hP =>
    by_cases h : u = y
    · subst h; simp [hP, Polynomial.derivative_mul, theta_sends_Xy_to_X]; ring
    · simp [hP, Polynomial.derivative_mul, theta_maps_variable_to_constant h, pderiv_X_of_ne h, mul_comm]

theorem monomial_erase_in_ideal (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ bounded_prime_predicate K y := by
  refine mem_supported.2 fun u hu => ?_
  obtain ⟨d, hd, hu⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem theta_monomial_formula_hasse_derivative_conjugation_saturation_3 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_in_ideal a c⟩ := by
  refine (congrArg (θ K y) ?_).trans (theta_epsilon_right_inverse _)
  rw [ε, Polynomial.aeval_monomial, X_pow_eq_monomial]
  show monomial a c = monomial (a.erase y) c * monomial (Finsupp.single y (a y)) 1
  rw [monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_of_single_finsupp (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    degree_2 p ω (Finsupp.single v k) = k * (ω v.1.1 * dvd_map p v) := by
  simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomial_in_weighted_type {a : spanning_communicator_condition dep} {γ : ℝ} (h : degree_2 p ω a = γ) (c : K) :
    monomial a c ∈ weight_eq_submodule p dep K ω γ := by
  classical
  exact mem_gr_bner_basis_criterion.2 fun b hb => by
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb); exact h

omit [DecidableEq ι] in
theorem product_in_weighted_set {κ : Type} (s : Finset κ) {f : κ → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_eq_submodule p dep K ω (g i)) : ∏ i ∈ s, f i ∈ weight_eq_submodule p dep K ω (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact monomial_in_weighted_type (a := 0) (map_zero _) 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact mem_set5_mul_add_grade (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [DecidableEq ι] in
theorem det_in_weighted_set {n : ℕ} {M : Matrix (Fin n) (Fin n) (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ weight_eq_submodule p dep K ω (r i - c k)) : M.det ∈ weight_eq_submodule p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := product_in_weighted_set Finset.univ fun i _ => h (s i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp s r, ← Finset.sum_sub_distrib] at hs
  rw [Units.smul_def]; exact zsmul_mem hs _

theorem coeff_weight_bound_hasse_derivative_conjugation_saturation_3 {y : tree_node_tree_pullback_submodule dep} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_eq_submodule p dep K ω (γ - k * (ω y.1.1 * dvd_map p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [theta_monomial_formula_hasse_derivative_conjugation_saturation_3, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_in_weighted_type ?_ _
    rw [eq_sub_iff_add_eq, ← hk, ← weight_of_single_finsupp, ← total_degree_add, Finsupp.erase_add_single]
    exact mem_gr_bner_basis_criterion.1 h a ha
  · exact zero_mem _
end degree

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
