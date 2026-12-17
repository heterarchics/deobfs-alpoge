import Proofs.basis_index_decay_formula
import Proofs.filtration_submodule_def
import Auxiliary.witt_teichmuller_twist

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def real_weight_function_witt_vector_weight_filtration (n k : ℕ) (τ : ι → ℝ) : index_type_v1 ι φ s → ℝ
  | Sum.inl l => sum_lo_sq_times n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def constant_degree_element (n : ℕ) (hn : 0 < n) : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) := ⟨(zero_label, 0), hn⟩

def nat_weight_function (n k : ℕ) (τ : ι → ℝ) : index_type_v1 ι φ s → ℕ
  | Sum.inl l => sum_lo_sq_times n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def indicator_at_offset (n k : ℕ) (τ : ι → ℝ) (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) => nat_weight_function n k τ v.1.1 * p ^ v.1.2) a

def matrix_step_filtration_foundations (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ a)) (F.coeff a)

def def_witt_frobenius_twist_scaled (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  matrix_step_filtration_foundations p K n k hn τ (p ^ (n - 1) * E) F

def witt_vector_indeterminate (n : ℕ) : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(zero_label, j), h.2⟩ else 0

def def_witt_binomial_series (n ceil_t_pow : ℕ) : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((ceil_t_pow + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * witt_vector_indeterminate
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def def_witt_algebra_eval_map (n k : ℕ) (τ : ι → ℝ) : computable_with_exp_bound K (fun _ : ι => n) →ₐ[K] computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * def_witt_binomial_series p K n
      (sum_lo_sq_times n k τ l))

def degree_bound_with_growth (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(count_bound_formula n k : ℝ) * γ j⌉₊ + n * k

def def_witt_polynomial_power (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
    ι => n :=
  fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def combined_aeval_witt (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    tree_lift_data p (index_type_v2 κ φ s) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n) :=
  fun i => aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (generic_polynomial_assignment n k τ ρ u i)
def witt_power_of_variable (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n :=
  fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (variable_index_mapping s j f))) ^ g j f
end

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def support_bounded_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  restrictSupport K {a | indicator_at_offset p n k τ a ≤ N}
def support_exact_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  restrictSupport K {a | indicator_at_offset p n k τ a = N}
open Classical in
def specialized_aeval (n : ℕ) (hn : 0 < n) : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) →ₐ[K] computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  aeval fun v => if v = constant_degree_element n hn then 1 else X v
def right_component_weight : index_type_v1 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def variable_power_element (n : ℕ) (hn : 0 < n) : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) := X (constant_degree_element n hn) ^ p ^ (n - 1)
def modified_weight_function_witt_vector_weight_filtration (n : ℕ) : tree_lift_data p (index_type_v1 ι φ s) (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + witt_vector_indeterminate p K n
  | l => teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K l
end

def degree_bound_coefficient_witt_vector_weight_filtration (n k : ℕ) : ℕ := 3 * count_bound_formula n k * k ^ 3

def prop_witt_twist_properties : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)),
  (F ∈ support_bounded_submodule p K n k τ N → G ∈ support_bounded_submodule p K n k τ N' → matrix_step_filtration_foundations p K n k hn τ (N + N') (F * G) =
      matrix_step_filtration_foundations p K n k hn τ N F * matrix_step_filtration_foundations p K n k hn τ N' G) ∧
  matrix_step_filtration_foundations (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (constant_degree_element n hn) ^ N' ∧
  matrix_step_filtration_foundations p K n k hn τ N (F + G) = matrix_step_filtration_foundations p K n k hn τ N F + matrix_step_filtration_foundations p K n k hn τ N G ∧
  (∀ c : K, matrix_step_filtration_foundations p K n k hn τ N (c • F) = c • matrix_step_filtration_foundations p K n k hn τ N F) ∧
  (F ∈ support_bounded_submodule p K n k τ N → matrix_step_filtration_foundations p K n k hn τ N F ∈ support_exact_submodule p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (right_component_weight (ι := ι) (φ := φ) (s := s)) d →
      matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K right_component_weight d) ∧
  (∀ E : ℕ, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) E ↔ F ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ support_exact_submodule p K n k τ N → matrix_step_filtration_foundations p K n k hn τ N (specialized_aeval K n hn G) = G)

def prop_witt_eval_map_properties : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : computable_with_exp_bound K (fun _ : ι => n)),
  def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (constant_degree_element n hn) = 0} ∧
  def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K right_component_weight 0 ∧
  (∀ d e : ℝ, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (sum_lo_sq_times n k τ l : ℝ)) e →
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) (e + (n - 1) * d) ∧
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ
      (map_stab p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    map_stab p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → index_type_v1 ι φ s) U))

def prop_witt_binomial_coeff_bound : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (ceil_t_pow : ℕ), ∀ j < n,
  (def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow).coeff j ∈ support_bounded_submodule p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : grid_index_type (fun _ : index_type_v1 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = zero_label ∧ 0 < v.1.2}

def prop_witt_mul_support : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def prop_witt_main_approximation : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    def_witt_algebra_eval_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (def_witt_polynomial_power p n u g j f * A) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k)
        (def_witt_algebra_eval_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (def_witt_polynomial_power p n u g j f * A)) ∈
      (Submodule.span _ {witt_power_of_variable (s := s) p n g j f} ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k)
          (combined_aeval_witt (s := s) p n k τ ρ u)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def prop_witt_unit_decomposition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι φ s => n),
    α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧
    1 = variable_power_element p _ n hn ^ a * α + map_stab p _ _ (X (nonzero_label j f 0)) ^ G * β +
      ((combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def prop_witt_coeff_power_identity : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : index_type_v2 κ φ s),
  ((combined_aeval_witt (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _) (generic_polynomial_assignment n k τ ρ u i)) ∧
    ((combined_aeval_witt (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k)
        (combined_aeval_witt (s := s) p n k τ ρ u)

def nonarchimedean_root_bounds : Prop := prop_witt_twist_properties → prop_witt_eval_map_properties → prop_witt_coeff_power_identity → prop_witt_main_approximation

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem verschiebung_iterate_coeff_below (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact verschiebung_iterate_coeff_below x (by omega)

theorem witt_vector_verschiebung_power_decomposition [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := witt_vector_verschiebung_power_decomposition x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem witt_vector_truncate_verschiebung_power_zero [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := witt_vector_verschiebung_power_decomposition x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, verschiebung_iterate_coeff_below y i.2]
  simp

end lifted_filtration_polynomial_filtration

section binomial
variable {A : Type*} [CommRing A]

theorem theorem_nilpotent_binomial_inverse {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have eval_sum_result : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one eval_sum_result.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have recurrence_eq : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have reduce_polynomial_identity_to_S : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← recurrence_eq k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, reduce_polynomial_identity_to_S, ih]

end binomial

end bounded_height_framework.E.diophantine_approximation_main_5

end

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section holds

theorem theorem_witt_truncate_eval_congruence {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : tree_lift_data p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : computable_with_exp_bound K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem witt_ev_composition {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_dep : ι' → ℕ} (z : tree_lift_data p ι' K)
    (R : tree_lift_data p ι (computable_with_exp_bound K h_dep)) (P : computable_with_exp_bound K dep) :
    ev K h_dep z (ev K dep R P) = ev K dep (tree_lift_data.map (ev K h_dep z).toRingHom R) P := by
  change (ev K h_dep z).comp (aeval fun v : tree_node_tree_pullback_submodule dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, tree_lift_data.map, WittVector.map_coeff]
  rfl

end holds

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem theorem_witt_frobenius_truncation_property [CharP K p] {n : ℕ} (x : tree_lift_data p (index_type_v1 ι φ s) K) (hx : (x zero_label).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x zero_label) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x zero_label).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
      (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [witt_vector_indeterminate, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [witt_vector_indeterminate, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [witt_vector_indeterminate, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, witt_vector_truncate_verschiebung_power_zero]

theorem wit_truncate_unit_factorization [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : tree_lift_data p (index_type_v1 ι φ s) K)
    (hx : (x zero_label).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p K n
            (sum_lo_sq_times n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x zero_label) ^ sum_lo_sq_times n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := theorem_witt_frobenius_truncation_property (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((sum_lo_sq_times n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : index_type_v1 ι φ s => n) x).toRingHom
        (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [def_witt_binomial_series, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact theorem_nilpotent_binomial_inverse hmn _

end scale

end bounded_height_framework.E.diophantine_approximation_main_5

end

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem null_monotone_in_index_witt_vector_weight_filtration {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end bounded_height_framework.E.diophantine_approximation_main_5

end

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem constant_coeff_power_identity_witt_vector_weight_filtration {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (teichm_ller_lift p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      map_stab p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (computable_with_exp_bound K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (computable_with_exp_bound K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (teichm_ller_lift p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((map_stab p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (computable_with_exp_bound K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (teichm_ller_lift p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, map_stab]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem finsupp_weight_single_eq_one {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : tree_node_tree_pullback_submodule (fun _ : σ => m + 1))
    (boolean_component_weight : v.1.2 = 0) : degree_2 p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, boolean_component_weight, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coefficient_power_membership_holds : prop_witt_coeff_power_identity := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  have scaled_eval_bound := constant_coeff_power_identity_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (generic_polynomial_assignment (s := s) n k τ ρ u i)
  refine ⟨scaled_eval_bound, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have scaled_k_pow8_eq : 1 ≤ scaled_k_pow8 k := by
    have z_sub_x_ne_zero := Nat.one_le_pow 8 k hk
    unfold scaled_k_pow8
    omega
  let v : tree_node_tree_pullback_submodule (fun _ : index_type_v2 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v2 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := finsupp_weight_single_eq_one (σ := index_type_v2 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast scaled_k_pow8_eq
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_coeff_at_X, Nat.add_sub_cancel]
    rfl

end bounded_height_framework.E.diophantine_approximation_main_5

end
