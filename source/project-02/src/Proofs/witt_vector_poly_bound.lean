import Proofs.witt_vector_eval_divisibility
import Proofs.graded_subgroup_teichmuller
import Proofs.witt_vector_filtration_2

noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework.polynomial_data_structure (graded_subgroup_construction witt_vector_coefficient_valuation_bounds)

namespace main_polar_statement

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def witt_vector_poly_bound (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (computable_with_exp_bound K (constant_succ ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω (lam * p ^ j / p ^ m)

theorem mem_ball_mono {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K (constant_succ ι m)} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

theorem witt_vector_poly_bound.mono {ω : ι → ℝ} {lam h_poly_witness : ℝ} {x : WittVector p (computable_with_exp_bound K (constant_succ ι m))}
    (h : witt_vector_poly_bound p K ι m ω lam x) (hle : lam ≤ h_poly_witness) : witt_vector_poly_bound p K ι m ω h_poly_witness x := fun j hj =>
  mem_ball_mono (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem witt_vector_poly_bound.mul (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (computable_with_exp_bound K (constant_succ ι m))}
    (is_homogeneous_2 : 0 ≤ lam) (h_mu_bound_2 : 0 ≤ mu) (hx : witt_vector_poly_bound p K ι m ω lam x) (hy : witt_vector_poly_bound p K ι m ω mu y) :
    witt_vector_poly_bound p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (constant_succ ι m) m ω hω).1 x y lam mu is_homogeneous_2 h_mu_bound_2 hx hy j hj).1

theorem witt_vector_poly_bound.add (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (computable_with_exp_bound K (constant_succ ι m))}
    (is_homogeneous_2 : 0 ≤ lam) (h_mu_bound_2 : 0 ≤ mu) (hx : witt_vector_poly_bound p K ι m ω lam x) (hy : witt_vector_poly_bound p K ι m ω mu y) :
    witt_vector_poly_bound p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (constant_succ ι m) m ω hω).1 x y lam mu is_homogeneous_2 h_mu_bound_2 hx hy j hj).2.1

theorem witt_vector_poly_bound.sub_2 (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (computable_with_exp_bound K (constant_succ ι m))}
    (is_homogeneous_2 : 0 ≤ lam) (h_mu_bound_2 : 0 ≤ mu) (hx : witt_vector_poly_bound p K ι m ω lam x) (hy : witt_vector_poly_bound p K ι m ω mu y) :
    witt_vector_poly_bound p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (constant_succ ι m) m ω hω).1 x y lam mu is_homogeneous_2 h_mu_bound_2 hx hy j hj).2.2

theorem witt_vector_poly_bound.const (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    witt_vector_poly_bound p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (constant_succ ι m) m ω hω).2.2.1 c j

theorem witt_vector_poly_bound.teichm_ller_lift (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    witt_vector_poly_bound p K ι m ω (ω l) (teichm_ller_lift p (constant_succ ι m) K l) :=
  (hW p K (constant_succ ι m) m ω hω).2.2.2 l rfl

theorem witt_vector_poly_bound.trunc_mk_coeff1 (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam) {c : computable_with_exp_bound K (constant_succ ι m)}
    (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω (lam / p ^ m)) : witt_vector_poly_bound p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (constant_succ ι m) m ω hω).2.1 c lam is_homogeneous_2 hc

omit [Fact p.Prime] in
theorem witt_vector_poly_bound.poly_bound_coeff_zero {lam : ℝ} {x : WittVector p (computable_with_exp_bound K (constant_succ ι m))} (h : witt_vector_poly_bound p K ι m ω lam x) :
    x.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem witt_vector_poly_bound.pow (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam)
    {x : WittVector p (computable_with_exp_bound K (constant_succ ι m))} (hx : witt_vector_poly_bound p K ι m ω lam x) (n : ℕ) :
    witt_vector_poly_bound p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := witt_vector_poly_bound.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) is_homogeneous_2 hx

theorem witt_vector_poly_bound.finprod_2 (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (computable_with_exp_bound K (constant_succ ι m))) (hf : ∀ i ∈ s, witt_vector_poly_bound p K ι m ω lam (f i)) :
    witt_vector_poly_bound p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := witt_vector_poly_bound.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω is_homogeneous_2 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem inverse_poly_bound [CharP K p] (hInv : graded_subgroup_construction) (y : WittVector p (computable_with_exp_bound K (constant_succ ι m))) :
    ∃ w : WittVector p (computable_with_exp_bound K (constant_succ ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → witt_vector_poly_bound p K ι m ω lam y →
        witt_vector_poly_bound p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (constant_succ ι m) m y
  exact ⟨w, h1, fun ω lam is_homogeneous_2 hω hy j hj => h2 ω lam is_homogeneous_2 hω hy j hj⟩

end Algebra

section section_scope_7
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev graded_lex_index (y : ι) : tree_node_tree_pullback_submodule (constant_succ ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem frobenius_twist_pow_monomial (y : ι) (N : ℕ) :
    map_stab p (constant_succ ι m) K (X y) ^ N =
      monomial (Finsupp.single (graded_lex_index ι m y) (p ^ m * N)) 1 := by
  have h : map_stab p (constant_succ ι m) K (X y) = X (graded_lex_index ι m y) ^ p ^ m := by
    simp [map_stab, teichm_ller_lift, constant_succ, graded_lex_index]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem evaluation_single_finsupp_shear_substitution_decomposition [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    degree_2 p ω (Finsupp.single (graded_lex_index ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_single, nsmul_eq_mul]
  simp only [monomial_weight, constant_succ, graded_lex_index]
  push_cast
  field_simp
  ring

theorem valuation_of_generator_in_set (ω : ι → ℝ) (y : ι) : map_stab p (constant_succ ι m) K (X y) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω (ω y) := by
  have h := frobenius_twist_pow_monomial (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), evaluation_single_finsupp_shear_substitution_decomposition]
  simp

theorem valuation_power_factor_subtraction (y : ι) (N : ℕ) {Q R : computable_with_exp_bound K (constant_succ ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = map_stab p (constant_succ ι m) K (X y) ^ N * R) (hmem : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω γ) :
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K ω (γ - N * ω y) := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (graded_lex_index ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, frobenius_twist_pow_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have total_coeff_degree : degree_2 p ω (Finsupp.single (graded_lex_index ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [add_is_additive, evaluation_single_finsupp_shear_substitution_decomposition] at total_coeff_degree
  show degree_2 p ω a ≤ γ - N * ω y
  linarith

end section_scope_7

end main_polar_statement
end bounded_height_framework.Flat.One
