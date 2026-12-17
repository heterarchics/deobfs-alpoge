import Proofs.witt_vector_filtration_4
import Proofs.witt_vector_filtration_norm
import Proofs.witt_poly_reindex_coeff

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

structure matrix_step_function_data_structure (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (witt_vector_over_Zp p)
  num : β → MvPolynomial α (witt_vector_over_Zp p)
  ρ : κ → MvPolynomial α (witt_vector_over_Zp p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  n_positive : 0 < n
  derivation_recursive_formula : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  c_cube_le_k : c ^ 3 ≤ k'
  den_total_degree_le_n : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  h_degree_bound_15 : ∀ i, (ρ i).totalDegree ≤ N
  tau_bounds : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  den_pow_ne_zero : denominator_power_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) den ≠ 0
  T : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (α ⊕ β) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (α ⊕ β)
  torus_le_image_under_local_hom : ∀ F A, T (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .inl F * A) = pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .inl F * T A
  T_one : T 1 = denominator_power_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) den ^ n
  T_degree_bound : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω δ →
    T A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  witt_vanishing_implies : ∀ (b : ℕ) A, 1 ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b → vanishing_on_rational_points p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n den num A →
    denominator_power_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n b (rel p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (b + n * N * b : ℕ)
  main_theorem_statement_3 : pullback_compatibility p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  witt_structural_valuation_property : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2
  lift_poly_with_tau_coefficients : poly_eval_specialization

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

def coeff_zero_power : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α := (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α)

def numerator_witt_in_away : tree_lift_data p α D.Field := fun a =>
  WittVector.map (algebraMap (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) D.Field) (teichm_ller_lift p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a)

def inverse_denominator_witt : WittVector p D.Field := Ring.inverse (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away D.den)

def lift_to_away_den : tree_lift_data p (α ⊕ β) D.Field := Sum.elim D.numerator_witt_in_away fun l =>
    D.inverse_denominator_witt * witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away (D.num l)

def evaluation_hom_ext : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] D.Field := ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ D.lift_to_away_den

def matrix_image (b : ℝ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field :=
  witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) b

def kernel_eval_map : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field :=
  eigenform_submodule_witt_vector_valuation_filtration_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n D.k fun i => witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away (D.ρ i)

def chain_condition_witt_vector_filtration_main (𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.matrix_image D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D.k ∧
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D.k ∧
      q ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {D.evaluation_hom_ext P} * D.matrix_image D.k ⊔ (𝒞 a ⊔ D.kernel_eval_map) * D.matrix_image D.k ∧
      D.evaluation_hom_ext (P - localized_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.kernel_eval_map) * D.matrix_image D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.kernel_eval_map) * D.matrix_image D.k

def eval_map_composite : tree_lift_data p (Option (β ⊕ κ)) (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (teichm_ller_lift p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (extended_polynomial_system D.den D.num D.ρ i)

def choose_witness (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def degree_bound_polynomial_unit_cancellation (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def iterate_next (j : ℕ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  p_adic_null_submodule p D.n D.k' (extended_polynomial_system D.den D.num D.ρ) D.choose_witness D.degree_bound_polynomial_unit_cancellation D.τ D.bound j

def target_submodule_def : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool)) := evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n D.k' D.eval_map_composite

def algebra_map_alpha_to_triple : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n fun a => .inl (.inl a)

def algebra_map_sum_to_triple : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n .inl

def lipschitz_evaluation_step_threshold_formula : ℕ := (D.N + 2) * (D.k + 1)

def geometric_decay_bound (a : ℕ) : ℕ := D.lipschitz_evaluation_step_threshold_formula * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.lipschitz_evaluation_step_threshold_formula *
    (D.H + 2) ^ D.len

def exponent_bound_witt_vector_filtration_main : ℕ := 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len)

def scaled_exponent_bound : ℕ := D.n * D.exponent_bound_witt_vector_filtration_main

def submodule_weight_bounds (𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.kernel_eval_map) ^ ((D.H + 2) ^ a) * D.matrix_image (D.geometric_decay_bound a), ∀ Q : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ D.scaled_exponent_bound * y →
    D.algebra_map_alpha_to_triple Q ∈ (D.iterate_next (3 * a) ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (D.c ^ 2 : ℕ)

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace weak_weight_structure

theorem parameter_inequality_polynomial_parameter_bounds (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_infimum : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have norm_le_one_2 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_matroid_closure : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_degree_triple_prop : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_degree_triple_prop (Nat.le_mul_of_pos_right _ norm_le_one_2)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_matroid_closure) h_infimum
    _ = (s * h) ^ 10 := by ring

end weak_weight_structure

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

theorem D_c_at_least_four : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.derivation_recursive_formula]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem D_k_prime_bound : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.D_c_at_least_four
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.c_cube_le_k

theorem D_c_upper_bound :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.derivation_recursive_formula]
  exact weak_weight_structure.parameter_inequality_polynomial_parameter_bounds D.N D.n D.k D.t D.H D.len

theorem bound_decreasing_step {a : ℕ} (ha : a < D.len) :
    D.geometric_decay_bound (a + 1) + D.lipschitz_evaluation_step_threshold_formula * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.geometric_decay_bound a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold geometric_decay_bound
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem partial_sum_bound_witt_vector_filtration_main {a : ℕ} (ha : a ≤ D.len) :
    D.geometric_decay_bound a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.exponent_bound_witt_vector_filtration_main := by
  have hk : (D.N + 1) * D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by unfold lipschitz_evaluation_step_threshold_formula; nlinarith
  unfold geometric_decay_bound exponent_bound_witt_vector_filtration_main
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.lipschitz_evaluation_step_threshold_formula * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.lipschitz_evaluation_step_threshold_formula * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len +
          D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.lipschitz_evaluation_step_threshold_formula ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (D.len + 1) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := by ring

theorem D_k_times_power_le_at_len : (D.H + 2) ^ D.len * D.k ≤ D.geometric_decay_bound D.len := by
  have hk : D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by unfold lipschitz_evaluation_step_threshold_formula; nlinarith
  unfold geometric_decay_bound
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.lipschitz_evaluation_step_threshold_formula]
  exact Nat.mul_le_mul_left _ hk

theorem geometric_term_bound {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.lipschitz_evaluation_step_threshold_formula ≤
    D.exponent_bound_witt_vector_filtration_main := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold exponent_bound_witt_vector_filtration_main
  calc (D.H + 2) ^ (a + 1) * D.lipschitz_evaluation_step_threshold_formula ≤ (D.H + 2) ^ (2 * D.len) * D.lipschitz_evaluation_step_threshold_formula :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.lipschitz_evaluation_step_threshold_formula) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := by ring

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

private theorem evaluation_composition_with_inl : D.lift_to_away_den ∘ Sum.inl = D.numerator_witt_in_away := rfl

private theorem eval_constant_is_algebra_map (F : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : α => D.n) D.numerator_witt_in_away F = algebraMap _ D.Field F := by
  have h : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : α => D.n) D.numerator_witt_in_away =
      IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_coeff_at_X, IsScalarTower.coe_toAlgHom', numerator_witt_in_away, WittVector.map_coeff]
    simp [teichm_ller_lift, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem mv_poly_eval_witt_map_commute (P : MvPolynomial α (witt_vector_over_Zp p)) :
    witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away P =
      WittVector.map (algebraMap (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) D.Field)
          (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P) := by
  rw [witt_vector_eval_hom, witt_vector_eval_hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pull_inl_denominator_identity : pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n .inl D.coeff_zero_power = denominator_power_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_map_eval2_ghost (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [coeff_zero_power, map_pow, denominator_power_element, witt_vector_eval_hom, witt_vector_eval_hom, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem denominator_constant_term_nonzero : (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (D.lift_to_away_den ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [evaluation_composition_with_inl, mv_poly_eval_witt_map_commute, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.den_pow_ne_zero ?_
  rw [← pull_inl_denominator_identity, coeff_zero_power, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem denominator_inverse_relation : witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away D.den * D.inverse_denominator_witt = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.denominator_constant_term_nonzero)

theorem den_num_relation_witt_vector_filtration_main (l : β) :
    witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (D.lift_to_away_den ∘ .inl) D.den * D.lift_to_away_den (.inr l) =
        witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (D.lift_to_away_den ∘ .inl) (D.num l) := by
  rw [evaluation_composition_with_inl, show D.lift_to_away_den (.inr l) =
      D.inverse_denominator_witt * witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away (D.num l) from rfl,
    ← mul_assoc, denominator_inverse_relation, one_mul]

theorem pull_inl_eval_algebra_map (F : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) : D.evaluation_hom_ext (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [evaluation_hom_ext, (D.main_theorem_statement_3 Sum.inl Sum.inl_injective).2.2.1, evaluation_composition_with_inl, eval_constant_is_algebra_map]

theorem evaluation_injective_on_inl : Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : α => D.n) (D.lift_to_away_den ∘ .inl)) := by
  intro F G h
  rw [evaluation_composition_with_inl, eval_constant_is_algebra_map, eval_constant_is_algebra_map] at h
  exact IsFractionRing.injective _ _ h

theorem existence_of_filtered_submodule_chain (h : tower_existence_property p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field, D.chain_condition_witt_vector_filtration_main 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.lift_to_away_den D.inverse_denominator_witt D.denominator_inverse_relation fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

private theorem pull_inl_ghost_component (F : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) : D.algebra_map_sum_to_triple (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n .inl F) =
    D.algebra_map_alpha_to_triple F := by
  have h1 : pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun s => teichm_ller_lift p (fun _ : α ⊕ β => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl s)) F := rfl
  rw [algebra_map_sum_to_triple, algebra_map_alpha_to_triple, h1, bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.pull_eval_commutes]
  simp only [bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_map_ghost_component]
  rfl

private theorem rel_witt_map_evaluation (l : β) :
    WittVector.map (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n D.den D.num l) = D.eval_map_composite (some (.inl l)) := by
  simp only [rel, eval_map_composite, extended_polynomial_system, witt_vector_eval_hom, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_map_eval2_ghost,
        bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_map_ghost_component, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_dim_bound : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)}
    {Q : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b)
    (h : algebraMap _ D.Field D.coeff_zero_power ^ e * D.evaluation_hom_ext A = algebraMap _ D.Field Q) :
    D.algebra_map_alpha_to_triple D.coeff_zero_power ^ (e + D.n * (2 * b - 1)) * D.algebra_map_sum_to_triple (D.T A) -
      D.algebra_map_alpha_to_triple D.coeff_zero_power ^ (D.n * (2 * b)) * D.algebra_map_alpha_to_triple Q ∈
        D.target_submodule_def * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨d_a_param, hpd⟩ : ∃ d_a_param, pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) D.coeff_zero_power = d_a_param := ⟨_, rfl⟩
  have d_le_b : denominator_power_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (β := β) D.den = d_a_param := D.pull_inl_denominator_identity.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = d_a_param ^ e * A - pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have coeff_eval_eq : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ D.lift_to_away_den A' = 0 := by
    change D.evaluation_hom_ext A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.pull_inl_eval_algebra_map, D.pull_inl_eval_algebra_map, h, sub_self]
  have h_homogeneous_in_set : vanishing_on_rational_points p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n D.den D.num A' :=
    D.lift_poly_with_tau_coefficients p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β D.Field D.n D.den D.num D.lift_to_away_den A' D.n_positive D.evaluation_injective_on_inl
        D.denominator_constant_term_nonzero
      D.den_num_relation_witt_vector_filtration_main coeff_eval_eq
  have second_deriv_bound := D.main_theorem_statement_3 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_pull_weight : pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b :=
    second_deriv_bound.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have house_pow_le_pow_house : d_a_param ^ e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (e * D.N : ℕ) := by
    have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.norm_bounded_by_degree (β := β) D.n_positive D.den_total_degree_le_n) e
    rw [d_le_b] at this
    simpa [Nat.cast_mul] using this
  have mem_weight_le_submodule : A' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 house_pow_le_pow_house hA) ?_)
      (bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.poly_weight_monotone h_pull_weight ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.witt_vanishing_implies (2 * b) A' (by omega) mem_weight_le_submodule h_homogeneous_in_set
  rw [d_le_b] at hT
  have h_d_t_eq : D.T A' = d_a_param ^ e * D.T A - pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) Q * d_a_param ^ D.n := by
    have h_q_plus_one_bound : D.T (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) Q * d_a_param ^ D.n := by
      rw [← mul_one (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Sum.inl : α → α ⊕ β) Q), D.torus_le_image_under_local_hom, D.T_one, mul_one, d_le_b]
    rw [hA', map_sub, h_q_plus_one_bound, ← hpd, ← map_pow, D.torus_le_image_under_local_hom]
  have v_le_bound_expr : d_a_param ^ (e + D.n * (2 * b - 1)) * D.T A - d_a_param ^ (D.n * (2 * b)) * pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      d_a_param ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_d_t_eq, h2]
    ring
  have h_ideal_membership_2 : (evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (2 * b) (rel p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n D.den D.num)).map
      D.algebra_map_sum_to_triple.toLinearMap ≤ D.target_submodule_def :=
    ((D.main_theorem_statement_3 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.eval_map_composite (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.rel_witt_map_evaluation l]).trans (bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.witt_poly_trunc_monotone_in_level h_dim_bound _)
  have total_coeff_degree : ∀ c : ℝ, (weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c).map D.algebra_map_sum_to_triple.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.main_theorem_statement_3 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.algebra_map_sum_to_triple.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← v_le_bound_expr] at h1
  have h2 := mul_le_mul' h_ideal_membership_2 (total_coeff_degree _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.pull_inl_ghost_component,
    D.pull_inl_ghost_component] at h2
  exact h2

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end
