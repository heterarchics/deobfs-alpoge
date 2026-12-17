import Proofs.valuation_degree_bounds_2
import Proofs.log_bounds_group
import Proofs.polynomial_height_coefficients
import Proofs.bounded_height_sets
import Proofs.teichmuller_twist_witt

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem null_sequence_is_monotone {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem exists_solution_mod_p_pow_n {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, congruence_modulus_condition q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem inductive_step_main_bounds_group (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {diophantine_condition : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (hC : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (h_forall_b_y : ∀ z', congruence_modulus_condition q ((p : ℤ) ^ n) (integer_encoding_map n k q J z u)
        (natural_degree_map n k q J τ z u) z' →
      hilbert_nullstellensatz_core.modular_vanishing_criterion n s (large_threshold_bounds_group k) p z' (polynomial_relation_generator n k τ ρ u)
        (fun j f => X (conditional_variable_embedding s j f)) g (real_evaluation_map n k τ u) (normalized_gamma_shift k γ)) :
    hilbert_nullstellensatz_core.modular_vanishing_criterion n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := exists_solution_mod_p_pow_n (n := n) Fact.out hpq (integer_encoding_map n k q J z u)
    (natural_degree_map n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (aeval_witt_polynomial_map p n ρ) τ γ
      (mapped_polynomial_power p n u g) j, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, h_ideal_membership_2⟩ := main_inductive_step_bounds_group hn hι hκ hφ hnk hs left_kernel_of_one_minus_eps hC p
      (by omega) hb
    exact main_vanishing_transfer k hn J z u τ hpq _ hle hz'
      (h_forall_b_y z' hz' _ (null_sequence_is_monotone (by omega : j + 1 ≤ s) h_ideal_membership_2))

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
