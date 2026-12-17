module
public import Proofs.modular_approximation_bounds
public import Proofs.translation_distance_splitting
public import Proofs.sieve_component_reduction
public import Proofs.approximation_bound_monotonicity
public import Proofs.weight_perturbation_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace sieve_transfer_properties

def min_remainder (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem squeeze_between {σ τ τ' : Type} {ω : prime_weight_structure} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : τ => q) (h₂ : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (h_log_height_nonneg_2 : 0 < Q) :
    parameter_size_constraints_complexity_degree_bounds ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast h_log_height_nonneg_2) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem monotone_sieve_error_approximation {σ : Type} [Fintype σ] [DecidableEq σ] {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem weight_function_replacement {σ : Type} [Fintype σ] [DecidableEq σ] {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → product_finite_type → ℤ} {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.approximation_with_fixed_radius ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem type_equiv_reindexing {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : main_construction_data_additive_combinatorics_sieve}
    {ω : prime_weight_structure} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (h_idempotent_9 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a p B e) : w.compatibility_condition_extension_data_boundedness ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : uniform_random_variable fun o (α : σ) => X (eq α) o := by
    have := independent_family_measure.indep_equiv_map hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').equiv_reindex hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → lift_vec_to_O (X β₁) = lift_vec_to_O (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => lift_vec_to_O (X (eq α))) ∘ eq.symm) = fun β => lift_vec_to_O (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine weight_function_replacement h1 fun P hP => ?_
  funext β
  simp [h_idempotent_9 P hP]

end sieve_transfer_properties

end additive_combinatorics_sieve
