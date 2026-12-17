module
public import Proofs.field_sieve_approximation_2
public import Proofs.translation_split_regular
public import Proofs.rational_approx_existence
public import Proofs.field_galois_approximation_transfer
import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace sieve_transfer_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem weight_function_replacement {σ : Type} [Fintype σ] [DecidableEq σ] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.approximation_with_fixed_radius ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem monotone_sieve_error_approximation {σ : Type} [Fintype σ] [DecidableEq σ] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem type_equiv_reindexing {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : main_construction_data_additive_combinatorics_sieve L}
    {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (h_idempotent_11 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a β p B e) : w.compatibility_condition_extension_data_boundedness ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : proper_analytic_action_data fun o (α : σ) => X (eq α) o := by
    have := independent_family_measure.equiv_preserves_valid_config hX (Equiv.piCongrLeft (fun β => uniform_ball w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').indep_family_reindex hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => inv_apply_2 (w.ext_galois_basis β) (X β₁ o)) = fun o => inv_apply_2 (w.ext_galois_basis β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => inv_apply_2 (w.ext_galois_basis β) (X (eq α) o)) ∘ eq.symm) = fun β' o => inv_apply_2 (w.ext_galois_basis β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine weight_function_replacement h1 fun P hP => ?_
  funext β'
  simp [h_idempotent_11 P hP]

end sieve_transfer_properties

end additive_combinatorics_sieve.Field.field_galois_approximation
