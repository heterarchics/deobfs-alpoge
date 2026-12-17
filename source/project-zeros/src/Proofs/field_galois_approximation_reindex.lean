module
public import Proofs.field_galois_approximation_2
public import Proofs.translation_split_system
public import Proofs.approx_rational_point
public import Proofs.multiplicity_index_reindexing
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.equiv_reindex {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a β (fun α => q' (eqv α)) B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : uniform_random_variable fun o α => X (eqv α) o := by
    have := independent_family_measure.indep_equiv_map hX (Equiv.piCongrLeft (fun α => vec_mod_q w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').equiv_reindex hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => lift_vec_to_O (w.basis_poly_term β) (X α₁ o)) = fun o => lift_vec_to_O (w.basis_poly_term β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => lift_vec_to_O (w.basis_poly_term β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => lift_vec_to_O (w.basis_poly_term β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem index_type_invariance {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n Q : ℕ} (h : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q)
    (ι : Type) : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem squeeze_between {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q₀)
    (h₁ : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem weight_combine_index_maps {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (h' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end additive_combinatorics_sieve.Field.field_galois_approximation
