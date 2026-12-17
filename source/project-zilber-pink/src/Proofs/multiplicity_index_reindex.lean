module
public import Proofs.min_remainder_threshold
public import Proofs.additive_combinatorics_sieve_15
public import Proofs.weight_perturbation_bounds
public import Proofs.translation_distance_split
public import Proofs.sieve_component_reduction
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.indep_family_reindex {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a (fun α => q' (eqv α)) B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : proper_analytic_action_data fun o α => X (eqv α) o := by
    have := independent_family_measure.equiv_preserves_valid_config hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').indep_family_reindex hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → inv_apply_2 (X β₁) = inv_apply_2 (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => inv_apply_2 (X (eqv α))) ∘ eqv.symm) = fun β => inv_apply_2 (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem index_type_invariance {ω : prime_weight_structure} {S : ℝ} {n Q : ℕ} (h : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q) (ι : Type) :
    parameter_size_constraints_complexity_degree_bounds ω S n fun _ : ι => Q := fun _ => h ()

theorem squeeze_between {ω : prime_weight_structure} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q₀)
    (h₁ : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem weight_combine_index_maps {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : parameter_size_constraints_complexity_degree_bounds ω S n q)
    (h' : parameter_size_constraints_complexity_degree_bounds ω S n q') : parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def fin_sum_equiv_fin_succ (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem fin_sum_equiv_left_even (r : ℕ) (β : Fin (2 ^ r)) : ((fin_sum_equiv_fin_succ r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem fin_sum_equiv_right_odd (r : ℕ) (β : Fin (2 ^ r)) :
    ((fin_sum_equiv_fin_succ r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end additive_combinatorics_sieve
