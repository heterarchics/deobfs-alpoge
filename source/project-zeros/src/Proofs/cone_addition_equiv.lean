module
public import Proofs.tensor_solution_construction
public import Proofs.det_truncation_invariance
public import Proofs.cone_decomposition_validity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def sum_elim_pair_equiv (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def mulVec_equiv {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := binomial_power_matrix s x
  invFun x := binomial_power_matrix (-s) x
  left_inv x := by
    simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one, Matrix.one_mulVec]
  right_inv x := by
    simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

section decomposition_condition_scaled_parameters

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem cone_addition_rewrite {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α))
    (hB : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (B α)) (hle : ∀ α j, ∀ μ ∈ open_interval_one_to_p p, A α j μ ≤ B α j μ)
    {X Y : product_finite_type → σ → ZMod (p ^ n)} (hXY : uniform_random_variable fun ω => (X ω, Y ω)) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n A X ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n B Y =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω => X ω + Y ω) ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n B Y := by
  have hC : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, uniform_random_variable fun ω => sum_elim_pair_equiv s (X ω, Y ω) := fun s =>
    hXY.comp (equiv_is_valid (sum_elim_pair_equiv s))
  have key : ∀ s : Finset σ,
      additive_combinatorics_sieve.Cone.cone_module_from_family S n (Sum.elim A B) (fun ω => sum_elim_pair_equiv s (X ω, Y ω)) =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (Sum.elim A B) (fun ω => sum_elim_pair_equiv ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s over_preserves_membership ih =>
      rw [← ih]
      have h_approx_cond_14 := additive_combinatorics_sieve.Cone.invariant_under_update S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← h_approx_cond_14]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [sum_elim_pair_equiv, over_preserves_membership]
        · simp [sum_elim_pair_equiv, Function.update_apply, hb]
      · simp [sum_elim_pair_equiv, Function.update_apply]
  have e0 := additive_combinatorics_sieve.Cone.sum_type_decomposition S hC (hU ∅)
  have e1 := additive_combinatorics_sieve.Cone.sum_type_decomposition S hC (hU Finset.univ)
  have pair_zero_eq_encode_decode_state : (fun ω α => sum_elim_pair_equiv (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [sum_elim_pair_equiv]
  have f1 : (fun ω α => sum_elim_pair_equiv (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [sum_elim_pair_equiv]
  rw [pair_zero_eq_encode_decode_state] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end decomposition_condition_scaled_parameters

theorem cone_addition_pointwise {t m : mono_data r} (ht : all_satisfy_predicate n t) (hm : all_satisfy_predicate n m)
    (hle : ∀ i j, ∀ μ ∈ open_interval_one_to_p p, t i j μ ≤ m i j μ) {Z₁ : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (h_proper_analytic_50 : uniform_random_variable fun ω => (Z ω, Z₁ ω)) (u : option_int_type) :
    cone_family_by_option_int S n t Z u ⊞₂ cone_family_by_option_int S n m Z₁ u = cone_family_by_option_int S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ cone_family_by_option_int S n m Z₁ u := by
  cases u with
  | none =>
    simp only [cone_family_by_option_int, cone_reversed_coefficients]
    exact cone_addition_rewrite S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) h_proper_analytic_50
  | some v =>
    have hT : uniform_random_variable fun ω => (binomial_power_matrix (v : ZMod (p ^ n)) (Z ω), binomial_power_matrix (v : ZMod (p ^ n)) (Z₁ ω)) :=
      h_proper_analytic_50.comp (equiv_is_valid ((mulVec_equiv r (v : ZMod (p ^ n))).prodCongr (mulVec_equiv r (v : ZMod (p ^ n)))))
    have bound_add_diophantine_approximation_bounds_7 : (fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω) + binomial_power_matrix (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [cone_family_by_option_int, cone_with_integer_shift]
    rw [bound_add_diophantine_approximation_bounds_7]
    exact cone_addition_rewrite S ht hm hle hT

end spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability
