module

public import Proofs.sieve_weight_construction
public import Proofs.sieve_cone_convolution
public import Proofs.field_sieve_approximation_5
public import Proofs.field_galois_approximation_2
public import Proofs.min_remainder_identities
public import Proofs.multiplicity_index_reindexing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_predicate

open spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem congruence_of_weight_function {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a b : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : uniform_distribution_property w ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) : uniform_distribution_property w ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

open Classical in
theorem monotonicity_of_bounds_in_predicate {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : uniform_distribution_property w ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : uniform_distribution_property w ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

open Classical in
theorem congruence_of_exponent_function {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : uniform_distribution_property w ω S n a q B e) (hq : ∀ α, q α = q' α) :
    uniform_distribution_property w ω S n a q' B e := by
  obtain rfl : q = q' := funext hq
  exact h

open Classical in
theorem reindex_exponent_function_via_equiv {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ]
    [Fintype σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : uniform_distribution_property w ω S n a (fun α => q' (eqv α)) B e) :
    uniform_distribution_property w ω S n (fun P i => a P (eqv.symm i.1, i.2)) q' B e := by
  intro X hX
  have hX' : uniform_random_variable fun o α => X (eqv α) o := by
    have := independent_family_measure.indep_equiv_map hX (Equiv.piCongrLeft (fun α => vec_mod_q w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').equiv_reindex hst (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → w.twisted_module_map 1 (X α₁) = w.twisted_module_map 1 (X α₂) := by
    rintro _ _ rfl
    rfl
  have h2 : scaled_pair_of_spectral_projections w (fun α => X (eqv α)) ∘ (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L))).symm = scaled_pair_of_spectral_projections w X := by
    funext i o
    show i.2 • w.twisted_module_map 1 (X (eqv (eqv.symm i.1))) o = i.2 • w.twisted_module_map 1 (X i.1) o
    rw [key _ _ (eqv.apply_symm_apply i.1)]
  rw [h2] at h1
  exact h1

theorem shifted_weight_preserves_condition {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {ν : Type} [Fintype ν]
    {A : Nat.Primes → ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : bounded_coefficient_condition_additive_combinatorics_sieve ω S n A)
    (hcard : 2 * (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α j μ => min (A P (α, i.2) j μ) θ) (fun α j μ => A P (α, i.2) j μ - θ) i.1 := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hA.2.2⟩
  · rintro ⟨α | α, τ⟩
    exacts [((hA.1 P hP).1 (α, τ)).admissible_family_min θ, ((hA.1 P hP).1 (α, τ)).admissible_family_subtraction θ]
  · rintro ⟨α | α, τ⟩ m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((hA.1 P hP).2 (α, τ) m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((hA.1 P hP).2 (α, τ) m μ)
  · have : (Fintype.card ((ν ⊕ ν) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 * Fintype.card (ν × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this]
    exact hcard

def prod_sum_distrib_equiv (σ : Type) (r : ℕ) : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) ≃ σ × Fin (2 ^ (r + 1)) :=
  (Equiv.prodSumDistrib σ (Fin (2 ^ r)) (Fin (2 ^ r))).symm.trans
    (Equiv.prodCongr (Equiv.refl σ) (fin_sum_equiv_fin_succ r))

theorem prod_sum_distrib_equiv_inl (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    prod_sum_distrib_equiv σ r (Sum.inl (α, j)) = (α, fin_sum_equiv_fin_succ r (Sum.inl j)) := by
  simp [prod_sum_distrib_equiv]

theorem prod_sum_distrib_equiv_inr (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    prod_sum_distrib_equiv σ r (Sum.inr (α, j)) = (α, fin_sum_equiv_fin_succ r (Sum.inr j)) := by
  simp [prod_sum_distrib_equiv]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_predicate
