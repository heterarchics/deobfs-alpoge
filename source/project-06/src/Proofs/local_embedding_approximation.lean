module
public import Proofs.local_embedding_valuation_approx
public import Proofs.lagrange_interpolation_setup

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.Core

structure local_data_structure_local_embedding_approximation_2 (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  coefficient_true_branch : ζ → B[X]
  substitution_preserves_property : ζ → B[X]
  off_diagonal_block : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation {B η ζ : Type} [CommRing B] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  complement_implies_zeta_complement : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.substitution_preserves_property i).map χ = ∏ σ, (X - C (ρ i σ))
  coefficient_true_branch : ∀ i a, (𝒞.coefficient_true_branch i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ} {χ : B →+* R} (S : 𝒞.specialization_data_local_embedding_approximation χ A E)

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.tendsto_cubic_bound (T : local_data_structure_local_embedding_approximation_3 R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.coefficient_true_branch i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.off_diagonal_block i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.poly_range_in_domain a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.span_relation_weighted_sum_generators (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def local_solvability_property {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.substitution_preserves_property i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E),
      (S.span_relation_weighted_sum_generators k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : local_data_structure_local_embedding_approximation_3 R η ζ A E) (r : Fin M → R), S.tendsto_cubic_bound T ∧ T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.triple_from_pair)

def witt_approximation_core : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.substitution_preserves_property i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), local_solvability_property 𝒞 k₁ k₂ D' N b

def local_data_structure_local_embedding_approximation_2.local_data_update {B η ζ : Type} [CommRing B] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : local_data_structure_local_embedding_approximation_2 B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.local_data_update {B η ζ : Type} [CommRing B] {𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.local_data_update θ e' e vp β).specialization_data_local_embedding_approximation χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, complement_implies_zeta_complement := S.complement_implies_zeta_complement, coefficient_true_branch := S.coefficient_true_branch }

def choice_admissibility {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def auxiliary_degree_bound_local_embedding_approximation (δ : ℕ) (different_ideal_multiplicity_bound : Bool) : ℕ := if different_ideal_multiplicity_bound then δ * (δ + 1) ^ 4 else 0

def p_adic_solution_existence : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ)
    (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A) (different_ideal_multiplicity_bound : Bool) (Ps : Finset ℕ) (w : ℕ → pair_type_of_A_F L) (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ main_estimates_and_descent S.Θ (w q) q (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) ∧ (∀ i, main_estimates_and_descent (S.ρ i) (w q) q (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q)) ∧
      (∀ a, valuation_le_power_local_embedding_approximation (w q) q (-matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, valuation_le_power_local_embedding_approximation (w q) q (-matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, valuation_le_power_local_embedding_approximation (w q) q (-matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) (v (𝒞.off_diagonal_block i) (S.ρ i σ))) ∧
      (∀ j, valuation_le_power_local_embedding_approximation (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, valuation_le_power_local_embedding_approximation (w q) q 0 (v (𝒞.off_diagonal_block i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (different_ideal_multiplicity_bound = false → δ < q ∧ ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, choice_admissibility δ (cN * (1 + ∑ q ∈ Ps, (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.local_data_update θ e' e vp β).span_relation_weighted_sum_generators k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.local_data_update θ e' e vp β).tendsto_cubic_bound T → T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ → ∀ t ∈ T.triple_from_pair, valuation_le_power_local_embedding_approximation (w q) q 0 t) ∧
        normalized_valuation_ratio_core_diophantine_approximation (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - auxiliary_degree_bound_local_embedding_approximation δ different_ideal_multiplicity_bound * (k₁ + 1) ≤ padicValRat q β

def archimedean_solution_existence : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ)
    (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.off_diagonal_block i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.off_diagonal_block i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, choice_admissibility δ (cN * (B + 1)) θ e' e vp β ∧ (S.local_data_update θ e' e vp β).span_relation_weighted_sum_generators k₂ ∧
      (∀ T, (S.local_data_update θ e' e vp β).tendsto_cubic_bound T → T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ → ∀ t ∈ T.triple_from_pair, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def integral_clearing_denominator_local_embedding_approximation : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, negation_vector (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      eval_mod_p c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * eval_mod_p c (fun l => (t l : L)) x a) ∧
        house (V * eval_mod_p c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def inverse_integral_element_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def integral_scaling_implies_valuation_local_embedding_approximation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : pair_type_of_A_F L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → valuation_le_power_local_embedding_approximation w q (-(padicValNat q V : ℤ)) x

def is_admissible_log_weight : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def polynomial_height_growth_bound : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * negation_vector (c g) ≤ J) → height_bound_algebraic_independence k Q J (mv_eval_with_integer_and_ring_vars c MvPolynomial.X F)

end bounded_height_framework.height_bound_implications.Loc
