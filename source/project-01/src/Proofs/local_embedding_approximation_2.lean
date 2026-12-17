module
public import Proofs.local_embedding_approximation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.height_bound_implications.Loc
open Polynomial NumberField entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.Core

abbrev local_index_type (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev local_state_type (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × local_index_type ζ δ

def build_triple {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : local_index_type ζ δ) : σ ⊕ local_state_type ν ζ φ δ := .inr (.inr (.inr (f, v)))

def sum_map_inl_x {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ local_state_type ν ζ φ δ := Sum.map id .inl

def extend_polynomial_system {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    local_data_structure_local_embedding_approximation_2 (MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (sum_map_inl_x (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (build_triple (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    coefficient_true_branch := fun i => (𝒜.coefficient_true_branch g i).map up, substitution_preserves_property := fun i => (𝒜.substitution_preserves_property g i).map up, off_diagonal_block := fun i => (𝒜.off_diagonal_block g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def trivial_polynomial_system {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : local_data_structure_local_embedding_approximation_2 ℚ η ζ :=
  { D := eval_eval_ring_hom c t 𝒜.D, W := 𝒜.W.map (eval_eval_ring_hom c t), be := (𝒜.be g).map (eval_eval_ring_hom c t), y := fun j => (𝒜.y g j).map (eval_eval_ring_hom c t),
    coefficient_true_branch := fun i => (𝒜.coefficient_true_branch g i).map (eval_eval_ring_hom c t), substitution_preserves_property := fun i => (𝒜.substitution_preserves_property g i).map (eval_eval_ring_hom c t),
    off_diagonal_block := fun i => (𝒜.off_diagonal_block g i).map (eval_eval_ring_hom c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure good_system_conditions {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.substitution_preserves_property f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, iterate_F_R (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  varieties_proved : 𝒜.representable c ∧ eval_eval_ring_hom c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.substitution_preserves_property f i).map (eval_eval_ring_hom c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (eval_eval_ring_hom c (polynomial_data_structure.scaled_y0 t L))).Splits ∧
    (∀ f i, ((𝒜.substitution_preserves_property f i).map (eval_eval_ring_hom c (polynomial_data_structure.scaled_y0 t L))).Splits) ∧ eval_mod_p c (polynomial_data_structure.scaled_y0 t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.evaluate_be_over_D c t ϑ f ≠ 0

def approximation_condition_weighted_triple_approximation : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    good_system_conditions 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (trivial_polynomial_system 𝒜 g c t).weight_data_structure_analytic_structural_axioms (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : homogeneous_prime_annihilator L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((trivial_polynomial_system 𝒜 g c t).D : L)
        bounded_height_number_field_conditions S.Θ w q (padicValNat q V) ∧ (∀ i, bounded_height_number_field_conditions (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, valuation_bound_by_exp w q (-(padicValNat q V : ℤ)) (v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, valuation_bound_by_exp w q (-(padicValNat q V : ℤ)) (v ((trivial_polynomial_system 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, valuation_bound_by_exp w q (-(padicValNat q V : ℤ)) (v ((trivial_polynomial_system 𝒜 g c t).off_diagonal_block i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((trivial_polynomial_system 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((trivial_polynomial_system 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((trivial_polynomial_system 𝒜 g c t).off_diagonal_block i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a₀)

def evaluation_identity_statement : Prop :=
  ∀ δ n : ℕ, ∃ combined_param : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (infinite_place_coefficient_data k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (probabilistic_independence_bounds.alg_closure p) Ω]
    (x : valuation_ring_structure p (σ ⊕ local_state_type ν ζ φ δ) Ω) (r : valuation_ring_structure p (Fin M) Ω) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) fun _ : σ => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.substitution_preserves_property (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    local_solvability_property (extend_polynomial_system 𝒜 δ f) (combined_param * infinite_place_coefficient_data) (pair_two_eq_add combined_param infinite_place_coefficient_data k) D' N b → 𝒜.representable c →
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data → 𝒜.complex_structure_matrix c p n (f.getD 𝒜.inf) Q₀ R →
    (eval_eval_ring_hom c x D').coeff 0 ≠ 0 → (∀ a, eval_eval_ring_hom c x D' ^ N * r a = eval_eval_ring_hom c x (b a)) →
    ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin M => n) (probabilistic_independence_bounds.alg_closure p) 1 (2 * pair_two_eq_add combined_param infinite_place_coefficient_data k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (build_triple f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def p_adic_approximation_statement_local_embedding_approximation : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ),
    0 < k₂ → local_solvability_property (extend_polynomial_system 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → homogeneous_prime_annihilator L),
      good_system_conditions 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.x_var_high c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.evaluate_over_D c t ϑ g i) ≤ 1) ∧
        (𝒜.holds_scheme_height_bounds g = false → δ < (q : ℕ) ∧ ∀ i, definable_by_approx_fixed (w q) (𝒜.a2_2 c t ϑ g i))) →
      ∃ Y : local_index_type ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, fiber_over_set (w q) q (𝒜.evaluate_be_over_D c t ϑ g) - 1 - complex_adjoint_map δ (𝒜.holds_scheme_height_bounds g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ local_state_type ν ζ φ δ → ℚ, t' ∘ sum_map_inl_x = t → (∀ v, t' (build_triple (some g) v) = Y v) →
          eval_eval_ring_hom c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (eval_eval_ring_hom c t' (b a) / eval_eval_ring_hom c t' D' ^ N)

def archimedean_approximation_statement : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ),
    0 < k₂ → local_solvability_property (extend_polynomial_system 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      good_system_conditions 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.x_var_high c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.evaluate_over_D c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : local_index_type ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ local_state_type ν ζ φ δ → ℚ, t' ∘ sum_map_inl_x = t → (∀ v, t' (build_triple none v) = Y v) →
          eval_eval_ring_hom c t' D' ≠ 0 ∧ ∀ a, |((eval_eval_ring_hom c t' (b a) / eval_eval_ring_hom c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end bounded_height_framework_2.height_bound_implications.Loc
