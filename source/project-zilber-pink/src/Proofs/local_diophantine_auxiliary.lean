module
public import Proofs.local_galois_implications
public import Proofs.bounded_model_framework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.Core

def local_auxiliary_evaluation_property (δ n combined_param : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (infinite_place_coefficient_data k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (probabilistic_independence_bounds.positive_valuation_set p) Ω]
    (x : triplet_structure p (σ ⊕ structure_admissible_data ν ζ φ δ) Ω) (r : triplet_structure p (Fin M) Ω) (Q₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : σ => n)
    (R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.lifting_with_ring_hom (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    local_solvability_property (extend_polynomial_system 𝒜 δ f) (combined_param * infinite_place_coefficient_data) (matrix_left_inverse combined_param infinite_place_coefficient_data k) D' N b → 𝒜.admissible_tree_pullback_submodule c →
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data → 𝒜.complex_structure_matrix c p n (f.getD 𝒜.inf) Q₀ R →
    (eval_eval_ring_hom c x D').coeff 0 ≠ 0 → (∀ a, eval_eval_ring_hom c x D' ^ N * r a = eval_eval_ring_hom c x (b a)) →
    ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin M => n) (probabilistic_independence_bounds.positive_valuation_set p) 1 (2 * matrix_left_inverse combined_param infinite_place_coefficient_data k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (build_triple f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def local_diophantine_approximation {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    good_system_conditions 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (trivial_polynomial_system 𝒜 g c t).weight_data_structure_analytic_structural_axioms (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : e7_structure L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((trivial_polynomial_system 𝒜 g c t).D : L)
        main_estimates_and_descent S.Θ w q (padicValNat q V) ∧ (∀ i, main_estimates_and_descent (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, separable_property w q (-(padicValNat q V : ℤ)) (v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, separable_property w q (-(padicValNat q V : ℤ)) (v ((trivial_polynomial_system 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, separable_property w q (-(padicValNat q V : ℤ)) (v ((trivial_polynomial_system 𝒜 g c t).twist_unit i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((trivial_polynomial_system 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((trivial_polynomial_system 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((trivial_polynomial_system 𝒜 g c t).twist_unit i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a₀)

def local_p_adic_auxiliary {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → e7_structure L),
      good_system_conditions 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.x_var_high c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.evaluate_over_D c t ϑ g i) ≤ 1) ∧
        (𝒜.holds_scheme_height_bounds g = false → δ < (q : ℕ) ∧ ∀ i, ramification_controlled_set (w q) (𝒜.a2_2 c t ϑ g i))) →
      ∃ Y : local_index_type ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, matrix_compatibility_under_map (w q) q (𝒜.T_maps_B_to_L c t ϑ g) - 1 - embed_right_real δ (𝒜.holds_scheme_height_bounds g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ structure_admissible_data ν ζ φ δ → ℚ, t' ∘ exists_witness_bounded_search_witness = t → (∀ v, t' (build_triple (some g) v) = Y v) →
          eval_eval_ring_hom c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (eval_eval_ring_hom c t' (b a) / eval_eval_ring_hom c t' D' ^ N)

def local_archimedean_auxiliary {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      good_system_conditions 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.x_var_high c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.evaluate_over_D c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : local_index_type ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.T_maps_B_to_L c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ structure_admissible_data ν ζ φ δ → ℚ, t' ∘ exists_witness_bounded_search_witness = t → (∀ v, t' (build_triple none v) = Y v) →
          eval_eval_ring_hom c t' D' ≠ 0 ∧ ∀ a, |((eval_eval_ring_hom c t' (b a) / eval_eval_ring_hom c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def local_property_e_family (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → local_diophantine_approximation 𝒜 δ k g (e G)

def local_p_adic_property_e_family (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ), bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → local_solvability_property (extend_polynomial_system 𝒜 δ (some g)) k₁ k₂ D' N b → local_p_adic_auxiliary 𝒜 δ k k₁ N g D' b (e G)

def local_archimedean_property_e_family (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ structure_admissible_data ν ζ φ δ)) ℤ), bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → local_solvability_property (extend_polynomial_system 𝒜 δ none) k₁ k₂ D' N b → local_archimedean_auxiliary 𝒜 δ k N D' b (e G)

def local_data_structure_local_embedding_approximation_2.main_estimates_and_descent {ι η ζ : Type} (𝒞 : local_data_structure_local_embedding_approximation_2 (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (bounded_model_framework.main_estimates_and_descent G 𝒞.D ∧ bounded_model_framework.main_estimates_and_descent G 𝒞.vp ∧ bounded_model_framework.main_estimates_and_descent G 𝒞.β) ∧
    (bounded_model_framework.bounded_univariate_poly_of_mv G 𝒞.W ∧ bounded_model_framework.bounded_univariate_poly_of_mv G 𝒞.be ∧ bounded_model_framework.bounded_univariate_poly_of_mv G 𝒞.e) ∧ (∀ j, bounded_model_framework.bounded_univariate_poly_of_mv G (𝒞.y j)) ∧
    ∀ i, bounded_model_framework.bounded_univariate_poly_of_mv G (𝒞.coefficient_true_branch i) ∧ bounded_model_framework.bounded_univariate_poly_of_mv G (𝒞.lifting_with_ring_hom i) ∧ bounded_model_framework.bounded_univariate_poly_of_mv G (𝒞.twist_unit i) ∧
      bounded_model_framework.bounded_univariate_poly_of_mv G (𝒞.θ i) ∧ bounded_model_framework.bounded_univariate_poly_of_mv G (𝒞.e' i)

def monic_polynomial_factorization_bound (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : local_data_structure_local_embedding_approximation_2 (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.lifting_with_ring_hom i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.main_estimates_and_descent G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), local_solvability_property 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      bounded_model_framework.main_estimates_and_descent (ce G) D' ∧ ∀ a, bounded_model_framework.main_estimates_and_descent (ce G) (b a)

end bounded_height_framework.height_bound_implications.Loc
