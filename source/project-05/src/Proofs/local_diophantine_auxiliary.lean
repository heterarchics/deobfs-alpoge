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
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω]
    (x : tree_truncation_data p (σ ⊕ local_state_type ν ζ φ δ) Ω) (r : tree_truncation_data p (Fin M) Ω) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.substitution_preserves_property (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    local_solvability_property (extend_polynomial_system 𝒜 δ f) (combined_param * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k) D' N b → 𝒜.representable c →
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) infinite_place_coefficient_data → 𝒜.monic_homogeneous_degree_condition c p n (f.getD 𝒜.inf) Q₀ R →
    (mv_eval_with_integer_and_ring_vars c x D').coeff 0 ≠ 0 → (∀ a, mv_eval_with_integer_and_ring_vars c x D' ^ N * r a = mv_eval_with_integer_and_ring_vars c x (b a)) →
    ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin M => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (build_triple f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def local_diophantine_approximation {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    good_system_conditions 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (trivial_polynomial_system 𝒜 g c t).specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : well_typed_assignment L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((trivial_polynomial_system 𝒜 g c t).D : L)
        bounded_height_number_field_structure S.Θ w q (padicValNat q V) ∧ (∀ i, bounded_height_number_field_structure (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, valuation_le_power_local_embedding_approximation w q (-(padicValNat q V : ℤ)) (v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, valuation_le_power_local_embedding_approximation w q (-(padicValNat q V : ℤ)) (v ((trivial_polynomial_system 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, valuation_le_power_local_embedding_approximation w q (-(padicValNat q V : ℤ)) (v ((trivial_polynomial_system 𝒜 g c t).off_diagonal_block i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((trivial_polynomial_system 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((trivial_polynomial_system 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((trivial_polynomial_system 𝒜 g c t).off_diagonal_block i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (trivial_polynomial_system 𝒜 g c t).be (S.Θ a₀)

def local_p_adic_auxiliary {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → well_typed_assignment L),
      good_system_conditions 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.evaluate_y_over_D c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.evaluate_over_D c t ϑ g i) ≤ 1) ∧
        (𝒜.holds_scheme_height_bounds g = false → δ < (q : ℕ) ∧ ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝒜.a2_2 c t ϑ g i))) →
      ∃ Y : local_index_type ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝒜.evaluate_be_over_D c t ϑ g) - 1 - auxiliary_degree_bound_local_embedding_approximation δ (𝒜.holds_scheme_height_bounds g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ local_state_type ν ζ φ δ → ℚ, t' ∘ sum_map_inl_x = t → (∀ v, t' (build_triple (some g) v) = Y v) →
          mv_eval_with_integer_and_ring_vars c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N)

def local_archimedean_auxiliary {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      good_system_conditions 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.evaluate_y_over_D c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.evaluate_over_D c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : local_index_type ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ local_state_type ν ζ φ δ → ℚ, t' ∘ sum_map_inl_x = t → (∀ v, t' (build_triple none v) = Y v) →
          mv_eval_with_integer_and_ring_vars c t' D' ≠ 0 ∧ ∀ a, |((mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def local_property_e_family (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → local_diophantine_approximation 𝒜 δ k g (e G)

def local_p_adic_property_e_family (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ), bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → local_solvability_property (extend_polynomial_system 𝒜 δ (some g)) k₁ k₂ D' N b → local_p_adic_auxiliary 𝒜 δ k k₁ N g D' b (e G)

def local_archimedean_property_e_family (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ), bounded_model_framework.algebraic_structure_bounded_at_level G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → local_solvability_property (extend_polynomial_system 𝒜 δ none) k₁ k₂ D' N b → local_archimedean_auxiliary 𝒜 δ k N D' b (e G)

def local_data_structure_local_embedding_approximation_2.bounded_height_number_field_structure {ι η ζ : Type} (𝒞 : local_data_structure_local_embedding_approximation_2 (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (bounded_model_framework.bounded_height_number_field_structure G 𝒞.D ∧ bounded_model_framework.bounded_height_number_field_structure G 𝒞.vp ∧ bounded_model_framework.bounded_height_number_field_structure G 𝒞.β) ∧
    (bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G 𝒞.W ∧ bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G 𝒞.be ∧ bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G 𝒞.e) ∧ (∀ j, bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (𝒞.y j)) ∧
    ∀ i, bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (𝒞.sc_nnreal i) ∧ bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (𝒞.substitution_preserves_property i) ∧ bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (𝒞.off_diagonal_block i) ∧
      bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (𝒞.θ i) ∧ bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework G (𝒞.e' i)

def monic_polynomial_factorization_bound (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : local_data_structure_local_embedding_approximation_2 (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.substitution_preserves_property i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.bounded_height_number_field_structure G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), local_solvability_property 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      bounded_model_framework.bounded_height_number_field_structure (ce G) D' ∧ ∀ a, bounded_model_framework.bounded_height_number_field_structure (ce G) (b a)

end bounded_height_framework.height_bound_implications.Loc
