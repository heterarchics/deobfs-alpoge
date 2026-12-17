import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_hensel
import Proofs.homogeneous_polynomial_vanishing

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def witt_vector_weight_submodule {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def witt_coefficient_membership_valuation_filtration_witt_vectors {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ witt_vector_weight_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def witt_filter_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (witt_vector_weight_submodule p K n x) ∧ (1 : S) ∈ witt_vector_weight_submodule p K n x 0 ∧
    (∀ a b y z, y ∈ witt_vector_weight_submodule p K n x a → z ∈ witt_vector_weight_submodule p K n x b → y * z ∈ witt_vector_weight_submodule p K n x (a + b)) ∧
    (∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x 1 (x l)) ∧ (∀ m : ℤ, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x 0 m) ∧
    (∀ (c : ℕ) a b, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a → witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c b →
      witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (a + b) ∧ witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a → witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' b →
      witt_coefficient_membership_valuation_filtration_witt_vectors p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (y l)) →
      witt_vector_weight_submodule p K n y k ≤ witt_vector_weight_submodule p K n x (c * k)

def teichmuller_lift_bound_valuation_filtration_witt_vectors : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p u) → witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' θ

def inverse_teichmuller_submodule_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ witt_vector_weight_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ witt_vector_weight_submodule p K n x ((c + 1) * k : ℕ)

def derivative_product_eval_times_element {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def hensel_lift_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem monic_witt_poly_splits_with_distinct_roots_proof : hensel_lift_witt_vectors := fun _ _ _ _ _ _ W hW hs =>
  multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_factorization_alg_closed W hW hs

def jacobian_valuation_substitution : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ)
  (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (x : witt_vector_family p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : witt_vector_family p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)
      Function.Injective (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x) →
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * Z i = polynomial_eval_via_hom c' x 0 (𝒜.z f i)) →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * β = polynomial_eval_via_hom c' x 0 (𝒜.β f) →
      ∃ y ∈ witt_vector_weight_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Z k,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k, 𝒜.witte_vector_evaluation_identity p n c f Q₀ R

abbrev witt_index_type (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure witt_auxiliary_structure {γ σ ν ζ φ : Type} (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ Option ν) (witt_index_type 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x
      ℬ.D) →
    let χ := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x ℬ.D * β = polynomial_eval_via_hom c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : witt_index_type 𝒜.W.natDegree M ζ → S,
          (∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x ℬ.D * Z w = polynomial_eval_via_hom c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x ℬ.D ≠ 0

def power_sum_identity_valuation_filtration_witt_vectors {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, derivative_product_eval_times_element ε i ^ E

def witt_bounded_solution_property {γ σ ν ζ φ : Type} (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ)
    (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : witt_vector_family p ζ S), polynomial_eval_via_hom c' x Θ 𝒜.W = 0 →
        (∀ i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * Z i = polynomial_eval_via_hom c' x Θ (𝒜.z f i)) →
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * β = polynomial_eval_via_hom c' x Θ (𝒜.β f) →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ Z R

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
