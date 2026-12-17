module
public import Proofs.witt_vector_height

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

def witt_frobenius_endomorphism (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    computable_with_exp_bound K (fun _ : ι × Fin d => n) →ₐ[K] computable_with_exp_bound K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q.2 a) * teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a))

def monomial_norm_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : grid_index_type (fun _ : ι × Fin d => n)),
    witt_frobenius_endomorphism p K ι d n c (monomial a 1) ∈ weight_eq_submodule p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (dual_vector_sum_formula p (fun q => ω q.1) a)

def evaluation_compatibility_bounded_height_framework : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : main_hypothesis_structure_valuation_geometric_conditions_2 p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (witt_frobenius_endomorphism p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def indeterminate_image_formula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    witt_frobenius_endomorphism p K ι d n c (map_stab p (fun _ : ι × Fin d => n) K (X q)) =
      map_stab p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def null_ideal_monotonicity_bounded_height_framework_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : computable_with_exp_bound K (fun _ : ν => n) →ₐ[K] computable_with_exp_bound K (fun _ : ν => n)) (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K fun _ : ν => n))
    (r' : main_hypothesis_structure_valuation_geometric_conditions_2 p κ' (computable_with_exp_bound K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → computable_with_exp_bound K fun _ : ν => n),
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k' ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ' (γ' j)) →
    (evaluation_submodule_bounded_height_framework p K n k r).map ψ.toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def filtration_shift_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ γ ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def coefficientwise_ideal_inclusion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : computable_with_exp_bound K (fun _ : ν => n) →ₐ[K] computable_with_exp_bound K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : main_hypothesis_structure_valuation_geometric_conditions_2 p (κ × Fin d) (computable_with_exp_bound K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (evaluation_submodule_bounded_height_framework p K n k r).map ψ.toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k r'

def number_field_witt_coefficient_identity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (of_level_set_bound (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' (i, b))).coeff j

def norm_product_witt_identity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def main_theorem_implication_chain_bounded_height_framework : Prop :=
  monomial_norm_membership → evaluation_compatibility_bounded_height_framework → indeterminate_image_formula → null_ideal_monotonicity_bounded_height_framework_3 → filtration_shift_bound → coefficientwise_ideal_inclusion → number_field_witt_coefficient_identity → norm_product_witt_identity → witt_vector_conclusion

def hensel_lift_separable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def hensel_implies_target_bounded_height_framework_3 : Prop := hensel_lift_separable → norm_witt_vector_decomposition

end bounded_height_framework
