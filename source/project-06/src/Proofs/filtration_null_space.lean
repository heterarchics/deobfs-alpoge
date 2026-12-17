import Proofs.quadratic_aux_polynomial_setup

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def null_space_monotonicity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : computable_with_exp_bound K (fun _ : ν => n) →ₐ[K] computable_with_exp_bound K (fun _ : ν' => n)) (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ν => n))
    (r' : tree_truncation_data p κ' (computable_with_exp_bound K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → computable_with_exp_bound K fun _ : ν => n) (U' : ℕ → φ → computable_with_exp_bound K fun _ : ν' => n),
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K 1 k' ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K τ' (γ' j)) →
    (evaluation_submodule_bounded_height_framework p K n k r).map ψ.toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ evaluation_submodule_bounded_height_framework p K n k' r') * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def filtration_scaling_compatibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ).map (free_algebra_rename_map K n f).toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ).map (free_algebra_rename_map K n f).toLinearMap ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => n) K ω' (c * γ)

def evaluation_index_map_compatibility_filtration_height_bounds_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : tree_truncation_data p ι' S) (G : computable_with_exp_bound K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (free_algebra_rename_map K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def variable_map_preserves_X : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    free_algebra_rename_map K n f (map_stab p (fun _ : ι => n) K (X l)) = map_stab p (fun _ : ι' => n) K (X (f l))

def eval2_rename_witt_vector_compatibility_filtration_height_bounds_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (witt_vector_over_Zp p)),
    eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (rename f P) =
      WittVector.map (free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f).toRingHom
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P)

def witt_vector_eval_commute : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (r' : tree_truncation_data p κ' (computable_with_exp_bound K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (free_algebra_rename_map K n f).toRingHom (r i)) →
    (evaluation_submodule_bounded_height_framework p K n k r).map (free_algebra_rename_map K n f).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k' r'

def witt_poly_ghost_components : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : tree_truncation_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n)) (i : κ)
    (m : witt_vector_over_Zp p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (C m * X a - X b * X c) →
    Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X a) ^ g} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ≤
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X b) ^ g} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' r) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k'

def null_space_halving_reduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → witt_vector_over_Zp p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    Witt_vector_vanishing_condition p n s k' (triple_sum_elim z U V) (quadratic_aux_polynomial ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ) (fun j => γ j / 2) →
    Witt_vector_vanishing_condition p n s k z ρ u g τ γ

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
