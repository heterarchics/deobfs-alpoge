module

public import Proofs.torsion_permutation_conditions
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

def separation_at_zero_in_valued_lattice : Prop := ∀ (L : Type) [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L), corner_distance_structure x y 0 → x = y

def distance_descent_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | condition_at_index 1 0 N} x → X.Over {N | condition_at_index 1 0 N} y →
  corner_distance_structure ((x ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) ⊞₂ X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))) ((y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) ⊞₂ X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))) c → corner_distance_structure x y c

def over_closure_under_limit_witt_vector_advanced_properties_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (𝒩 : Set (cost_structure p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → cauchy_seq_witt_vector p x y → X.Over 𝒩 y

def witt_vector_decomposition_witt_vector_advanced_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : witt_vector_finsupp p), w 0 = 0 →
  ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), (∀ l ∈ u, l.1 0 = 0) ∧ (witt_vector_word_sum u).SubmoduleRelation (m + 1) w

def componentwise_congruence_transitivity : Prop := p_adic_separation_and_convergence → witt_vector_decomposition_witt_vector_advanced_properties → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (w w' : witt_vector_finsupp p),
  w 0 = 0 → w' 0 = 0 → w.SubmoduleRelation (m + 1) w' → O.pt w = O.pt w'

def point_satisfies_relation : Prop := p_adic_separation_and_convergence → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (a : finsupp_zmod_p_pow p m) (j : ℕ),
  a 0 = 0 → is_initial_value a → j ≤ m + 1 → torsion_point_condition O (finsupp_zmod_to_witt_vector_map a) j (X.ζ (span_scaled_element a j))

def point_action_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → cyclic_permutation g (hyp 1 0) = hyp 1 0 → torsion_point_condition O v j y → torsion_point_condition O (witt_vector_group_action g v) j (X.a g • y)

def teichmuller_update_preserves_relation : Prop := p_adic_separation_and_convergence → distance_descent_step → over_closure_under_limit_witt_vector_advanced_properties_3 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ)
  (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → torsion_point_condition O v j y →
  ∃ y', torsion_point_condition O (v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * v a)) j y' ∧
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y) y'

def g_fixes_vanishing_shifts : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (g : transfer_structure_congruence p m) (i : ℕ) (a : finsupp_zmod_p_pow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → permutation_action_condition g i → X.a g • X.ζ (span_scaled_element a j) = X.ζ (span_scaled_element a j)

def centralizer_commutation_witt_vector_advanced_properties_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : transfer_structure_congruence p m) (i : ℕ), permutation_action_condition s i → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 →
  g.1 (single_finsupp_probabilistic_independence_bounds i) = single_finsupp_probabilistic_independence_bounds i → cyclic_permutation g (hyp 1 0) = hyp 1 0 → cyclic_permutation g (hyp 1 i) = hyp 1 i → s * g = g * s

def action_preserves_limit : Prop := p_adic_separation_and_convergence → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (s : transfer_structure_congruence p m) (i a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (y y' : Ω.F),
  permutation_action_condition s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y) y' → X.a s • y' = y'

def witt_vector_closure_proposition : Prop := transvection_special_linear → matrix_extension_to_sl → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (witt_vector_finsupp p)),
  (∀ a : finsupp_zmod_p_pow p m, is_initial_value a → (∀ f ∈ F, a f = 0) → finsupp_zmod_to_witt_vector_map a ∈ C) →
  (∀ v v' : witt_vector_finsupp p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmoduleRelation (m + 1) v' → v' ∈ C) →
  (∀ (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (single_finsupp_probabilistic_independence_bounds f) = single_finsupp_probabilistic_independence_bounds f ∧ cyclic_permutation g (hyp 1 f) = hyp 1 f) → witt_vector_group_action g v ∈ C) →
  (∀ (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * v a) ∈ C) →
  ∀ v : witt_vector_finsupp p, v.witt_vector_is_unit_coeff → (∀ f ∈ F, v f = 0) → v ∈ C

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
