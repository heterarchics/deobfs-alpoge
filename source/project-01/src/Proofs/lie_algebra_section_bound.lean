import Proofs.complexified_matrix_lie
import Proofs.theta_series_height_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev matrix_weighted_bound_property (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def root_of_mapped_polynomial {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def int_to_mv_polynomial_map (S : Matrix (Fin r) (Fin r) ℚ) (m : matrix_weighted_bound_property r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def diagonal_structure (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def lie_algebra_approximation_property (𝔲 : Sub r) (X : ℝ) (T T' : valuation_ring_structure (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  theta_series_lie_algebra.good_sequence_properties 𝔮 (product_D_functional T T') ∧ poly_bound_inductive 𝔮 N ∧
    ∀ T₀ ∈ theta_series_lie_algebra.shifted_set (unit_is_type_fn g 𝔲) T, ∀ T'' ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔮 (product_D_functional T₀ T'') → T'' ∈ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T') T'
def exists_nontrivial_section_with_bound (𝔲 : Sub r) (B : ℕ) (T : valuation_ring_structure (g + r)) : Prop := ∃ 𝔫, theta_series_lie_algebra.compatible_tau_lie 𝔫 T ∧ theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T ∧
  ¬ theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (unit_is_type_fn g 𝔲) T ∧ poly_bound_inductive 𝔫 B
def complex_analytic_structure (M : ℕ) (𝔲 : Sub r) (T : valuation_ring_structure (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : matrix_weighted_bound_property r → ℤ) (c : Option (matrix_weighted_bound_property r) → extended_index_type_sieve_bilinear_intersection_axioms g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * int_to_mv_polynomial_map S m = 0) ∧
    (∀ o c', O.valuation (theta_series_lie_algebra.co M T (o, c')) ≤ O.valuation (theta_series_lie_algebra.co M T (o, c o))) ∧
    O.valuation (∏ m, (theta_series_lie_algebra.co M T (some m, c (some m)) / theta_series_lie_algebra.co M T (none, c none)) ^ χ m) ≠ 1
def dimension_parameters (M : ℕ) (𝔲 : Sub r) (T : valuation_ring_structure (g + r)) : Prop := ∃ (s : Finset (matrix_weighted_bound_property r)) (c : Option (matrix_weighted_bound_property r) → extended_index_type_sieve_bilinear_intersection_axioms g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => int_to_mv_polynomial_map S.1 m.1) ∧ theta_series_lie_algebra.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, theta_series_lie_algebra.co M T (some m, c (some m)) = theta_series_lie_algebra.co M T (none, c none)
def local_section_membership_in_twisted (𝔲 : Sub r) (V : Set (valuation_ring_structure (g + r))) (p : valuation_ring_structure (g + r)) : Prop := ∀ T : ℂ → valuation_ring_structure (g + r), analytic_matrix_path_property T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → is_algebraically_dependent 1 (zero_adjoined_range T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ theta_series_lie_algebra.shifted_set (unit_is_type_fn g 𝔲) p
def torus_embedding_data (M : ℕ) (T : valuation_ring_structure (g + r)) (k : field_structure_def) (y : discrete_parameter_type g r M × discrete_parameter_type g r M → k) : Prop :=
  T ∈ extended_siegel_domain g r ∧ epsilon_M M ∈ k ∧ ∀ i, (y i : ℂ) = root_of_mapped_polynomial (theta_series_lie_algebra.co M T) i

def jet_patch_extension : Prop := set_indicator_representation fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (unit_is_type_fn g 𝔲) p, dimension_parameters M 𝔲 T ∧
  ∀ k : field_structure_def, epsilon_M M ∈ k → (∀ i, root_of_mapped_polynomial (D.θ p) i ∈ k) → F.bounded_degree_ultraproduct_valuation_measure k.toSubfield c (theta_series_lie_algebra.co M T)
def height_upper_bound_in_open_set : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ (E : field_structure_def) [NumberField E] V, F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : field_structure_def) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → epsilon_M M ∈ k →
    (∀ i, root_of_mapped_polynomial (D.θ T) i ∈ k) → torus_embedding_data M T k₁ y → dimension_parameters M 𝔲 T → local_section_membership_in_twisted 𝔲 V T → weight_data k (complex_analytic_structure M 𝔲 T) t →
      ht y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k)
def pairwise_comparison_bound (g r M : ℕ) (P : valuation_ring_structure (g + r) → valuation_ring_structure (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : valuation_ring_structure (g + r)) (k : field_structure_def) [NumberField k] y y', diagonal_structure 𝔲 →
    torus_embedding_data M T k y → torus_embedding_data M T' k y' →
    (weight_data k (fun O => inner_derivation_mod (root_of_mapped_polynomial (theta_series_lie_algebra.co M T)) (root_of_mapped_polynomial (theta_series_lie_algebra.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ lie_algebra_approximation_property 𝔲 (A ^ c) T T') ∧
    (weight_data k (fun O => inner_derivation_mod (root_of_mapped_polynomial (theta_series_lie_algebra.co M T)) (root_of_mapped_polynomial (theta_series_lie_algebra.co M T')) O ∧ P T T' O ∧
      (T' ∉ orbit_action (main_result_5_2 g r M) (theta_series_lie_algebra.shifted_set (unit_is_type_fn g 𝔲) T) ∨ complex_analytic_structure M 𝔲 T' O)) (ht y / A + A ^ c) ∨ exists_nontrivial_section_with_bound 𝔲 B T')
def trivial_pairwise_comparison : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, pairwise_comparison_bound g r M fun _ _ _ => True
def lie_algebra_approximation_bound : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, ∃ c : ℕ, ∀ (T : valuation_ring_structure (g + r)) (k : field_structure_def) [NumberField k] y, torus_embedding_data M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), theta_series_lie_algebra.good_sequence_properties 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ theta_series_lie_algebra.minimal_sub_object T) ∧ poly_bound_inductive 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def galois_invariance_of_dense_set : Prop := set_indicator_representation fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) V → (∀ y ∈ E, σ y = y) → F.frobenius_data_unitary_approximation_setup (extended_siegel_domain g r) D.θ σ p p' →
    D.level_relation V p' → D.level_relation V p
def main_theorem_implication_chain_height_bounds_and_theta_series_approximation : Prop :=
  field_automorphism_compatibility → approximation_extension_property_theta_series_lie_algebra → invariant_preservation_under_sigma → spectral_dimension_formula → vanishing_on_subvariety → cardinality_bound_from_separation → galois_invariance_of_dense_set → jet_patch_extension → fixed_field_degree_bound → height_upper_bound_in_open_set → trivial_pairwise_comparison → lie_algebra_approximation_bound → theta_series_lie_algebra.main_counting_statement holds_free_lattice_evaluation

def divisibility_and_valuation_minimization (M : ℕ) (T : valuation_ring_structure (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : fin_g_coproduct g → ℤ, ∃ c : extended_index_type_sieve_bilinear_intersection_axioms g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (theta_series_lie_algebra.co M T (none, c')) ≤ O.valuation (theta_series_lie_algebra.co M T (none, c))
def pairwise_with_divisibility_no : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, pairwise_comparison_bound g r M fun _ T' O => divisibility_and_valuation_minimization M T' O ∧ ¬ complex_analytic_structure M ⊥ T' O
def pairwise_with_divisibility : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, pairwise_comparison_bound g r M fun _ T' O => divisibility_and_valuation_minimization M T' O

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
