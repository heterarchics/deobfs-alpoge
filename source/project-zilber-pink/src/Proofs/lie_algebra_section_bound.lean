import Proofs.complexified_matrix_lie
import Proofs.theta_series_height_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev algebraic_structure_data_centralizer_adjoin_approximation (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def scaling_factor_existence {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def mod_p_map (S : Matrix (Fin r) (Fin r) ℚ) (m : algebraic_structure_data_centralizer_adjoin_approximation r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def automorphic_data_structure_automorphic_equivariance_bounds (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def lie_algebra_approximation_property (𝔲 : Sub r) (X : ℝ) (T T' : triplet_structure (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  theta_series_lie_algebra.good_sequence_properties 𝔮 (combine_integrals T T') ∧ spectral_gap_data 𝔮 N ∧
    ∀ T₀ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T, ∀ T'' ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔮 (combine_integrals T₀ T'') → T'' ∈ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T') T'
def exists_nontrivial_section_with_bound (𝔲 : Sub r) (B : ℕ) (T : triplet_structure (g + r)) : Prop := ∃ 𝔫, theta_series_lie_algebra.compatible_tau_lie 𝔫 T ∧ theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T ∧
  ¬ theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T ∧ spectral_gap_data 𝔫 B
def toroidal_decomposition_data (M : ℕ) (𝔲 : Sub r) (T : triplet_structure (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) (c : Option (algebraic_structure_data_centralizer_adjoin_approximation r) → separating_model_data g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * mod_p_map S m = 0) ∧
    (∀ o c', O.valuation (theta_series_lie_algebra.co M T (o, c')) ≤ O.valuation (theta_series_lie_algebra.co M T (o, c o))) ∧
    O.valuation (∏ m, (theta_series_lie_algebra.co M T (some m, c (some m)) / theta_series_lie_algebra.co M T (none, c none)) ^ χ m) ≠ 1
def seminorm_structure (M : ℕ) (𝔲 : Sub r) (T : triplet_structure (g + r)) : Prop := ∃ (s : Finset (algebraic_structure_data_centralizer_adjoin_approximation r)) (c : Option (algebraic_structure_data_centralizer_adjoin_approximation r) → separating_model_data g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => mod_p_map S.1 m.1) ∧ theta_series_lie_algebra.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, theta_series_lie_algebra.co M T (some m, c (some m)) = theta_series_lie_algebra.co M T (none, c none)
def local_section_membership_in_twisted (𝔲 : Sub r) (V : Set (triplet_structure (g + r))) (p : triplet_structure (g + r)) : Prop := ∀ T : ℂ → triplet_structure (g + r), analytic_matrix_path_property T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → is_algebraically_dependent 1 (matrix_eq_entrywise T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p
def family_of_points (M : ℕ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) (y : coefficient_sum_type g r M × coefficient_sum_type g r M → k) : Prop :=
  T ∈ extended_siegel_domain g r ∧ epsilon_M M ∈ k ∧ ∀ i, (y i : ℂ) = scaling_factor_existence (theta_series_lie_algebra.co M T) i

def jet_patch_extension : Prop := set_indicator_representation fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p, seminorm_structure M 𝔲 T ∧
  ∀ k : vector_field_and_frame_conditions, epsilon_M M ∈ k → (∀ i, scaling_factor_existence (D.θ p) i ∈ k) → F.bounded_field_degree k.toSubfield c (theta_series_lie_algebra.co M T)
def height_upper_bound_in_open_set : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ (E : vector_field_and_frame_conditions) [NumberField E] V, F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : vector_field_and_frame_conditions) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → epsilon_M M ∈ k →
    (∀ i, scaling_factor_existence (D.θ T) i ∈ k) → family_of_points M T k₁ y → seminorm_structure M 𝔲 T → local_section_membership_in_twisted 𝔲 V T → p_adic_condition k (toroidal_decomposition_data M 𝔲 T) t →
      ht y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k)
def pairwise_comparison_bound (g r M : ℕ) (P : triplet_structure (g + r) → triplet_structure (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y y', automorphic_data_structure_automorphic_equivariance_bounds 𝔲 →
    family_of_points M T k y → family_of_points M T' k y' →
    (p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ lie_algebra_approximation_property 𝔲 (A ^ c) T T') ∧
    (p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ P T T' O ∧
      (T' ∉ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) ∨ toroidal_decomposition_data M 𝔲 T' O)) (ht y / A + A ^ c) ∨ exists_nontrivial_section_with_bound 𝔲 B T')
def trivial_condition_all_g : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, pairwise_comparison_bound g r M fun _ _ _ => True
def lie_algebra_approximation_bound : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, ∃ c : ℕ, ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), theta_series_lie_algebra.good_sequence_properties 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ theta_series_lie_algebra.minimal_sub_object T) ∧ spectral_gap_data 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def galois_invariance_of_dense_set : Prop := set_indicator_representation fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) V → (∀ y ∈ E, σ y = y) → F.filtered_module_data (extended_siegel_domain g r) D.θ σ p p' →
    D.level_relation V p' → D.level_relation V p
def main_theorem_implication_chain_height_bounds_and_theta_series_approximation : Prop :=
  self_referential_minimal_divisor → approximation_extension_property_theta_series_lie_algebra → invariant_preservation_under_sigma → spectral_dimension_formula → vanishing_on_subvariety → cardinality_bound_from_separation → galois_invariance_of_dense_set → jet_patch_extension → extension_existence_property → height_upper_bound_in_open_set → trivial_condition_all_g → lie_algebra_approximation_bound → theta_series_lie_algebra.main_counting_statement holds_free_lattice_evaluation

def divisibility_and_valuation_minimization (M : ℕ) (T : triplet_structure (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : fin_g_coproduct g → ℤ, ∃ c : separating_model_data g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (theta_series_lie_algebra.co M T (none, c')) ≤ O.valuation (theta_series_lie_algebra.co M T (none, c))
def apply_h_to_D_from_S2 : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, pairwise_comparison_bound g r M fun _ T' O => divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O
def pairwise_with_divisibility : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, pairwise_comparison_bound g r M fun _ T' O => divisibility_and_valuation_minimization M T' O

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
