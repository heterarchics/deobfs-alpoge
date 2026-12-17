module
public import Proofs.lattice_approximation_data
public import Proofs.frobenius_operator_estimate
import Proofs.frobenius_lift_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_construction_data_lattice_approximation_and_height_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

def iterate_D_from_D : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) S.R := (martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction p.1.P) (M := S.R))^[Q.b] Q.D.def_height_bounds_and_constructions_2

def iterate_E_from_E : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) S.R := (martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction p.1.P) (M := S.R))^[Q.b'] Q.E.def_height_bounds_and_constructions_2

theorem exists_lift_matching_D_and_E (v : C) : ∃ s : algebraic_closure_zmod p.1.P,
    (prime_field_construction p.1.P).up Q.b (s : OnePoint (algebraic_closure_zmod p.1.P)) = Q.D.def_height_bounds_and_constructions_3 v ∧
      (prime_field_construction p.1.P).up Q.b' (s : OnePoint (algebraic_closure_zmod p.1.P)) = Q.E.def_height_bounds_and_constructions_3 v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frobenius_lift_formula, h1]
    rfl
  · rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frobenius_lift_formula, h2]
    show _ = ((p.1.ι (Q.E.theta_automorphic_forms.τ • Q.E.ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))
    rw [Q.term_yvutsn]

theorem both_iterates_satisfy_property : Q.iterate_D_from_D.martingale_integrable ∧ Q.iterate_E_from_E.martingale_integrable := by
  exact ⟨additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.property_2 _ Q.D.property_2, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.property_2 _ Q.E.property_2⟩

theorem pull_ratio_invariant : Q.iterate_D_from_D.sup_value = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.def_height_bounds_and_constructions_2.sup_value ∧ Q.iterate_E_from_E.sup_value = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.def_height_bounds_and_constructions_2.sup_value := by
  exact ⟨additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.as_sup _ Q.D.property_2, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.as_sup _ Q.E.property_2⟩

theorem iterate_preserves_invariants (y : S.R.F) : norm_from_origin Q.iterate_D_from_D = norm_from_origin Q.D.def_height_bounds_and_constructions_2 ∧ norm_from_origin Q.iterate_E_from_E = norm_from_origin Q.E.def_height_bounds_and_constructions_2 ∧
    inner_product_form Q.iterate_D_from_D (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) y) = inner_product_form Q.D.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) y) ∧
    inner_product_form Q.iterate_E_from_E (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) y) = inner_product_form Q.E.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) y) := by
  exact ⟨additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.eq_norm_x _ _, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.eq_norm_x _ _,
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frobenius_preserves_pairing _ _ _, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frobenius_preserves_pairing _ _ _⟩

theorem beta_pull_scaling (s : OnePoint (algebraic_closure_zmod p.1.P)) (z : S.R.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.iterate_D_from_D =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * martingale_type_via_monotone_linear_growth.lipschitz_extension ((prime_field_construction p.1.P).up Q.b s) z Q.D.def_height_bounds_and_constructions_2 ∧
      martingale_type_via_monotone_linear_growth.lipschitz_extension s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.iterate_E_from_E =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * martingale_type_via_monotone_linear_growth.lipschitz_extension ((prime_field_construction p.1.P).up Q.b' s) z Q.E.def_height_bounds_and_constructions_2 := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold iterate_D_from_D
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frame_value_subtraction, div_self (hP _), one_smul]
  · unfold iterate_E_from_E
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frame_value_subtraction, div_self (hP _), one_smul]

end main_construction_data_lattice_approximation_and_height_bounds

end spectral_character_approximation.lattice_approximation_and_height_bounds
