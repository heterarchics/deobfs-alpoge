module
public import Proofs.norm_coverage_condition
public import Proofs.swap_weight_decomposition
public import Proofs.diophantine_approximation_frame

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure interpolation_data_structure {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
    (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  delta_mul_bound : delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹
  ok : K.bounded_family_condition algebraic_closure_Q_in_C a
  card : (Fintype.card ν : ℝ) ≤ r_val ^ 4
  equiv_extension_preserves_injectivity : proper_analytic_action_data (fun o γ => X γ o)
  monotone_in_c_independent_family_triangular_decomposition_3 : p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  lower_endpoint_bound : g.β ≤ lo
  lo_le : lo ≤ hi
  upper_bound_epsilon_bound_formulas_2 : hi ≤ g.β * r_val ^ 2
  aux_height : K.good_norm_condition (algebraic_closure_Q_in_C x)
  aux_height_data : K.good_norm_condition (algebraic_closure_Q_in_C y)
  ratio : (algebraic_closure_Q_in_C y : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C x
  curve_exponent_enumeration_injective : Function.Injective pos
  aux_height_data_2 : ∀ α, K.good_norm_condition (algebraic_closure_Q_in_C (pos α))
  pos_eq_x : pos α₀ = x
  y_not_in_range : y ∉ Set.range pos
  mu_in_range : ∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev weight_function_from_K {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)

structure swap_structure {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
    {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi') (sigma_or_identity : L ≃ₐ[ℚ] L) where
  C : Type
  [const_in_poly_filtration : Fintype C]
  [discriminant_of_z : DecidableEq C]
  card_eq_degree_pow_conductor : Fintype.card C = prime_ideal_degree p ^ prime_ideal_conductor p
  D : field_construction_data_main_existence_theorem_3 w sc g c (composite_structure x y) (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y) C p
  hD : decomposition_data_prop x y I.hxy X a sigma_or_identity g.β D.signed_divisors
  E : field_construction_data_main_existence_theorem_3 w sc g c (composite_structure x y) (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y) C p
  hE : decomposition_data_prop x y I.hxy X (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) σ lo E.signed_divisors
  c0_eq : E.c₀ = D.c₀
  term_mpxtrk : E.ul = D.ul
  good_tuple_approx : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) (sc.T ^ 5)⁻¹
  proper_analytic_action : ∀ X' : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun t α => X' (pos α) t) →
    good_tuple_approx.scaled_y0 X' = K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  neg_pos_vanishes : ∀ γ, γ ∉ Set.range pos → good_tuple_approx.part γ = 0
  swap_field : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Function.update pos α₀ y) σ (weight_function_from_K K)) (sc.T ^ 5)⁻¹
  swap_structure_field : ∀ X' : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun t α => X' (Function.update pos α₀ y α) t) →
    swap_field.scaled_y0 X' = K.U.combine_2 (fun α => algebraic_closure_Q_in_C (Function.update pos α₀ y α)) (K.weak_norm_gives_coverage fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  field_galois_swap_zero : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → swap_field.part γ = 0

attribute [instance] swap_structure.const_in_poly_filtration swap_structure.discriminant_of_z

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

def ghost_component_from_witt (v : shift_le_out.C) : w.W.M.F := Λ.scaled_y0 (Function.update X x (shift_le_out.D.def_height_bounds_and_constructions_4 v))

def U_linearity (v : shift_le_out.C) : w.W.M.F := shift_le_out.good_tuple_approx.scaled_y0 (Function.update X x (shift_le_out.D.def_height_bounds_and_constructions_4 v))

def u' : w.W.M.F := shift_le_out.swap_field.scaled_y0 X

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
