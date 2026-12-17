module
public import Proofs.norm_coverage_conditions
public import Proofs.weight_swap_decomposition
public import Proofs.diophantine_approximation_estimates

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure interpolation_data_structure {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
    (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  delta_mul_bound : delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹
  ok : K.bounded_family_condition reindexed_Q a
  card : (Fintype.card ν : ℝ) ≤ r_val ^ 4
  unit_interval_measure : uniform_random_variable (fun o γ => X γ o)
  dyadic_indicator_sum_bound : norm_from_origin (Λ.def_height_bounds_and_constructions_3 X) ^ 2 ≤ r_val ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  lower_endpoint_bound : g.β ≤ lo
  lo_le : lo ≤ hi
  times_exp_le_beta_T_sq : hi ≤ g.β * r_val ^ 2
  aux_height_2 : K.good_norm_condition (reindexed_Q x)
  aux_height_data_3 : K.good_norm_condition (reindexed_Q y)
  ratio : (reindexed_Q y : ℝ) * K.Γ ≤ reindexed_Q x
  curve_exponent_enumeration_injective : Function.Injective pos
  aux_height_data_5 : ∀ α, K.good_norm_condition (reindexed_Q (pos α))
  pos_eq_x : pos α₀ = x
  y_not_in_range : y ∉ Set.range pos
  mu_in_range : ∀ m μ, (auxiliary_nonneg_function g (K.iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev weight_function_from_K {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)

structure swap_structure {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
    {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi') (sigma_or_identity : L ≃ₐ[ℚ] L) where
  C : Type
  [const_in_poly_filtration : Fintype C]
  [discriminant_of_z : DecidableEq C]
  card_eq_degree_pow_conductor : Fintype.card C = prime_ideal_degree p ^ prime_ideal_conductor p
  D : lattice_search_data w sc g c (ne_pair_subtype x y) (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y) C p
  hD : decomposition_data_prop x y I.hxy X a sigma_or_identity g.β D.theta_automorphic_forms
  E : lattice_search_data w sc g c (ne_pair_subtype x y) (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y) C p
  hE : decomposition_data_prop x y I.hxy X (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) σ lo E.theta_automorphic_forms
  c0_eq : E.c₀ = D.c₀
  term_yvutsn : E.ul = D.ul
  good_tuple_approx_2 : w.approximation_data_field_sieve_construction sc ν reindexed_Q (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) (sc.T ^ 5)⁻¹
  proper_analytic_action_2 : ∀ X' : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ), uniform_random_variable (fun t α => X' (pos α) t) →
    good_tuple_approx_2.def_height_bounds_and_constructions_3 X' = K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  neg_pos_vanishes : ∀ γ, γ ∉ Set.range pos → good_tuple_approx_2.part γ = 0
  swap_field : w.approximation_data_field_sieve_construction sc ν reindexed_Q (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Function.update pos α₀ y) σ (weight_function_from_K K)) (sc.T ^ 5)⁻¹
  swap_structure_field : ∀ X' : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ), uniform_random_variable (fun t α => X' (Function.update pos α₀ y α) t) →
    swap_field.def_height_bounds_and_constructions_3 X' = K.U.combine_x (fun α => reindexed_Q (Function.update pos α₀ y α)) (K.weak_norm_gives_coverage fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  field_galois_swap_zero : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → swap_field.part γ = 0

attribute [instance] swap_structure.const_in_poly_filtration swap_structure.discriminant_of_z

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

def choose_preimage_sub (v : tangent_cone_condition.C) : w.W.M.F := Λ.def_height_bounds_and_constructions_3 (Function.update X x (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v))

def updated_factorization_valuation_bounds_existence_3 (v : tangent_cone_condition.C) : w.W.M.F := tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 (Function.update X x (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v))

def u' : w.W.M.F := tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
