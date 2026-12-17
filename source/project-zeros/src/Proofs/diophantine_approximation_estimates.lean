module
public import Proofs.height_error_bounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}

def corner_distance_structure (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : product_finite_type → 𝓞 L, Loc V₀ ∧ probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x

def swapped_covering_condition (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) (x : w.W.M.F) : Prop :=
  w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ)) D.theta_automorphic_forms.V x

end lattice_search_data

structure main_structure_main_existence_theorem (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] (p : place_type_measure_minkowski_constructions L) where
  D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p
  E : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p
  X_eq : E.theta_automorphic_forms.X = D.theta_automorphic_forms.X
  Y_apply : E.Y = D.Y
  theta_level_eq : E.theta_automorphic_forms.T₀ = D.theta_automorphic_forms.T₀
  term_yvutsn : E.ul = D.ul
  c0_eq : E.c₀ = D.c₀
  consistency_eq_beta : D.theta_automorphic_forms.scaled_power_matrix = g.β
  r_val : ℝ
  h_lower_bound_25 : 100 ≤ r_val
  T_eq : sc.T = r_val ^ 30
  B : partition_block
  hB : B.Is fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o)
  inductive_hypothesis_statement_inductive_bound_existence : partition_block
  hBX : inductive_hypothesis_statement_inductive_bound_existence.Is D.theta_automorphic_forms.X
  sl3_matrix_instance : partition_block
  h_sl3_instance : sl3_matrix_instance.Is D.Y
  xs : C → w.W.M.F
  witt_congruence_2 : ∀ v, D.corner_distance_structure (D.ul v) (xs v)
  us : C → w.W.M.F
  witt_congruence_pair : ∀ v, E.corner_distance_structure (D.ul v) (us v)
  u' : w.W.M.F
  swapped_valuation_cond : E.swapped_covering_condition u'
  eval_eq_at_base_valuation_bounds_existence_2 : ∀ v, norm_from_origin (w.field_map p (xs v)) = norm_from_origin (w.field_map p (xs D.c₀))
  eval_eq_at_base_valuation_bounds_existence_3 : ∀ v, norm_from_origin (w.field_map p (us v)) = norm_from_origin (w.field_map p (us D.c₀))
  invariant_x : ∀ v, inner_product_form (w.field_map p (xs v)) (w.field_map p (us v)) = inner_product_form (w.field_map p (xs D.c₀)) (w.field_map p (us D.c₀))
  squared_eval_bound_valuation_bounds_existence_2 : norm_from_origin (w.field_map p (xs D.c₀)) ^ 2 ≤ r_val ^ 6
  squared_eval_bound_valuation_bounds_existence_3 : norm_from_origin (w.field_map p (us D.c₀)) ^ 2 ≤ r_val ^ 6
  squared_eval_u_prime_bound : norm_from_origin (w.field_map p u') ^ 2 ≤ r_val ^ 6
  delta_mul_preserves_relation : ℝ
  delta_mul_preserves_relation_2 : 0 ≤ delta_mul_preserves_relation
  delta_mul_bound : delta_mul_preserves_relation ≤ r_val ^ (-145 : ℤ)
  diff_squared_evals_bound : |norm_from_origin (w.field_map p u') ^ 2 - norm_from_origin (w.field_map p (us D.c₀)) ^ 2| ≤ delta_mul_preserves_relation
  field_power_bound : norm_from_origin (w.field_map p (us D.c₀)) ^ 2 ≤ E.extended_sum_with_sigma + delta_mul_preserves_relation
  power_le_bound_from_chain : E.extended_sum_with_sigma + E.def_height_bounds_and_constructions_5 ≤ norm_from_origin (w.field_map p (us D.c₀)) ^ 2 + delta_mul_preserves_relation
  bound_valuation_bounds_existence : inner_product_form (w.field_map p (xs D.c₀)) (D.field_access D.theta_automorphic_forms.X) ≤ D.base_sum_none + delta_mul_preserves_relation
  bound_u_prime : inner_product_form (w.field_map p u') (D.field_access D.Y) ≤ E.base_sum_none + delta_mul_preserves_relation
  h_delta_inner_product : -delta_mul_preserves_relation ≤ inner_product_form (w.field_map p u') (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W))
  negY : -(D.def_height_bounds_and_constructions_5 + delta_mul_preserves_relation) ≤ inner_product_form (w.field_map p (xs D.c₀)) (w.field_map p (sl3_matrix_instance.tag_negate w.W))
  is_orthogonal_pair_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B.top w.W)) (w.field_map p (B.tag_negate w.W))
  is_orth_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W))
  h_orthogonal_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.tag_negate w.W))
  is_orthogonal_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) (w.field_map p u')
  orthogonal_all_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W)) (w.field_map p (xs D.c₀))
  energy_bound_E : E.base_sum_none ≤ r_val
  squared_measure_bound_X : norm_from_origin (D.field_access D.theta_automorphic_forms.X) ^ 2 ≤ r_val
  squared_measure_bound_Y : norm_from_origin (D.field_access D.Y) ^ 2 ≤ r_val
  height_bound_for_large_conductor : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q →
    (w.res p).integrated E.cur.D.mk_step_function_data OnePoint.infty q ≤ E.residual_bound_expression (6 * E.tolerance_epsilon * √sc.T)

namespace main_structure_main_existence_theorem

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}
  (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.field_map p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.field_map p (S.us v)

def base_x_squared : ℝ := norm_from_origin (S.Φ S.D.c₀) ^ 2

def base_u_squared : ℝ := norm_from_origin (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.r_val ^ (-40 : ℤ)).toNNReal

def epsilon_param : ℝ := g.β * S.r_val ^ (-140 : ℤ)

def good_zeta_condition (ζ : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M) (shifted_family HI : ℝ≥0) (extended_sum_with_sigma def_height_bounds_and_constructions_5 : ℝ) : Prop :=
  ζ.martingale_integrable ∧ norm_from_origin ζ ^ 2 ≤ S.base_x_squared + S.r_val ^ (-200 : ℤ) ∧
  (HI : ℝ) * def_height_bounds_and_constructions_5 - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (HI • S.E.field_access S.E.Y) ζ - ζ.sup_value ∧
  (∀ v, (shifted_family : ℝ) * extended_sum_with_sigma - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (S.E.def_height_bounds_and_constructions_3 v) (shifted_family • S.E.field_access fun o => (S.E.def_height_bounds_and_constructions_4 v o, S.E.theta_automorphic_forms.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * shifted_family : ℝ≥0) : ℝ) * S.base_x_squared - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (S.E.def_height_bounds_and_constructions_3 v) ((S.δ * shifted_family) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (extended_sum_with_sigma + def_height_bounds_and_constructions_5) - S.epsilon_param ≤ HI * inner_product_form ζ (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) (w.field_map p (S.B.tag_negate w.W)))

end main_structure_main_existence_theorem

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
