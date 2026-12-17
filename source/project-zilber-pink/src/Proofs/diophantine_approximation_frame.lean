module
public import Proofs.asymptotic_height_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace field_construction_data_main_existence_theorem_3

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}

def witt_congruence_pair (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : saturation_set → 𝓞 L, Loc V₀ ∧ probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x

def swapped_valuation_condition (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) (x : w.W.M.F) : Prop :=
  w.good_reduction_element sc (D.signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.signed_divisors.τ) (some (.inr ()), D.signed_divisors.τ)) D.signed_divisors.V x

end field_construction_data_main_existence_theorem_3

structure main_structure_main_existence_theorem (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (C : Type) [Fintype C] [DecidableEq C] (p : transcendental_witness L) where
  D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p
  E : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p
  X_eq : E.signed_divisors.X = D.signed_divisors.X
  Y_apply : E.Y = D.Y
  theta_level_eq : E.signed_divisors.T₀ = D.signed_divisors.T₀
  term_mpxtrk : E.ul = D.ul
  c0_eq : E.c₀ = D.c₀
  consistency_eq_beta : D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function = g.β
  r_val : ℝ
  h_lower_bound_17 : 100 ≤ r_val
  T_eq : sc.T = r_val ^ 30
  B : partition_block
  hB : B.Is fun o => (D.signed_divisors.X o, D.signed_divisors.T₀ o, D.Y o)
  fast_growth_property : partition_block
  hBX : fast_growth_property.Is D.signed_divisors.X
  sl3_matrix_instance : partition_block
  h_sl3_instance : sl3_matrix_instance.Is D.Y
  xs : C → w.W.M.F
  witt_congruence : ∀ v, D.witt_congruence_pair (D.ul v) (xs v)
  us : C → w.W.M.F
  witt_congruence_pair_2 : ∀ v, E.witt_congruence_pair (D.ul v) (us v)
  u' : w.W.M.F
  swapped_valuation_cond : E.swapped_valuation_condition u'
  eval_eq_at_base_valuation_bounds_existence_2 : ∀ v, p_adic_norm_formula (w.field_map p (xs v)) = p_adic_norm_formula (w.field_map p (xs D.c₀))
  eval_eq_at_base_valuation_bounds_existence_3 : ∀ v, p_adic_norm_formula (w.field_map p (us v)) = p_adic_norm_formula (w.field_map p (us D.c₀))
  invariant_2 : ∀ v, fin_sum_inclusion (w.field_map p (xs v)) (w.field_map p (us v)) = fin_sum_inclusion (w.field_map p (xs D.c₀)) (w.field_map p (us D.c₀))
  squared_eval_bound_valuation_bounds_existence_2 : p_adic_norm_formula (w.field_map p (xs D.c₀)) ^ 2 ≤ r_val ^ 6
  squared_eval_bound_valuation_bounds_existence_3 : p_adic_norm_formula (w.field_map p (us D.c₀)) ^ 2 ≤ r_val ^ 6
  squared_eval_u_prime_bound : p_adic_norm_formula (w.field_map p u') ^ 2 ≤ r_val ^ 6
  delta_mul_preserves_relation : ℝ
  delta_mul_preserves_relation_2 : 0 ≤ delta_mul_preserves_relation
  delta_mul_bound : delta_mul_preserves_relation ≤ r_val ^ (-145 : ℤ)
  diff_squared_evals_bound : |p_adic_norm_formula (w.field_map p u') ^ 2 - p_adic_norm_formula (w.field_map p (us D.c₀)) ^ 2| ≤ delta_mul_preserves_relation
  field_power_bound : p_adic_norm_formula (w.field_map p (us D.c₀)) ^ 2 ≤ E.extended_sum_with_sigma + delta_mul_preserves_relation
  power_le_bound_from_chain : E.extended_sum_with_sigma + E.def_height_bounds_and_constructions_5 ≤ p_adic_norm_formula (w.field_map p (us D.c₀)) ^ 2 + delta_mul_preserves_relation
  bound_valuation_bounds_existence : fin_sum_inclusion (w.field_map p (xs D.c₀)) (D.is_eisenstein_conjugate D.signed_divisors.X) ≤ D.base_sum_none + delta_mul_preserves_relation
  bound_u_prime : fin_sum_inclusion (w.field_map p u') (D.is_eisenstein_conjugate D.Y) ≤ E.base_sum_none + delta_mul_preserves_relation
  h_delta_inner_product : -delta_mul_preserves_relation ≤ fin_sum_inclusion (w.field_map p u') (w.field_map p (fast_growth_property.neg_2 w.W))
  negY : -(D.def_height_bounds_and_constructions_5 + delta_mul_preserves_relation) ≤ fin_sum_inclusion (w.field_map p (xs D.c₀)) (w.field_map p (sl3_matrix_instance.neg_2 w.W))
  is_orthogonal_pair_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B.top w.W)) (w.field_map p (B.neg_2 w.W))
  is_orth_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (fast_growth_property.top w.W)) (w.field_map p (fast_growth_property.neg_2 w.W))
  h_orthogonal_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.neg_2 w.W))
  is_orthogonal : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.neg_2 w.W)) (w.field_map p u')
  orthogonal_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (fast_growth_property.top w.W)) (w.field_map p (fast_growth_property.neg_2 w.W)) (w.field_map p (xs D.c₀))
  energy_bound_E : E.base_sum_none ≤ r_val
  squared_measure_bound_X : p_adic_norm_formula (D.is_eisenstein_conjugate D.signed_divisors.X) ^ 2 ≤ r_val
  squared_measure_bound_Y : p_adic_norm_formula (D.is_eisenstein_conjugate D.Y) ^ 2 ≤ r_val
  height_bound_for_large_conductor : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q →
    (w.res p).integrated E.cur.D.prime_power_vanishing OnePoint.infty q ≤ E.error_bound_expression_height_bounds_and_constructions (6 * E.tolerance_epsilon * √sc.T)

namespace main_structure_main_existence_theorem

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.field_map p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.field_map p (S.us v)

def base_x_squared : ℝ := p_adic_norm_formula (S.Φ S.D.c₀) ^ 2

def base_u_squared : ℝ := p_adic_norm_formula (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.r_val ^ (-40 : ℤ)).toNNReal

def epsilon_param : ℝ := g.β * S.r_val ^ (-140 : ℤ)

def good_zeta_condition (ζ : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M) (shifted_family HI : ℝ≥0) (extended_sum_with_sigma def_height_bounds_and_constructions_5 : ℝ) : Prop :=
  ζ.martingale_integrable ∧ p_adic_norm_formula ζ ^ 2 ≤ S.base_x_squared + S.r_val ^ (-200 : ℤ) ∧
  (HI : ℝ) * def_height_bounds_and_constructions_5 - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (HI • S.E.is_eisenstein_conjugate S.E.Y) ζ - ζ.digit_weighted_with_piecewise_gamma ∧
  (∀ v, (shifted_family : ℝ) * extended_sum_with_sigma - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.derivation_image (S.E.scaled_y0 v) (shifted_family • S.E.is_eisenstein_conjugate fun o => (S.E.def_height_bounds_and_constructions_4 v o, S.E.signed_divisors.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * shifted_family : ℝ≥0) : ℝ) * S.base_x_squared - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.derivation_image (S.E.scaled_y0 v) ((S.δ * shifted_family) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (extended_sum_with_sigma + def_height_bounds_and_constructions_5) - S.epsilon_param ≤ HI * fin_sum_inclusion ζ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction p.1.P) (w.field_map p (S.B.neg_2 w.W)))

end main_structure_main_existence_theorem

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
