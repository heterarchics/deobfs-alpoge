module

public import Proofs.restricted_function_eval
public import Proofs.symmetric_approximation_bound
public import Proofs.swap_prod_evaluation
public import Proofs.discriminant_weight_vanishing
public import Proofs.weighted_sum_lower_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem diophantine_approximation_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      inner_product_form (E.S.residual_map (F.indexed_c j)) (E.S.residual_map (F.idempotent_decomposition_properties w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ inner_product_form (F.indexed_c j) (F.idempotent_decomposition_properties w) := by
  intro κ k
  obtain ⟨k', c₁, h_o_exists⟩ := main_approximation_theorem_diophantine_approximation_main_10 (L := L) (κ + 1) k
  obtain ⟨c₂, h_has_fderiv_2⟩ := inverse_power_approximation_diophantine_approximation_main_10 hH k'
  obtain ⟨c₃, unit_factorization_2⟩ := existence_of_constants (L := L)
  obtain ⟨c₄, solution_bundle_eq⟩ := weight_bound_existence (L := L) κ
  obtain ⟨h_witness_20, h_extra_hypothesis_4⟩ := discriminant_weighted_bounds.exists_good_evaluation (L := L)
  obtain ⟨c₆, h_covering_condition⟩ := discriminant_weighted_bounds.lower_bound_weighted_sum hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_witness_20 c₆)))), ?_⟩
  intro E hE F hM w j hw1 w_nonzero
  refine ⟨?_, h_covering_condition E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) F hM w j hw1 w_nonzero⟩
  obtain ⟨h_good_regime, depth_bound_hypothesis, -, -⟩ := unit_factorization_2 E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) F
  obtain ⟨w_obtained_pair, -⟩ := h_has_fderiv_2 E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) F
  obtain ⟨lin_form_lower_bnd, -, h_red⟩ := solution_bundle_eq E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, encoding_bound_2, h_encoding⟩ := h_extra_hypothesis_4 E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.m_ge_one
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have witt_map_eq : (F.m : ℝ) ≤ E.Z := F.m_le_z
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have h_cubic_identity_2 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h_last_result : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have h_j_comp_u : E.family_independence (fun _ : Unit => E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) :=
    independent_family_measure.indep_equiv_map ((vector_properties F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := h_o_exists E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω))
    (F.idempotent_decomposition_properties w) hcard witt_map_eq h_cubic_identity_2 (fun _ => h_good_regime F.c (by simp) F.q (by simp)) (fun _ => w_obtained_pair)
    (fun _ => depth_bound_hypothesis F.q (by simp)) h_j_comp_u encoding_bound_2 (fun _ => h_encoding) lin_form_lower_bnd h_red (discriminant_weighted_bounds.vanishing_weight_independence E F w j w_nonzero)
  have hsum : E.product_construction_diophantine_approximation_main_10 (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) = F.indexed_c j := by
    simp only [product_construction_diophantine_approximation_main_10, Finset.univ_unique, finprod_singleton, construction_parameters_structure.indexed_c]
  rw [hsum] at key
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation

end
