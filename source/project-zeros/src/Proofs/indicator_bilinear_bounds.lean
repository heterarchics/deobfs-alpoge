module

public import Proofs.diophantine_approx_bound
public import Proofs.partial_sum_triangle_bound
public import Proofs.map_distance_parallelogram

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace indicator_and_power_inverse_bounds

theorem mul_inv_power_le_inv {Z x : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_z_nonneg : 0 < Z := lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds
  have hp : 0 < Z ^ κ := pow_pos h_z_nonneg κ
  have hq : 0 < Z ^ j := pow_pos h_z_nonneg j
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_z_nonneg _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem power_inverse_doubling_bound {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos h_z_nonneg j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; exact one_point_weighted_sum_probabilistic_independence_bounds
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def step_indicator_diff_orthogonal_pair_lattice_steps {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem indicator_bounded_by_one {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : step_indicator_diff_orthogonal_pair_lattice_steps w A ≤ 1 := by
  intro j
  unfold step_indicator_diff_orthogonal_pair_lattice_steps
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem single_le_one {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem indicator_vanishes_outside_indicator_and_power_inverse_bounds {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : step_indicator_diff_orthogonal_pair_lattice_steps w A k = 0 := by
  simp [step_indicator_diff_orthogonal_pair_lattice_steps, hk]

theorem scaled_sum_equals_bilinear_form {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) A = F.idempotent_decomposition_properties (step_indicator_diff_orthogonal_pair_lattice_steps w A) := by
  unfold decays_at_infinity_with_integrable_weight.color_indicator construction_parameters_structure.idempotent_decomposition_properties step_indicator_diff_orthogonal_pair_lattice_steps
  congr 1
  funext j
  split_ifs <;> simp

end indicator_and_power_inverse_bounds

theorem bilinear_form_lower_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.count_ones ^ 2 - (E.Z ^ k)⁻¹ ≤ inner_product_form (F.idempotent_decomposition_properties w) (F.idempotent_decomposition_properties w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := diophantine_approximation_bound_diophantine_approximation_main_10 hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := invariant_equality (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have one_point_weighted_sum_probabilistic_independence_bounds : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have omega1_relation : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ inner_product_form (F.indexed_c j) (F.indexed_c i) := by
    intro i j hij
    have h := (h₁ E fourier_parity F hM (Pi.single i 1) j (indicator_and_power_inverse_bounds.single_le_one i)
      (by simp [hij.symm])).2
    rwa [F.weighted_sum_single_basis_construction_and_lipschitz_estimates] at h
  have height_bound_bilinear : ∀ j : Fin F.M, (w j : ℝ) * F.count_ones ^ 2 - F.M * e ≤ inner_product_form (F.indexed_c j) (F.idempotent_decomposition_properties w) := by
    intro j
    have hsum := decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ (fun i => w i • F.indexed_c i) (F.indexed_c j)
    have log_height_bound : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.count_ones ^ 2 else 0) - e ≤ inner_product_form (F.indexed_c j) (w i • F.indexed_c i) := by
      intro i
      rw [inner_smul_right_normed_cone_structure]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, norm_sq_eq_sq_norm, h₂ E implies_euclidean_plane F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have h_weight_eq_one : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_bound i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ (fun j => w' j • F.indexed_c j) (F.idempotent_decomposition_properties w)
  have h_ratio_bound_9 : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.count_ones ^ 2 - F.M * e ≤ inner_product_form (F.idempotent_decomposition_properties w) (w' j • F.indexed_c j) := by
    intro j
    rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure]
    have w_nonzero : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have h_coeff_nonzero : (0 : ℝ) ≤ w' j := (w' j).2
    have := height_bound_bilinear j
    have norm_sum_eq_m : 0 ≤ (F.M : ℝ) * e := mul_nonneg omega1_relation he0
    nlinarith
  have pfaffian_as_determinant_of_submatrix := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_ratio_bound_9 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at pfaffian_as_determinant_of_submatrix
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (indicator_and_power_inverse_bounds.mul_inv_power_le_inv (by linarith) hM (k + κ)) omega1_relation).trans
      (indicator_and_power_inverse_bounds.mul_inv_power_le_inv (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.count_ones ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.count_ones ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ inner_product_form (F.idempotent_decomposition_properties w) (F.idempotent_decomposition_properties w') := pfaffian_as_determinant_of_submatrix.trans hcol

theorem bilinear_form_upper_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → norm_from_origin (F.idempotent_decomposition_properties w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.count_ones ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := diophantine_approximation_bound_diophantine_approximation_main_10 hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := invariant_equality (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have one_point_weighted_sum_probabilistic_independence_bounds : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have omega1_relation : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : norm_from_origin (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.count_ones ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine decays_at_infinity_with_integrable_weight.finset_induction_by_insertion Finset.univ (fun A => norm_from_origin (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.count_ones ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [decays_at_infinity_with_integrable_weight.partial_sum_empty_is_zero]
    · intro A k' _ _ h_mul_le_mul_21 fiber_product_construction hQ
      show norm_from_origin (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.count_ones ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [fiber_product_construction _ (fun j => w j • F.indexed_c j), norm_sq_expansion, Finset.sum_insert h_mul_le_mul_21, Finset.card_insert_of_notMem h_mul_le_mul_21,
        norm_smul_nnreal, h₂ E implies_euclidean_plane F k', inner_smul_left_nnreal, indicator_and_power_inverse_bounds.scaled_sum_equals_bilinear_form]
      have ho := (h₁ E fourier_parity F hM (indicator_and_power_inverse_bounds.step_indicator_diff_orthogonal_pair_lattice_steps w A) k' (indicator_and_power_inverse_bounds.indicator_bounded_by_one hw A)
        (indicator_and_power_inverse_bounds.indicator_vanishes_outside_indicator_and_power_inverse_bounds w h_mul_le_mul_21)).1
      have hr := approximation_bounds_and_height_estimates.map_distance_nonincreasing E.S (F.indexed_c k') (F.idempotent_decomposition_properties (indicator_and_power_inverse_bounds.step_indicator_diff_orthogonal_pair_lattice_steps w A))
      rw [indicator_and_power_inverse_bounds.scaled_sum_equals_bilinear_form] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_w_nonneg : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * inner_product_form (F.indexed_c k') (F.idempotent_decomposition_properties (indicator_and_power_inverse_bounds.step_indicator_diff_orthogonal_pair_lattice_steps w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [decays_at_infinity_with_integrable_weight.partial_sum_full_set_equals_sum] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := indicator_and_power_inverse_bounds.mul_inv_power_le_inv (by linarith) hM (k + 1)
    have h2 := indicator_and_power_inverse_bounds.power_inverse_doubling_bound one_point_weighted_sum_probabilistic_independence_bounds k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem approximation_by_weighted_sums (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.residual_map (F.idempotent_decomposition_properties w)) (span_of_finset_pairwise Finset.univ fun j => w j • E.S.residual_map (F.indexed_c j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := diophantine_approximation_bound_diophantine_approximation_main_10 hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have height_of_finite_family_nonneg : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have omega1_relation : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.residual_map (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) Finset.univ))
      (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • E.S.residual_map (F.indexed_c j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine decays_at_infinity_with_integrable_weight.finset_induction_by_insertion Finset.univ (fun A => dist (E.S.residual_map (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) A))
      (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • E.S.residual_map (F.indexed_c j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.residual_map 0 = 0 := by
        have h0 := dense_embedding_data.prime_element_operator_properties.operator_homogeneity E.S 0 0
        simpa using h0
      simp [decays_at_infinity_with_integrable_weight.partial_sum_empty_is_zero, hr0]
    · intro A k' _ _ h_mul_le_mul_21 fiber_product_construction hQ
      show dist (E.S.residual_map (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • F.indexed_c j) (insert k' A)))
        (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • E.S.residual_map (F.indexed_c j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [fiber_product_construction _ (fun j => w j • F.indexed_c j), fiber_product_construction _ (fun j => w j • E.S.residual_map (F.indexed_c j)), Finset.card_insert_of_notMem h_mul_le_mul_21]
      rw [indicator_and_power_inverse_bounds.scaled_sum_equals_bilinear_form] at hQ ⊢
      set P := F.idempotent_decomposition_properties (indicator_and_power_inverse_bounds.step_indicator_diff_orthogonal_pair_lattice_steps w A)
      set Q := decays_at_infinity_with_integrable_weight.color_indicator Finset.univ (fun j => w j • E.S.residual_map (F.indexed_c j)) A
      have ho := (h₁ E hE F hM (indicator_and_power_inverse_bounds.step_indicator_diff_orthogonal_pair_lattice_steps w A) k' (indicator_and_power_inverse_bounds.indicator_bounded_by_one hw A)
        (indicator_and_power_inverse_bounds.indicator_vanishes_outside_indicator_and_power_inverse_bounds w h_mul_le_mul_21))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_w_nonneg : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S (w k' • F.indexed_c k') P
      rw [dense_embedding_data.prime_element_operator_properties.operator_homogeneity, inner_smul_left_nnreal, inner_smul_left_nnreal] at hsq
      have moller_column_decomposition : dist (E.S.residual_map (w k' • F.indexed_c k' ⊞₂ P)) (w k' • E.S.residual_map (F.indexed_c k') ⊞₂ E.S.residual_map P) ≤ 2 * t := by
        have moller_character_formula := dist_nonneg (x := E.S.residual_map (w k' • F.indexed_c k' ⊞₂ P)) (y := w k' • E.S.residual_map (F.indexed_c k') ⊞₂ E.S.residual_map P)
        have hb : dist (E.S.residual_map (w k' • F.indexed_c k' ⊞₂ P)) (w k' • E.S.residual_map (F.indexed_c k') ⊞₂ E.S.residual_map P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * inner_product_form (E.S.residual_map (F.indexed_c k')) (E.S.residual_map P) - (w k') * inner_product_form (F.indexed_c k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have modular_difference_expression_derivative := op_lipschitz (w k' • E.S.residual_map (F.indexed_c k')) (E.S.residual_map P) (w k' • E.S.residual_map (F.indexed_c k')) Q
      rw [dist_self, zero_add] at modular_difference_expression_derivative
      have := dist_triangle (E.S.residual_map (w k' • F.indexed_c k' ⊞₂ P)) (w k' • E.S.residual_map (F.indexed_c k') ⊞₂ E.S.residual_map P)
        (w k' • E.S.residual_map (F.indexed_c k') ⊞₂ Q)
      push_cast
      linarith
  rw [decays_at_infinity_with_integrable_weight.partial_sum_full_set_equals_sum, decays_at_infinity_with_integrable_weight.partial_sum_full_set_equals_sum, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := indicator_and_power_inverse_bounds.mul_inv_power_le_inv (by linarith) hM (k + 1)
    have h2 := indicator_and_power_inverse_bounds.power_inverse_doubling_bound one_point_weighted_sum_probabilistic_independence_bounds k
    nlinarith
  exact key.trans hnum

end spectral_character_approximation.main_structure_spectral_character_approximation

end
