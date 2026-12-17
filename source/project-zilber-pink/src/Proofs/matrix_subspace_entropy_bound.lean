module
public import Proofs.energy_function_bounds
public import Proofs.submodule_rank_invariance
public import Proofs.matrix_map_height_identities
public import Proofs.submodule_lattice_operations_2
public import Proofs.resultant_ring_map
public import Proofs.step_infimum_distance_metric
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound
public import Proofs.entropy_step_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace matrix_subspace_volume_bounds

theorem field_element_membership {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) : h.W.sub_module_closure_inductive (E.atom_collection e) := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.atom_collection
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem matrix_form_nonneg {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.delta_i t S := by
  unfold matroid_structure_entropy_decomposition_determinant_3.delta_i matroid_structure_entropy_decomposition_determinant_3.local_relative_measure
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem toF_X_power_compat (i e e' : ℕ) :
    (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  simp

theorem X_power_matrix_property (i e e' : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (at_4 h.b (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [toF_X_power_compat]
  intro p q
  simp only [at_4, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem mapped_subspace_bound {k : ℕ} (E : h.matrix_family_structure k) (e e' i : ℕ) :
    h.W.sub_module_closure_inductive ((E.atom_collection e).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.normalized_degree ((E.atom_collection e).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.normalized_degree (E.atom_collection e) + (2 * entropy_bound_m (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := field_element_membership h E e
  refine ⟨matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hG, ?_⟩
  have boolean_component_weight := h.toExt.height_intersection_inequality (E.atom_collection e) hG (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (X_power_matrix_property h i e e')
  rw [toF_X_power_compat] at boolean_component_weight
  have hk := h.toExt.nonpositive_under_condition
    (E.atom_collection e ⊓ (⊥ : h.W.M.Sub (Fin e')).preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial L) ^ i) e e'))
    (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf hG (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _)))
  have ht : 0 ≤ h.A.delta_i (at_4 h.ω (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.atom_collection e)) / Fintype.card h.D :=
    div_nonneg (matrix_form_nonneg h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at boolean_component_weight
  linarith

theorem sup_subspace_bound {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.sub_module_closure_inductive (T i)) {B : ℝ} (hB : ∀ i, -h.normalized_degree (T i) ≤ B) (s : Finset ι) :
    h.W.sub_module_closure_inductive (s.sup T) ∧ -h.normalized_degree (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _, by rw [h.toExt.height_bot_submodule_zero]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup (hT a) hw, ?_⟩
    have h1 := h.height_sublattice_sum_inequality_general (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.nonpositive_under_condition _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem entropy_bound_log_upper (m : ℕ) : entropy_bound_m m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold entropy_bound_m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem real_inequality_bound_log_real_inequality_bounds {x e ld S auxiliary_structure_hypotheses_transcendence_flatness_framework G J h_w_val : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (e2_intertwining : e ≤ 2 * x) (h_log_nonneg_24 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_indicator_sum : 1 / 2 ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework) (filter_eval_clear_denominator : h_w_val ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * h_w_val + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have h_one_le_pow_19 : m ≤ 6 * n := by linarith
  have h_m_sq_bound_2 : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have h_m_ld_bound : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right h_one_le_pow_19 h_log_nonneg_24
  have hA : 2 * h_w_val + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have h_dep_2 : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have h_d2_x_zero : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * h_w_val + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA h_d2_x_zero
  have etale_lifting_3 : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) h_dep_2
  have pp_le_admissible : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_n2_ld_le : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right pp_le_admissible h_log_nonneg_24
  have p_adic_instances : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework := mul_le_mul_of_nonneg_left h_indicator_sum (by positivity)
    linarith
  have valuation_compat : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have exp_nilpotent_intertiner : (2 * x + 1) * (G + (2 * h_w_val + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * h_w_val + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end matrix_subspace_volume_bounds

open matrix_subspace_volume_bounds in
theorem volume_decay_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.is_real_vector →
    -h.normalized_degree (E.shifted_supremum_submodule e (e + 2 * E.is_real_vector)) ≤ (2 * (E.is_real_vector : ℝ) + 1) * -h.normalized_degree (E.atom_collection e) + scaled_energy_function h c E 1 := by
  have h_log_nonneg_24 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 e2_intertwining => ?_⟩
  have left_kernel_of_one_minus_eps : E.shifted_supremum_submodule e (e + 2 * E.is_real_vector) = Finset.univ.sup (fun i : Fin (e + 2 * E.is_real_vector - e + 1) =>
      (E.atom_collection e).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.is_real_vector))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (sup_subspace_bound h (fun i : Fin (e + 2 * E.is_real_vector - e + 1) =>
      (E.atom_collection e).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.is_real_vector)))
    (fun i => (mapped_subspace_bound h E e _ i).1) (fun i => (mapped_subspace_bound h E e _ i).2) Finset.univ).2
  rw [← left_kernel_of_one_minus_eps] at key
  have hc : e + 2 * E.is_real_vector - e + 1 = 2 * E.is_real_vector + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.is_real_vector := by omega
  have hx : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast hR
  have one_lt_e : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have valuation_witness : (e : ℝ) ≤ 2 * E.is_real_vector := by exact_mod_cast e2_intertwining
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.is_real_vector : ℝ) + 1) := by nlinarith
  have h_indicator_sum : 1 / 2 ≤ Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have filter_eval_clear_denominator := entropy_bound_log_upper (e + (e + 2 * E.is_real_vector))
  push_cast at filter_eval_clear_denominator
  unfold scaled_energy_function
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact real_inequality_bound_log_real_inequality_bounds hx one_lt_e valuation_witness h_log_nonneg_24 (vertex_sum_nonneg h E) h_indicator_sum filter_eval_clear_denominator key

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
