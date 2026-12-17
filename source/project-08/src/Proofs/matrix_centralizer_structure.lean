module
public import Proofs.weierstrass_linear_independence

public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma matrix_J_diagonal_antisymmetry (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J 1 1 = -J 0 0 := by
  have h := left_kernel_of_one_minus_eps.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma matrix_J_upper_offdiag_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J 0 1 ≠ 0 := by
  intro h
  apply left_kernel_of_one_minus_eps.2 (J 0 0)
  rw [det_fin_two, h, matrix_J_diagonal_antisymmetry left_kernel_of_one_minus_eps]
  ring

private lemma matrix_J_lower_offdiag_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J 1 0 ≠ 0 := by
  intro h
  apply left_kernel_of_one_minus_eps.2 (J 0 0)
  rw [det_fin_two, h, matrix_J_diagonal_antisymmetry left_kernel_of_one_minus_eps]
  ring

private lemma bounded_decomposition_nonzero_target (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma J_commutes_with_centralizer {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ span_of_identity_and_J J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma commute_elements_in_specialization {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ span_of_identity_and_J J)
    (hh : h ∈ span_of_identity_and_J J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((J_commutes_with_centralizer hh).smul_left t)

private lemma complement_det_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {s t : ZMod p} (h : s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have hd_one_one := matrix_J_diagonal_antisymmetry left_kernel_of_one_minus_eps
  rw [det_fin_two]
  simp only [bounded_decomposition_nonzero_target, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), hd_one_one]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro det_bound_divisibility
    apply left_kernel_of_one_minus_eps.2 (s / t)
    rw [det_fin_two, hd_one_one]
    field_simp
    linear_combination det_bound_divisibility

private lemma quadratic_form_nonvanishing (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply boolean_component_weight
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (matrix_J_upper_offdiag_nonzero left_kernel_of_one_minus_eps))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply left_kernel_of_one_minus_eps.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, matrix_J_diagonal_antisymmetry left_kernel_of_one_minus_eps]
    field_simp
    linear_combination J 0 1 * hD

private lemma exists_centralizer_element_mapping_to_target (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    ∃ k ∈ span_of_identity_and_J J, v ᵥ* k = standard_basis_vector_weierstrass_norm_bound_main_chain p := by
  obtain ⟨D, h_sigma_eval_sub⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := h_sigma_eval_sub ▸ quadratic_form_nonvanishing left_kernel_of_one_minus_eps boolean_component_weight
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [standard_basis_vector_weierstrass_norm_bound_main_chain, vecMul, dotProduct, Fin.sum_univ_two, matrix_J_diagonal_antisymmetry left_kernel_of_one_minus_eps] <;>
    field_simp <;> rw [h_sigma_eval_sub] <;> ring

private lemma centralizer_element_with_target_is_unit (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {v : Fin 2 → ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ span_of_identity_and_J J) (h_val_lt_one_6 : v ᵥ* k = standard_basis_vector_weierstrass_norm_bound_main_chain p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine complement_det_nonzero left_kernel_of_one_minus_eps fun h => ?_
  rw [h, vecMul_zero] at h_val_lt_one_6
  have h0 := congrFun h_val_lt_one_6 0
  simp [standard_basis_vector_weierstrass_norm_bound_main_chain] at h0

private noncomputable def J_normalized_form (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma J_vec_mul_eq_single (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : standard_basis_vector_weierstrass_norm_bound_main_chain p ᵥ* J_normalized_form J = Pi.single 1 1 := by
  have h := matrix_J_upper_offdiag_nonzero left_kernel_of_one_minus_eps
  ext i
  fin_cases i <;> simp [standard_basis_vector_weierstrass_norm_bound_main_chain, J_normalized_form, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma J_commutes_with_group_element {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ span_of_identity_and_J J) :
    Commute (J_normalized_form J) g :=
  ((J_commutes_with_centralizer hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def row_difference_map (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* J_normalized_form J

private lemma matrix_mul_row_eq_vec_mul (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma matrix_add_row_eq_row_add (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma row_diff_map_vanishes_on_group (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ span_of_identity_and_J J) :
    row_difference_map J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = standard_basis_vector_weierstrass_norm_bound_main_chain p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [row_difference_map, sub_eq_zero, h1, h0, ← J_vec_mul_eq_single left_kernel_of_one_minus_eps, vecMul_vecMul, vecMul_vecMul,
    (J_commutes_with_group_element ha).eq]

private lemma row_diff_map_invariant_mod_subgroup (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ span_of_identity_and_J J) : row_difference_map J (m + a) = row_difference_map J m := by
  have h := row_diff_map_vanishes_on_group left_kernel_of_one_minus_eps ha
  rw [row_difference_map, sub_eq_zero] at h
  rw [row_difference_map, row_difference_map, matrix_add_row_eq_row_add, matrix_add_row_eq_row_add, add_vecMul, h]
  abel

private lemma row_diff_map_mul_compat (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ span_of_identity_and_J J) : row_difference_map J (m * g) = row_difference_map J m ᵥ* g := by
  rw [row_difference_map, row_difference_map, matrix_mul_row_eq_vec_mul, matrix_mul_row_eq_vec_mul, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (J_commutes_with_group_element hg).eq]

private lemma subgroup_card_eq_p_sq (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : (span_of_identity_and_J J).ncard = p ^ 2 := by
  have h_set_eq_singleton : span_of_identity_and_J J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have eval_sum_result := congrFun (congrFun h 1) 0
    have h_val_bound_9 := congrFun (congrFun h 0) 0
    simp only [bounded_decomposition_nonzero_target, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at eval_sum_result h_val_bound_9
    have ht : t = t' := by
      have h := matrix_J_lower_offdiag_nonzero left_kernel_of_one_minus_eps
      simpa [h] using eval_sum_result
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination h_val_bound_9
  rw [h_set_eq_singleton, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma erase_zero_image_eq_erase_zero_image {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def matrix_from_vector_weierstrass_norm_bound_main_chain (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma row_diff_map_inverse_on_matrix_from_vector (w : Fin 2 → ZMod p) : row_difference_map J (matrix_from_vector_weierstrass_norm_bound_main_chain w) = w := by
  change w - 0 ᵥ* J_normalized_form J = w
  rw [zero_vecMul, sub_zero]

theorem partition_existence_for_matrix_condition_instance : partition_existence_for_matrix_condition := by
  intro p _ J _ left_kernel_of_one_minus_eps
  choose k h_k_le_d hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => exists_centralizer_element_mapping_to_target left_kernel_of_one_minus_eps v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => centralizer_element_with_target_is_unit left_kernel_of_one_minus_eps (h_k_le_d v) (hk v)
  refine ⟨fun v m => ({row_difference_map J m ᵥ* k v} : Finset _).erase 0, fun w => matrix_from_vector_weierstrass_norm_bound_main_chain w.1,
    subgroup_card_eq_p_sq left_kernel_of_one_minus_eps, fun v m => Finset.notMem_erase 0 _, fun v m a ha => by dsimp only; rw [row_diff_map_invariant_mod_subgroup left_kernel_of_one_minus_eps m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [erase_zero_image_eq_erase_zero_image (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), row_diff_map_mul_compat m hg,
      vecMul_vecMul, vecMul_vecMul, (commute_elements_in_specialization hg (h_k_le_d v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [row_diff_map_inverse_on_matrix_from_vector, row_diff_map_inverse_on_matrix_from_vector]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [row_diff_map_inverse_on_matrix_from_vector, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [standard_basis_vector_weierstrass_norm_bound_main_chain] using (congrFun h 0).symm

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
