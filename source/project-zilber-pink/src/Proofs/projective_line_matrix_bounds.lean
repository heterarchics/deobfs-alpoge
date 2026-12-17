module
public import Proofs.step_filtration_projection
public import Proofs.homogeneous_poly_monomial_decomp

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace step_filtration_projection
open matrix_step_filtration_foundations matrix_step_filtration_foundations.step_filtration_projection matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance poly3
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem one_point_K_image_card : (one_point_embedding_finset p K).card = p + 1 := by
  simp [one_point_embedding_finset]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem weight_of_section_is_linear (z : OnePoint K → M.F) (R : ℕ) : (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) z R).is_real_vector = (p + 1) * R := by
  simp [matrix_step_function_data_structure.is_real_vector, construct_structured_object_probabilistic_independence_bounds, one_point_K_image_card]

theorem exists_decomposition_of_V {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) (v : Fin (one_point_embedding_finset p K).card) :
    ∃ t, (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).g v = one_point_matrix_matrix_step_filtration_foundations (proportional_entries_from p t) ∧
      (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((one_point_embedding_finset p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show trunc_id_of_bounded R (y (Function.invFun (proportional_entries_from p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (proportional_entries_from p).injective t, (hy t).trunc_id_of_bounded]

variable (K) in
def one_point_matrix_projective_line_weight_bounds (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def apply_equiv_x (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem matrix_det_nonsingular (j : OnePoint (ZMod p)) : (one_point_matrix_projective_line_weight_bounds K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [one_point_matrix_projective_line_weight_bounds, Matrix.det_fin_two]
theorem det_of_matrix_construction_nonzero (j : OnePoint (ZMod p)) (a : ZMod p) : (jordan_block_3x3 (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [jordan_block_3x3, Matrix.det_fin_three]
theorem matrix_construction_at_one_is_single (j : OnePoint (ZMod p)) (a : ZMod p) : jordan_block_3x3 (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [jordan_block_3x3]
theorem matrix_construction_scalar_factorization (j : OnePoint (ZMod p)) (a : ZMod p) :
    jordan_block_3x3 (K := K) p j a = apply_equiv_x (algebraMap _ K a) * jordan_block_3x3 p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [jordan_block_3x3, apply_equiv_x, Matrix.mul_apply, Fin.sum_univ_three]
theorem base_matrix_satisfies_relation (j : OnePoint (ZMod p)) :
    matrix_submatrix_block_form (jordan_block_3x3 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (one_point_matrix_projective_line_weight_bounds K j) := by
  unfold matrix_submatrix_block_form
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [jordan_block_3x3, one_point_matrix_projective_line_weight_bounds, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem scalar_matrix_relation (a : K) : matrix_submatrix_block_form (apply_equiv_x a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold matrix_submatrix_block_form
  ext i k; fin_cases i <;> fin_cases k <;> simp [apply_equiv_x, Equiv.swap_apply_of_ne_of_ne]
theorem inverse_action_roundtrip {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : spanning_communicator_condition n → M.W) :
    multiplicative_action_instance M.W (matrix_to_mv_poly_matrix g⁻¹ n) (multiplicative_action_instance M.W (matrix_to_mv_poly_matrix g n) y) = y := by
  rw [witt_matrix_action_mul, ← matrix_poly_mul_composition, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_poly_of_identity_eq_one,
      gl_rep_one]
private theorem linear_combination_in_submodule_projective_line_weight_bounds {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem negation_preserves_submodule_membership {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (singletons_iInf X).1) :
    multiplicative_action_instance M.W (left_J_negation !![-1, 0; 0, (1 : K)] e) w ∈ (singletons_iInf X).1 := by
  rw [pi_mem_iff_forall] at hw ⊢
  intro i
  rw [mulVec_apply_x, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : matrix_row_to_poly !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [matrix_row_to_poly]
    have h1 : matrix_row_to_poly !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [matrix_row_to_poly]
    rw [show left_J_negation !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [left_J_negation, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : integral_data p M) {n : ℕ}
theorem mem_E_iff_fixed_point {x : spanning_communicator_condition n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : spanning_communicator_condition n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (sub_matrix_from_step (jordan_block_3x3 p j a) (P.z j a) P.c.R n).1 := by
  simp only [integral_data.E, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.mem_iinf_iff]
  rw [sub_matrix_from_step, matrix_poly_of_identity_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, pi_mem_iff_forall]
def error_bound_for_injective_evaluation (n i : ℕ) : M.Sub (spanning_communicator_condition n) :=
  P.E n ⊓ singletons_iInf fun m : spanning_communicator_condition n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem filtered_membership_implies_step {i : ℕ} {j : OnePoint (ZMod p)} {y : spanning_communicator_condition n → M.W}
    (hy : multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (error_bound_for_injective_evaluation P n i).1) (m : spanning_communicator_condition n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using fin3_sum_eq_n m
  obtain ⟨d, hd, h_half_dim⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := slice_perm_surjective (Equiv.swap 1 2) hd (m := m) (by simpa using h_half_dim)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = multiplicative_action_instance M.W (left_J_negation (one_point_matrix_projective_line_weight_bounds K j)⁻¹ (d + 1))
      (multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(base_matrix_satisfies_relation j).block_submatrix_slice_compatibility hd y, witt_matrix_action_mul, ← mul_anti,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (matrix_det_nonsingular j)), matrix_fn_identity,
      gl_rep_one]
  have hx := (pi_mem_iff_forall _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, mulVec_apply_x, h_half_dim]
  refine linear_combination_in_submodule_projective_line_weight_bounds _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using slice_at_sigma_two (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : matrix_step_function_data_structure M (one_point_embedding_finset p K).card := construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_fiber_function P.c.z P.z j) P.c.R
theorem star_membership_from_E {j : OnePoint (ZMod p)} {y : spanning_communicator_condition n → M.W}
    (hy : multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).atom_collection (d + 1)).1 := by
  refine matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.mem_iinf_iff.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = one_point_matrix_matrix_step_filtration_foundations (proportional_entries_from p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    exists_decomposition_of_V (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((singletons_iInf fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (left_J_negation ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (pi_mem_iff_forall _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using slice_at_sigma_zero (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (error_bound_for_injective_evaluation P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (pi_mem_iff_forall _ _).2 fun m => by simpa using ((mem_E_iff_fixed_point P).1 hy).1 m⟩
    simpa [h1] using filtered_membership_implies_step P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((mem_E_iff_fixed_point P).1 hy).2 j s
    rw [matrix_construction_scalar_factorization, matrix_poly_mul_composition, action_composition_group_action_height_bounds_2] at hwy
    have hy' : multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (apply_equiv_x (algebraMap _ K s)) n) w = y := by
      simpa [inverse_action_roundtrip (det_of_matrix_construction_nonzero j 0)] using congrArg (multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * one_point_matrix_matrix_step_filtration_foundations OnePoint.infty =
        !![-1, 0; 0, 1] * one_point_matrix_matrix_step_filtration_foundations (proportional_entries_from p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [one_point_matrix_matrix_step_filtration_foundations, proportional_entries_from, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (scalar_matrix_relation _).block_submatrix_slice_compatibility hd w, witt_matrix_action_mul, ← mul_anti, hB, mul_anti, ← witt_matrix_action_mul]
    refine ⟨_, negation_preserves_submodule_membership ((pi_mem_iff_forall _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using slice_at_sigma_zero (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (pi_mem_iff_forall _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem H_step_equals_star_step (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).make_bound_element ((star P j).property_R_monotone_with_params a)).proj_map_x (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) P.c :=
  step_function_props.step_eval_eq (step_function_structure_matrix_step_filtration_foundations.matrix_transform_preserves_step_property _ (by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]) _) a
theorem pointwise_bound_at_one_point (j : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R) := by
  have hR := weight_of_section_is_linear (K := K) (p := p) (lift_fiber_function P.c.z P.z j) P.c.R
  have hinf : (one_point_matrix_matrix_step_filtration_foundations (K := K) OnePoint.infty).det ≠ 0 := by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [H_step_equals_star_step, matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast], ?_, ?_⟩ <;> rw [H_step_equals_star_step]
  · refine top_unique ?_
    calc ⊤ = (integral_element_structure.const ⊤).proj_map_x (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) P.c := by rw [integral_element_structure.const_submodule hinf,
        pair_with_step_bound.pair_filter_map_top_is_top]
      _ ≤ _ := integral_element_structure.monotone_in_basis (c := P.c) (integral_element_structure.le_iff_forall_b_le.2 fun e => le_top.trans_eq (matrix_step_function_data_structure.diag_eq_top_when_large _ ?_ e).symm)
    simp only [matrix_step_function_data_structure.property_R_monotone_with_params, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (integral_element_structure.const ⊥).proj_map_x (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) P.c := integral_element_structure.monotone_in_basis (c := P.c) (integral_element_structure.le_iff_forall_b_le.2 fun e => ?_)
      _ = ⊥ := by rw [integral_element_structure.const_submodule hinf, pair_with_step_bound.comap_bot_is_bot]
    have h0 : (star P j).property_R_monotone_with_params (N + 1) = 0 := by
      simp [matrix_step_function_data_structure.property_R_monotone_with_params, hR]
    rw [h0]
    exact (matrix_step_function_data_structure.diag_zero_eq_bot _ e).trans_le bot_le
theorem filtered_membership_implies_H_step {j : OnePoint (ZMod p)} {y : spanning_communicator_condition n → M.W} {m : spanning_communicator_condition n}
    (hy : multiplicative_action_instance M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (error_bound_for_injective_evaluation P n (m.1 1)).1) {π}
    (hπ : projection_structure_step_filtration_projection P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using fin3_sum_eq_n m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := slice_perm_surjective (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using slice_at_sigma_zero (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := weight_of_section_is_linear (K := K) (p := p) (lift_fiber_function P.c.z P.z j) P.c.R
  have hidx : (star P j).property_R_monotone_with_params (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [matrix_step_function_data_structure.property_R_monotone_with_params, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := projection_structure_step_filtration_projection.basis_membership_via_pi P.c (𝔟 := (star P j).make_bound_element (m.1 0 + m.1 1 + 1))
    (by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (matrix_step_function_data_structure.single_lower_le_upper_bound _ le_rfl (star_membership_from_E P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using filtered_membership_implies_step P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [H_step_equals_star_step, hidx]
  simpa [hr] using key

end step_filtration_projection
end entropy_decomposition_determinant.probabilistic_independence_bounds
