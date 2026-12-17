module
public import Proofs.tree_matrix_places
public import Proofs.bilinear_inverse_existence
public import Proofs.fiberwise_matrix_column_basis

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem configuration_data.ring_hom_commutes_with_tactic {s : graph_data_with_weight_condition} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : configuration_data s) (A : ℕ) (inverse_tendsto_to_one : fiber_index_type s.σ.g → R) (computable_inv_computable_function_closure_2 : R) (i : extended_fiber_index s.σ.g) :
    φ (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 i) = t.loc_scale A (fun j => φ (inverse_tendsto_to_one j)) (φ computable_inv_computable_function_closure_2) i := by
  rcases i with i | (_ | _) <;> simp only [configuration_data.loc_scale] <;> (try split_ifs) <;> simp

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type} {V : reduced_family_structure hT s d Ω} {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (configuration_data s)}

private theorem reduced_family_structure.valuation_subring_from_place (V : reduced_family_structure hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.admissible_family_coefficient_space, ∀ o, V.gen_element_of_index_schanuel_main_existence o y = x o := by
  refine ⟨⟨x, bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.toadmissible_family_structure.lam_ge_1 o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem reduced_family_structure.exists_inverse_section (V : reduced_family_structure hT s d Ω) (x : V.admissible_family_coefficient_space) :
    ∃ y : V.admissible_family_coefficient_space, ∀ o, V.gen_element_of_index_schanuel_main_existence o y = (V.gen_element_of_index_schanuel_main_existence o x)⁻¹ :=
  ⟨⟨_, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R x.2⟩, fun _ => rfl⟩

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.exists_diagonalizer_with_conditions (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (h : ∀ o, auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o)
    (hΛ : ∀ o, (h o).pair_from_finset = Λ) :
    ∃ D : cell_solution_data s Λ V.admissible_family_coefficient_space, ∀ o, (D.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility (configuration_data.degree_threshold_bound Λ A pivot) ∧
      (h o).system_compatibility (D.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) := by
  classical
  obtain ⟨U, hu_prop⟩ := V.valuation_subring_from_place (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (height_nat_le_n_height_bound_transcendence _).trans (h o).log_numerator_bound_linear_recurrence_and_polynomial_bounds
  obtain ⟨q, hqv⟩ := V.valuation_subring_from_place (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (height_nat_le_n_height_bound_transcendence _).trans (h o).log_denominator_bound
  obtain ⟨h_coefficient_2, hUinv⟩ := V.exists_inverse_section U
  obtain ⟨computable_inv_computable_function_closure_2, h_q_inv_le_j⟩ := V.exists_inverse_section q
  choose t htv using fun i => V.valuation_subring_from_place (c := c) (fun o => (h o).t i) fun o => (h o).h_height_bound_31 i
  choose inverse_tendsto_to_one h_smooth_scale_invariant using fun i => V.exists_inverse_section (t i)
  simp only [hu_prop, hqv, htv] at hUinv h_q_inv_le_j h_smooth_scale_invariant
  have u_le_u_sq : U * h_coefficient_2 = 1 := Subtype.ext <| funext fun o => by
    change V.gen_element_of_index_schanuel_main_existence o (U * h_coefficient_2) = V.gen_element_of_index_schanuel_main_existence o 1
    rw [map_mul, map_one, hu_prop, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).u_pos_2.ne')]
  have h_eq_q : q * computable_inv_computable_function_closure_2 = 1 := Subtype.ext <| funext fun o => by
    change V.gen_element_of_index_schanuel_main_existence o (q * computable_inv_computable_function_closure_2) = V.gen_element_of_index_schanuel_main_existence o 1
    rw [map_mul, map_one, hqv, h_q_inv_le_j, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨b, h_exists_5, h_bilinear_inv, hbq, bilinear_inverse_prop, hb⟩ := V.existence_bilinear_inverse hs u_le_u_sq h_eq_q
  let sc : Λ → extended_fiber_index s.σ.g → V.admissible_family_coefficient_space := fun f => f.1.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ o (f : Λ) i, V.gen_element_of_index_schanuel_main_existence o (sc f i) = (h o).loc_scale f.1 i := fun o f i => by
    simp only [sc, configuration_data.ring_hom_commutes_with_tactic, h_smooth_scale_invariant, h_q_inv_le_j]
  obtain ⟨cl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_analytic_at_7, hcan⟩ := V.existence_of_scaled_table hb sc
  let B : Λ → Matrix (Fin (fiber_dim_formula s.σ.g 4)) (Fin (fiber_dim_formula s.σ.g 4)) V.admissible_family_coefficient_space := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.bump_function l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).matrix_from_tree (V.f o) f.1 ((h o).loc_scale f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.bump_function l a)
    simp only [table_data.pair_data_map, hilbert_iancu_auxiliary_data.pair_data_map, eval2_homogeneous_scaling_compatible_embedding_lifting] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, global_covering_structure.matrix_from_tree, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (fiber_dim_formula s.σ.g 4)) (Fin (fiber_dim_formula s.σ.g 4)) (V.X o).F, N * (V.C o).matrix_from_tree (V.f o) f.1 ((h o).loc_scale f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).pair_from_finset := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, frame_derivative_formula⟩
    · obtain ⟨N, hN, -⟩ := ((h o).finite_place_cond l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).infinite_place_cond v).inverse
      exact ⟨N, by rw [← frame_derivative_formula]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.admissible_family_coefficient_space, N * B f = 1 := fun f =>
    bounded_subring_linear_recurrence_and_polynomial_bounds.fiberwise_left_inverse (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.gen_element_of_index_schanuel_main_existence o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (fiber_dim_formula s.σ.g 4) → V.admissible_family_coefficient_space := fun f a =>
    if f.1.infinite then t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ * computable_inv_computable_function_closure_2 ^ 8 else 1
  let M : Λ → Fin (fiber_dim_formula s.σ.g 4) → V.admissible_family_coefficient_space := fun f j =>
    U * q ^ (8 * f.1.sym2_nat_abs_sq) * sc f (s.pivot_as_sum_inl pivot) * N' f pivot j
  have h_matrix_identity_2 : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.sym2_nat_abs_sq) * sc f (s.pivot_as_sum_inl a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have tensor_eval_eq_one : ∀ o (f : Λ), V.gen_element_of_index_schanuel_main_existence o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, eval2_homogeneous_scaling_compatible_embedding_lifting]
    simp [configuration_data.loc_scale]
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).cone_membership_from_bound, h_analytic_at_7 o _, fun f => tensor_eval_eq_one o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.gen_element_of_index_schanuel_main_existence o (θ f a) * V.gen_element_of_index_schanuel_main_existence o (cl.scale f (s.pivot_as_sum_inl a)) = V.gen_element_of_index_schanuel_main_existence o b.computable_inv_computable_function_closure_2 ^ (8 * f.1.sym2_nat_abs_sq)
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, eval2_homogeneous_scaling_compatible_embedding_lifting, bilinear_inverse_prop, h_q_inv_le_j]
    simp only [θ, configuration_data.loc_scale, configuration_data.sym2_nat_abs_sq, valuation_subring_structure.step_5a17_reduction]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, h_q_inv_le_j, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).single_one_ne_zero _), mul_one]
    · simp
  · change V.gen_element_of_index_schanuel_main_existence o (cl.scale f (.inl i)) = V.gen_element_of_index_schanuel_main_existence o b.computable_inv_computable_function_closure_2 ^ (A * f.1.sym2_nat_abs_sq)
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, eval2_homogeneous_scaling_compatible_embedding_lifting, bilinear_inverse_prop, h_q_inv_le_j]
    simp only [configuration_data.loc_scale, configuration_data.sym2_nat_abs_sq]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.gen_element_of_index_schanuel_main_existence o) (h_matrix_identity_2 f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.gen_element_of_index_schanuel_main_existence o), map_zero] at this
    change ∑ l, V.gen_element_of_index_schanuel_main_existence o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.bump_function l a)).map (V.gen_element_of_index_schanuel_main_existence o)).coeff
        (f.1.index l) = if a = pivot then V.gen_element_of_index_schanuel_main_existence o b.U * V.gen_element_of_index_schanuel_main_existence o b.q ^ (8 * f.1.sym2_nat_abs_sq) *
          V.gen_element_of_index_schanuel_main_existence o (cl.scale f (s.pivot_as_sum_inl a)) else 0
    rw [h_exists_5, hbq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.gen_element_of_index_schanuel_main_existence o b.h_coefficient_2 = _
    rw [h_bilinear_inv, hUinv]
  · change V.gen_element_of_index_schanuel_main_existence o b.computable_inv_computable_function_closure_2 = _
    rw [bilinear_inverse_prop, h_q_inv_le_j]
  · have := hcan o f η
    simp only [eval2_homogeneous_scaling_compatible_embedding_lifting] at this
    exact this
  · change V.gen_element_of_index_schanuel_main_existence o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, h_q_inv_le_j]
    · exact map_one _
  · have is_unit_preserved_under_ring_map : (N' f).map (V.gen_element_of_index_schanuel_main_existence o) * (V.C o).matrix_from_tree (V.f o) f.1 ((h o).loc_scale f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have big_ineq_result := Matrix.left_inv_eq_left_inv hN is_unit_preserved_under_ring_map
    change V.gen_element_of_index_schanuel_main_existence o (M f j) = _
    rw [big_ineq_result]
    simp only [M, map_mul, map_pow, hu_prop, hqv, eval2_homogeneous_scaling_compatible_embedding_lifting, Matrix.map_apply]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
