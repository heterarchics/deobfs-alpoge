module
public import Proofs.projective_line_matrix_bounds

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace step_filtration_projection
open matrix_step_filtration_foundations matrix_step_filtration_foundations.step_filtration_projection matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance poly3 normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : integral_data p M) {n : ℕ}
private theorem coordinate_bound_by_n (m : fin3_antidiag_type n) (k : Fin 3) : m.1 k ≤ n := by
  have h := fin3_sum_eq_n m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem membership_characterization_projective_line_weight_bounds {i : ℕ} {x : fin3_antidiag_type n → M.W} : x ∈ (Z_F_property P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : fin3_antidiag_type n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [Z_F_property, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, pi_mem_iff_forall]

theorem E_n_leq_at_zero : P.E n ≤ Z_F_property P n 0 := fun x hx =>
  (membership_characterization_projective_line_weight_bounds P).2 ⟨hx, fun m => by simpa using ((mem_E_iff_fixed_point P).1 hx).1 m⟩
theorem vanishing_at_top_filtration {x : fin3_antidiag_type n → M.W} (hx : x ∈ (Z_F_property P n (n + 1)).1) {m : fin3_antidiag_type n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((membership_characterization_projective_line_weight_bounds P).1 hx).2 m
theorem zero_one_is_bot : Z_F_property P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    vanishing_at_top_filtration P hx (Nat.le_zero.1 (coordinate_bound_by_n m 0))
theorem restrict_to_lower_filtration {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : fin3_antidiag_type (n + 1) → M.W} (hx : x ∈ (sub_matrix_from_step g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (sub_matrix_from_step g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := matrix_poly_single_row_sum_reduction hinv h₀
  rw [inverse_action_roundtrip hg] at hq
  refine ⟨y ∘ up 1, (pi_mem_iff_forall _ _).2 fun m => ?_, ?_⟩
  · simpa [up_increases_degree_at_index] using (pi_mem_iff_forall _ _).1 hy (up 1 m)
  · rw [hq, matrix_to_linear_map_mul_apply, ← matrix_poly_mul_composition, Matrix.nonsing_inv_mul g hg.isUnit, matrix_poly_of_identity_eq_one, matrix_vec_mul_one]
theorem rank_bound_succ_filtration : is_pow_of_succ (Z_F_property P (n + 1) (n + 2)) ≤ is_pow_of_succ (P.E n) := by
  have existence_of_differentiable_determinant_function : Z_F_property P (n + 1) (n + 2) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ite_choice K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact vanishing_at_top_filtration P hA hm
    · obtain ⟨m', rfl⟩ := exists_enlarged_modulus hm
      exact congrFun ((reindex_map_apply_eq_comp _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (Z_F_property P (n + 1) (n + 2)).map (ite_choice K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [reindex_map_apply_eq_comp]
    obtain ⟨hE, hc⟩ := (membership_characterization_projective_line_weight_bounds P).1 hx
    refine (mem_E_iff_fixed_point P).2 ⟨fun m => ?_, fun j a => restrict_to_lower_filtration (det_of_matrix_construction_nonzero j a) (matrix_construction_at_one_is_single j a)
      (((mem_E_iff_fixed_point P).1 hE).2 j a) fun _ => vanishing_at_top_filtration P hx⟩
    have := coordinate_bound_by_n m 0
    simpa [up_increases_degree_at_index, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [rank_map_decomposition (ite_choice K (up (n := n) 0)) _, existence_of_differentiable_determinant_function, rank_bot_zero, add_zero]
  exact val_strictMono_x.monotone hle

def rmk_dual {k : ℕ} (D : matrix_step_function_data_structure M k) : matrix_step_function_data_structure M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  reduced_matrix_construction v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.reduced_matrix_construction h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def span_single : matrix_step_function_data_structure M (one_point_embedding_finset p K).card := rmk_dual (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R))
theorem eval_at_infinity_projective_line_weight_bounds : (span_single P).mk_step_function_data.support_pair (1, 0) = evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [span_single, evaluate_at_onepoint, transforms_under_matrix _ (rmk_dual _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [def_height_bounds_and_constructions_3]
theorem R_value : (span_single P).total_rank_sum = (p + 1) * ((p + 1) * P.c.R) := weight_of_section_is_linear (M := M) (lift_along_embedding p P.H) _
theorem column_structure (v : Fin (one_point_embedding_finset p K).card) :
    ∃ j, ∃ c : K, one_point_matrix_projective_line_weight_bounds K j 0 = c • (span_single P).g v 0 ∧ (span_single P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := every_point_is_cube_root (K := K) (pointwise_bound_at_one_point P) v
  have hg' : (span_single P).g v = matrix_from_fin3 (onepoint_embedding_zmodp_to_k p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [one_point_matrix_projective_line_weight_bounds, matrix_from_fin3, onepoint_embedding_zmodp_to_k], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [one_point_matrix_projective_line_weight_bounds, matrix_from_fin3, onepoint_embedding_zmodp_to_k, Algebra.algebraMap_eq_smul_one], hz⟩
theorem slice_maps_into_filtration {i : ℕ} (hi : i ≤ n) {x : fin3_antidiag_type n → M.W} (hx : x ∈ (Z_F_property P n i).1) {π}
    (hπ : projection_structure_step_filtration_projection P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (filtered_submodule_sequence (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine step_membership_implies (span_single P) ((pi_mem_iff_forall _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := column_structure P v
  rw [hz, show (span_single P).R v = (p + 1) * P.c.R from rfl]
  refine scaled_column_monotone_dim_inequality ((span_single P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := base_tag_true M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0)⁻¹ n) x
  have hxy : base_tag_true M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y = x := by
    rw [matrix_to_linear_map_mul_apply, ← matrix_poly_mul_composition, Matrix.nonsing_inv_mul _ (det_of_matrix_construction_nonzero j 0).isUnit, matrix_poly_of_identity_eq_one, matrix_vec_mul_one]
  have hs := (base_matrix_satisfies_relation (K := K) j).block_submatrix_slice_compatibility hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (pi_mem_iff_forall _ _).2 fun r => ?_, ?_⟩
  · have h2 := slice_at_sigma_two (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := slice_at_sigma_zero (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := filtered_membership_implies_H_step P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [mulVec_apply_x, map_sum]
theorem rank_subadditivity_filtration {i : ℕ} (hi : i ≤ n) : is_pow_of_succ (Z_F_property P n i) ≤ is_pow_of_succ (Z_F_property P n (i + 1)) +
    is_pow_of_succ (filtered_submodule_sequence (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := exists_pi_witness P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have one_point_weighted_sum_probabilistic_independence_bounds : Z_F_property P n i ⊓ (singletons_iInf fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).preimage_2 (ite_choice K (slice (finRotate 3) hd)) ≤ Z_F_property P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, reindex_map_apply_eq_comp, pi_mem_iff_forall] at hz
    obtain ⟨hE, hm⟩ := (membership_characterization_projective_line_weight_bounds P).1 hc
    refine (membership_characterization_projective_line_weight_bounds P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := coordinate_bound_by_n m 0
      obtain ⟨r, rfl⟩ := slice_perm_surjective (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (Z_F_property P n i).map (ite_choice K (slice (finRotate 3) hd)) ≤ filtered_submodule_sequence (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1) ⊔
        singletons_iInf fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [reindex_map_apply_eq_comp]
    refine Submodule.mem_sup.2 ⟨_, slice_maps_into_filtration P hi hx hπ, _, (pi_mem_iff_forall _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using slice_at_sigma_two (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((membership_characterization_projective_line_weight_bounds P).1 hx).2 (slice (finRotate 3) hd r))
  exact (matrix_map_dim_bound_with_complement _ hle).trans (add_le_add_left (val_strictMono_x.monotone one_point_weighted_sum_probabilistic_independence_bounds) _)
theorem bound_at_infinity :
    is_step_function_matrix_step_filtration_foundations (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R)).bound_at_infinity (p := def_height_bounds_and_constructions_3 OnePoint.infty) (by simp [def_height_bounds_and_constructions_3])
  rwa [weight_of_section_is_linear] at h
theorem step_inf_bound_projective_line_weight_bounds (i r : ℕ) :
    step_intersection P.c (P.c.R - i) ⊓ ((span_single P).mk_step_function_data.support_pair (1, 0)).step ((span_single P).total_rank_sum - ((one_point_embedding_finset p K).card * i + r : ℕ)) ≤
      P.V_sum.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := step_inf_bound_by_smul_shift P.c (bound_at_infinity P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [eval_at_infinity_projective_line_weight_bounds, R_value, one_point_K_image_card, integral_data.V_sum]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem double_sum_reindex_projective_line_weight_bounds (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem energy_bound_decomposition_projective_line_weight_bounds (n : ℕ) : is_pow_of_succ (P.E n) ≤ is_pow_of_succ (Z_F_property P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), is_pow_of_succ (P.V_sum.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have h_telescope_result : ∀ k ≤ n + 1, is_pow_of_succ (P.E n) ≤ is_pow_of_succ (Z_F_property P n k) +
      ∑ i ∈ Finset.range k, is_pow_of_succ (filtered_submodule_sequence (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using val_strictMono_x.monotone (E_n_leq_at_zero P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), rank_subadditivity_filtration P (n := n) (i := k) (by omega)]
  refine (h_telescope_result (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => dim_bound_step_decomposition (span_single P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [double_sum_reindex_projective_line_weight_bounds]
  refine Finset.sum_le_sum fun d _ => sum_rank_bound_by_sub P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using step_inf_bound_projective_line_weight_bounds P i (d - i)
end step_filtration_projection
end entropy_decomposition_determinant.probabilistic_independence_bounds
