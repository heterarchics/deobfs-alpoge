module

public import Proofs.approximation_extension_compatibility

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space

section State
variable {K : Type} [Field K] {M N P : finite_strict_complete_distance.{0} K}
def galois_descendable_refl (M : finite_strict_complete_distance.{0} K) : finite_strict_complete_distance.submodule_morphism M M where
  full_step_window_sub _ _ := OrderHom.id
  length_preserved_by_graded _ _ _ := rfl
  map_top_is_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  mul_commutes_graded_component_idempotent_decomposition_3 _ _ := rfl
def galois_descendable_comp (d : finite_strict_complete_distance.submodule_morphism M N) (d' : finite_strict_complete_distance.submodule_morphism N P) : finite_strict_complete_distance.submodule_morphism M P where
  full_step_window_sub ι _ := (d'.full_step_window_sub ι).comp (d.full_step_window_sub ι)
  length_preserved_by_graded ι _ A := (d'.length_preserved_by_graded ι _).trans (d.length_preserved_by_graded ι A)
  map_top_is_top ι _ := by simp [d.map_top_is_top, d'.map_top_is_top]
  map_le t A := (d'.map_le t _).trans ((d'.full_step_window_sub _).mono (d.map_le t A))
  le_comap t B := ((d'.full_step_window_sub _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  mul_commutes_graded_component_idempotent_decomposition_3 A B := by simp [d.mul_commutes_graded_component_idempotent_decomposition_3, d'.mul_commutes_graded_component_idempotent_decomposition_3]
theorem galois_descendable_comp_apply (d : finite_strict_complete_distance.submodule_morphism M N) (d' : finite_strict_complete_distance.submodule_morphism N P) (x) :
    (galois_descendable_comp d d').to_module_map x = d'.to_module_map (d.to_module_map x) := rfl

structure galois_descent_data_galois_descent_heights (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : finite_strict_complete_distance.{0} K
  d : finite_strict_complete_distance.submodule_morphism M N
  H_dominates_image : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map g.1) (d.to_module_map g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def galois_descent_data_galois_descent_heights.init (h : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2) : galois_descent_data_galois_descent_heights 𝒢 := ⟨M, galois_descendable_refl M, h⟩
theorem galois_descent_data_galois_descent_heights.galois_descent_data_init_map_id (h : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2) (x) : (galois_descent_data_galois_descent_heights.init h).d.to_module_map x = x := rfl

theorem galois_descent_data_galois_descent_heights.smul_preserves_sup (σ : galois_descent_data_galois_descent_heights 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x) :
    σ.d.to_module_map (x ⊞₂ n) = σ.d.to_module_map x ⊞₂ σ.d.to_module_map n ∧ σ.d.to_module_map (x ⊞₂ n') = σ.d.to_module_map x ⊞₂ σ.d.to_module_map n' :=
  have h₁ := triple_relation_preservation σ.d (σ.H_dominates_image _ h) hx
  ⟨d_map_add σ.d h₁.2.1.le, d_map_add σ.d h₁.2.2.le⟩

theorem galois_descent_data_galois_descent_heights.galois_descent_data_valuation_split (σ : galois_descent_data_galois_descent_heights 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels g.1 g.2 V) :
    ∃ τ : galois_descent_data_galois_descent_heights 𝒢, (∀ x y, inner_product_form (σ.d.to_module_map x) (σ.d.to_module_map y) ≤ inner_product_form (τ.d.to_module_map x) (τ.d.to_module_map y)) ∧
      (∀ z, inner_product_form (τ.d.to_module_map z) (τ.d.to_module_map V) = inner_product_form (σ.d.to_module_map z) (σ.d.to_module_map V)) ∧
      ∀ z x, inner_product_form (τ.d.to_module_map z) (τ.d.to_module_map x ⊞₂ τ.d.to_module_map V) =
        inner_product_form (τ.d.to_module_map z) (τ.d.to_module_map x) + inner_product_form (τ.d.to_module_map z) (τ.d.to_module_map V) := by
  obtain ⟨N, c, V', hc⟩ := finite_strict_complete_distance.exists_quotient_by_direction σ.N (σ.d.to_module_map V)
  have H_dominates_image : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((galois_descendable_comp σ.d c).to_module_map g.1) ((galois_descendable_comp σ.d c).to_module_map g.2) := fun g hg => by
    rw [galois_descendable_comp_apply, galois_descendable_comp_apply]
    exact (map_preserves_parallel_and_between hc (σ.H_dominates_image g hg) (triple_relation_preservation σ.d (σ.H_dominates_image g hg) (hV g hg)).1).1
  refine ⟨⟨N, galois_descendable_comp σ.d c, H_dominates_image⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [galois_descendable_comp_apply]
  · exact distance_increases_under_map_probabilistic_independence_bounds c _ _
  · exact hc.up_n_eq_low_iff _
  · exact sieve_parameter_conditions.inner_add_le_right hc.H_dominates_image ((hc.H_dominates_image.step_decomposition_iff _).1 (hc.step_bound_transfer (σ.d.to_module_map x)))
      ((hc.H_dominates_image.step_decomposition_iff _).1 (hc.step_bound_transfer (σ.d.to_module_map z)))

theorem mirror_add {L : Type*} [valued_complete_lattice L] {n n' x y : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x)
    (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' y) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (x ⊞₂ y) :=
  (h.step_decomposition_iff _).2 (sieve_parameter_conditions.box h ((h.step_decomposition_iff _).1 hx) ((h.step_decomposition_iff _).1 hy))
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def one_point_to_sign_map : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def one_point_to_pair_galois_descent_heights : OnePoint (ZMod p) → monic_homogeneous_degree_condition p
  | OnePoint.infty => dual_eval_map p 1
  | (_ : ZMod p) => dual_eval_map p 0
theorem first_coord_times_second_eq_one (s : OnePoint (ZMod p)) : one_point_to_dual s (one_point_to_sign_map s) = 1 := by
  induction s using OnePoint.rec <;> simp [one_point_to_dual, one_point_to_sign_map]
theorem first_coord_times_second_ne_zero (s : OnePoint (ZMod p)) : one_point_to_dual s (one_point_to_sign_map s) ≠ 0 := by
  rw [first_coord_times_second_eq_one]; exact one_ne_zero
theorem second_coord_ne_zero (s : OnePoint (ZMod p)) : one_point_to_sign_map s ≠ 0 := fun h => first_coord_times_second_ne_zero s (by rw [h, map_zero])
theorem first_coord_times_third_eq_zero (s : OnePoint (ZMod p)) : one_point_to_dual s (one_point_to_finsupp s) = 0 := bilinear_form_vanishes_iff_eq_public.2 rfl
theorem at_zero_is_e0 : one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [one_point_to_finsupp]

theorem exists_morphism_matching_coordinates (s : OnePoint (ZMod p)) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s ∧ g.1 (e p 1) = one_point_to_sign_map s ∧ finite_support_shift g (dual_eval_map p 1) = one_point_to_dual s := by
  have hf : is_nonzero_vanishing_eventually p (one_point_to_pair_galois_descent_heights s) := by induction s using OnePoint.rec <;> exact dual_basis_finite_support _
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![one_point_to_finsupp s, one_point_to_sign_map s] ![one_point_to_pair_galois_descent_heights s, one_point_to_dual s]
    (fun i => by fin_cases i; exacts [hf, bilinear_form_is_unit s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [one_point_to_pair_galois_descent_heights, one_point_to_dual, one_point_to_finsupp, one_point_to_sign_map])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def choose_morphism_galois_descent_heights (s : OnePoint (ZMod p)) : eventually_basis_fixing_subgroup p := (exists_morphism_matching_coordinates s).choose
theorem chosen_morphism_first_comp_at_e0 (s : OnePoint (ZMod p)) : (choose_morphism_galois_descent_heights s).1 (e p 0) = one_point_to_finsupp s := (exists_morphism_matching_coordinates s).choose_spec.1
theorem chosen_morphism_first_comp_at_e1 (s : OnePoint (ZMod p)) : (choose_morphism_galois_descent_heights s).1 (e p 1) = one_point_to_sign_map s := (exists_morphism_matching_coordinates s).choose_spec.2.1
theorem chosen_morphism_invariant_eq_third_coord (s : OnePoint (ZMod p)) : finite_support_shift (choose_morphism_galois_descent_heights s) (dual_eval_map p 1) = one_point_to_dual s :=
  (exists_morphism_matching_coordinates s).choose_spec.2.2

theorem span_of_coords_eq_span_of_basis (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {one_point_to_finsupp s, one_point_to_sign_map s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem basis_linearly_independent : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (dual_eval_map p 0) h, by simpa using congrArg (dual_eval_map p 1) h⟩

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
theorem V_decomposes_as_sum (X : full_equivalence_data a) (s : OnePoint (ZMod p)) : X.V = X.F (one_point_to_finsupp s) ⊞₂ X.F (one_point_to_sign_map s) :=
  X.f_sum_span_invariant basis_linearly_independent (span_of_coords_eq_span_of_basis s)
theorem equiv_implies_same_V {X Y : full_equivalence_data a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (basis_ne_zero_x 0), h.F (basis_ne_zero_x 1)]
theorem V_scales_linearly (t : ℝ≥0) (X : full_equivalence_data a) : (t • X).V = t • X.V := (smul_sup_x t _ _).symm
theorem val_is_binary_sum {X Y Z : full_equivalence_data a} (h : good_tuple_structure_growth_sequence_moments X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have H_dominates_image : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (Y.f i) (Y.h i) := fun i => Y.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support i) (by simp)
  have par : ∀ {W : full_equivalence_data a}, all_four_evals_vanish W Y → ∀ i j, sieve_parameter_conditions (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((H_dominates_image i).step_decomposition_iff _).1 (hW.equiv_f_v_orthogonality (dual_basis_finite_support i) (by simp) (basis_ne_zero_x j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have h_sieve_params : ∀ i, sieve_parameter_conditions (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => sieve_parameter_conditions.box (H_dominates_image i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (basis_ne_zero_x 0), h.F (basis_ne_zero_x 1),
    ← sieve_parameter_conditions.shift_assoc (H_dominates_image 1) (sieve_parameter_conditions.box (H_dominates_image 1) (par h.1 1 0) (par Y.equiv_relation_reflexive 1 0)) (par h.1 1 1),
    ← sieve_parameter_conditions.shift_assoc (H_dominates_image 1) (h_sieve_params 1) (par Y.equiv_relation_reflexive 1 0), add2_comm (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← sieve_parameter_conditions.shift_assoc (H_dominates_image 0) (par h.1 0 1) (par h.1 0 0), add2_comm (X.f 1)]
theorem dist_bound_by_f_zero {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, X.square_of_F_d (basis_ne_zero_x 1), Y.square_of_F_d (basis_ne_zero_x 1),
      h.f_f_invariant_under_relation (basis_ne_zero_x 1)]
  rw [V, V]
  linarith [shift_isometry (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem norm_at_s_squared_formula (X : full_equivalence_data a) (s : OnePoint (ZMod p)) : norm_from_origin (X.midpoint_def s) ^ 2 = norm_from_origin (X.f 0) ^ 2 / 2 := by
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, X.equiv_relation_reflexive.point_subspace_pairing_formula, ite_eq_left rfl, f_zero_distance, inner_self_eq_norm_sq_normed_cone_structure_2]
end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
