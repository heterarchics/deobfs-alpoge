module
public import Proofs.probabilistic_extension_pairing
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space

section State
variable {K : Type} [Field K] {M N P : finite_strict_complete_distance.{0} K}
def galois_descendable_refl (M : finite_strict_complete_distance.{0} K) : finite_strict_complete_distance.chain_transfer_class M M where
  to_onnf_abbrev _ _ := OrderHom.id
  length_preserved_by_graded _ _ _ := rfl
  quotient_top_decomposition _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  saturated_commutes_with_quotient _ _ := rfl
def galois_descendable_comp (d : finite_strict_complete_distance.chain_transfer_class M N) (d' : finite_strict_complete_distance.chain_transfer_class N P) : finite_strict_complete_distance.chain_transfer_class M P where
  to_onnf_abbrev ι _ := (d'.to_onnf_abbrev ι).comp (d.to_onnf_abbrev ι)
  length_preserved_by_graded ι _ A := (d'.length_preserved_by_graded ι _).trans (d.length_preserved_by_graded ι A)
  quotient_top_decomposition ι _ := by simp [d.quotient_top_decomposition, d'.quotient_top_decomposition]
  map_le t A := (d'.map_le t _).trans ((d'.to_onnf_abbrev _).mono (d.map_le t A))
  le_comap t B := ((d'.to_onnf_abbrev _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  saturated_commutes_with_quotient A B := by simp [d.saturated_commutes_with_quotient, d'.saturated_commutes_with_quotient]
theorem composition_of_equiversions (d : finite_strict_complete_distance.chain_transfer_class M N) (d' : finite_strict_complete_distance.chain_transfer_class N P) (x) :
    (galois_descendable_comp d d').to_module_map x = d'.to_module_map (d.to_module_map x) := rfl
structure galois_descent_data_galois_descent_heights (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : finite_strict_complete_distance.{0} K
  d : finite_strict_complete_distance.chain_transfer_class M N
  weight_inverse_exists : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map g.1) (d.to_module_map g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def galois_descent_data_galois_descent_heights.init (h : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2) : galois_descent_data_galois_descent_heights 𝒢 := ⟨M, galois_descendable_refl M, h⟩
theorem galois_descent_data_galois_descent_heights.init_morphism_is_identity (h : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair g.1 g.2) (x) : (galois_descent_data_galois_descent_heights.init h).d.to_module_map x = x := rfl
theorem galois_descent_data_galois_descent_heights.equivariant_map_additive (σ : galois_descent_data_galois_descent_heights 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) :
    σ.d.to_module_map (x ⊞₂ n) = σ.d.to_module_map x ⊞₂ σ.d.to_module_map n ∧ σ.d.to_module_map (x ⊞₂ n') = σ.d.to_module_map x ⊞₂ σ.d.to_module_map n' := by
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.d.to_module_map n) (σ.d.to_module_map n') := σ.weight_inverse_exists (n, n') h
  have := ((relation_reflects_under_embedding σ.d o).bilinear_form_tau_equivalence x).1 hx
  have := o.determinant_increases_distance (σ.d.to_module_map x)
  constructor <;> apply σ.d.equivariant_map_additive <;> linarith [σ.d.determinant_increases_distance x n, σ.d.determinant_increases_distance x n']
theorem galois_descent_data_galois_descent_heights.existence_of_extended_morphism_with_distance (σ : galois_descent_data_galois_descent_heights 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate g.1 g.2 V) :
    ∃ τ : galois_descent_data_galois_descent_heights 𝒢, (∀ x y, fin_sum_inclusion (σ.d.to_module_map x) (σ.d.to_module_map y) ≤ fin_sum_inclusion (τ.d.to_module_map x) (τ.d.to_module_map y)) ∧
      (∀ z, fin_sum_inclusion (τ.d.to_module_map z) (τ.d.to_module_map V) = fin_sum_inclusion (σ.d.to_module_map z) (σ.d.to_module_map V)) ∧
      ∀ z x, fin_sum_inclusion (τ.d.to_module_map z) (τ.d.to_module_map x ⊞₂ τ.d.to_module_map V) =
        fin_sum_inclusion (τ.d.to_module_map z) (τ.d.to_module_map x) + fin_sum_inclusion (τ.d.to_module_map z) (τ.d.to_module_map V) := by
  obtain ⟨N', d', V', -, hg, -, -, h_le_two_s_minus_t, -⟩ :=
    finite_strict_complete_distance.group_action_embedding_existence σ.N (σ.d.to_module_map V) (finite_strict_complete_distance.group_action_on_matroid.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', galois_descendable_comp σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [composition_of_equiversions]
  · have o := σ.weight_inverse_exists g hg'
    refine h_le_two_s_minus_t _ _ o ((o.bilinear_form_tau_equivalence _).2 (le_antisymm (o.determinant_increases_distance _) ?_))
    linarith [σ.d.determinant_increases_distance V g.1, σ.d.determinant_increases_distance V g.2, ((relation_reflects_under_embedding σ.d o).bilinear_form_tau_equivalence V).1 (hV g hg')]
  exacts [d'.determinant_increases_distance _ _, hg.invariant_2 _, hg.weight_inverse_exists.additive_pairing (hg.transitive_via _) (hg.transitive_via _)]
theorem between_add_closed {L : Type*} [valued_complete_lattice L] {n n' x y : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (x ⊞₂ y) := h.between_add_closed hx hy

end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def one_point_to_sign_map : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def one_point_to_pair_galois_descent_heights : OnePoint (ZMod p) → complex_structure_matrix p
  | OnePoint.infty => dual_eval_map p 1
  | (_ : ZMod p) => dual_eval_map p 0
theorem first_coord_times_second_eq_one (s : OnePoint (ZMod p)) : one_point_embedding s (one_point_to_sign_map s) = 1 := by
  induction s using OnePoint.rec <;> simp [one_point_embedding, one_point_to_sign_map]
theorem one_point_embedding_nonvanishing (s : OnePoint (ZMod p)) : one_point_embedding s (one_point_to_sign_map s) ≠ 0 := by
  simp [first_coord_times_second_eq_one]
theorem nonzero_galois_descent_heights (s : OnePoint (ZMod p)) : one_point_to_sign_map s ≠ 0 := fun h =>
  one_point_embedding_nonvanishing s (by rw [h, map_zero])
theorem first_coord_times_third_eq_zero (s : OnePoint (ZMod p)) : one_point_embedding s (one_point_to_finsupp s) = 0 := bilinear_form_vanishes_iff_eq_public.2 rfl
theorem at_zero_is_e0 : one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [one_point_to_finsupp]
theorem exists_g_matching_onepoint_values (s : OnePoint (ZMod p)) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s ∧ g.1 (e p 1) = one_point_to_sign_map s ∧
      twist_by_subgroup_element g (dual_eval_map p 1) = one_point_embedding s := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![one_point_to_finsupp s, one_point_to_sign_map s] ![one_point_to_pair_galois_descent_heights s, one_point_embedding s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, one_point_to_pair_galois_descent_heights, basis_vector_is_finite_support, one_point_pairing_finite_support])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, one_point_to_pair_galois_descent_heights, one_point_to_finsupp, one_point_to_sign_map, one_point_embedding])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def choose_morphism_galois_descent_heights (s : OnePoint (ZMod p)) : eventually_basis_fixing_subgroup p := (exists_g_matching_onepoint_values s).choose
theorem map_eval_zero_eq_first_value (s : OnePoint (ZMod p)) : (choose_morphism_galois_descent_heights s).1 (e p 0) = one_point_to_finsupp s :=
  (exists_g_matching_onepoint_values s).choose_spec.1
theorem map_eval_one_eq_second_value (s : OnePoint (ZMod p)) : (choose_morphism_galois_descent_heights s).1 (e p 1) = one_point_to_sign_map s :=
  (exists_g_matching_onepoint_values s).choose_spec.2.1
theorem predicate_holds_for_constructed_map (s : OnePoint (ZMod p)) : twist_by_subgroup_element (choose_morphism_galois_descent_heights s) (dual_eval_map p 1) = one_point_embedding s :=
  (exists_g_matching_onepoint_values s).choose_spec.2.2
theorem span_image_eq_map_submodule (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {one_point_to_finsupp s, one_point_to_sign_map s} := by
  induction s using OnePoint.rec with
  | infty => simp only [one_point_to_finsupp, one_point_to_sign_map]; rw [Set.pair_comm]
  | coe s =>
    simp only [one_point_to_finsupp, one_point_to_sign_map]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem linear_independent_std_basis_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (dual_eval_map p 0) h, by simpa using congrArg (dual_eval_map p 1) h⟩

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
theorem V_explicit_formula (X : full_equivalence_data a) (s : OnePoint (ZMod p)) : X.V = X.F (one_point_to_finsupp s) ⊞₂ X.F (one_point_to_sign_map s) :=
  X.F_span_invariance linear_independent_std_basis_pair (span_image_eq_map_submodule s)
theorem equivalent_objects_have_equal_V {X Y : full_equivalence_data a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (basis_ne_zero_x 1))
theorem V_smul_scalar (t : ℝ≥0) (X : full_equivalence_data a) : (t • X).V = t • X.V := (box_equivariant t _ _).symm
theorem triple_relation_V_is_sup {X Y Z : full_equivalence_data a} (h : structured_height_bound X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : full_equivalence_data a) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (U.f i) (U.h i) := U.F_H_compatibility (basis_vector_is_finite_support i) (by simp)
  have k {U W : full_equivalence_data a} (hc : all_four_evals_vanish U W) (i j : ℕ) : W.pairwise_condition_abbreviation j (U.f i) :=
    hc.equiv_relation_F_H_pairing (basis_vector_is_finite_support j) (by simp) (basis_ne_zero_x i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (basis_ne_zero_x 0), h.F (basis_ne_zero_x 1),
    ← (o Y 1).smooth_add_assoc ((o Y 1).between_add_closed (k h.1 0 1) (k Y.reflexive_bounded_linear_combination_extremality 0 1)) (k h.1 1 1),
    (o X 1).smooth_add_assoc (k X.reflexive_bounded_linear_combination_extremality 0 1) (k h.1.symm 0 1), op_commutativity (Y.f 0) (X.f 1),
    ← (o Y 0).smooth_add_assoc (k h.1 0 0) (k h.1 1 0),
    (o Y 1).smooth_add_assoc ((o Y 1).between_add_closed (k h.1 0 1) (k h.1 1 1)) (k Y.reflexive_bounded_linear_combination_extremality 0 1)]
theorem dist_bound_via_f_zero {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, X.F_d_equals_f0 (basis_ne_zero_x 1), Y.F_d_equals_f0 (basis_ne_zero_x 1), h.f_f_inner_product (basis_ne_zero_x 1)]
  exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem norm_squared_half_of_f_zero (X : full_equivalence_data a) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (X.half_sum_def s) ^ 2 = p_adic_norm_formula (X.f 0) ^ 2 / 2 := by
  rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, X.reflexive_bounded_linear_combination_extremality.equivalent_pair_inner_product_formula s s]; simp [f_zero_distance]

end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
