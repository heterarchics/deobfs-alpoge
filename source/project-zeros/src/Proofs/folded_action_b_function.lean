module

public import Proofs.height_function_structure
public import Proofs.zero_locus_retraction
public import Proofs.cone_group_actions
public import Proofs.lattice_lift_preimage
public import Proofs.ext_galois_module_lifting
public import Proofs.permutation_renaming_unpair
public import Proofs.bilinear_form_lower_bound_2
public import Proofs.masking_bilinear_bounds
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.rat_integral_functional
public import Proofs.bounded_orbit_measure_convexity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

namespace foldl_action_preserves_zero_locus

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓}

theorem origin_in_set_B : (filtration_data_field_galois_approximation.o : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) ∈ zero_locus_with_condition_set B := by
  have h_degree_bound_34 : B.T.o.pow Unit ∈ B.T.L Unit := B.T.o_in_C_unit Unit
  have h_valuation_eq : B.T.o ∈ B.T.C Unit := by
    have := B.T.pointwise_bound Unit h_degree_bound_34
    rwa [ring_like_structure_on_relation.sub_pow_unit_eq_id] at this
  refine ⟨B.pair_equiv_fin_mul.rank_zero_eq_zero, h_degree_bound_34, 0, ?_⟩
  show B.T.power_2 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.power_2 (-0) B.T.o
  rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq, ring_like_structure_on_relation.sub_pow_unit_eq_id]
  exact ⟨le_rfl, le_rfl⟩

theorem limit_in_cone {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) {z : M.F} (hz : is_regular_point z) :
    upper_set B n z ∈ zero_locus_with_condition_set B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [tower_action_preserves_weight hn.2]; exact hn.1, tower_action_preserves_predicate hn.2 ha⟩

theorem foldl_action_preserves_set_B {node_field_element : List M.F} (hb : ∀ z ∈ node_field_element, is_regular_point z) {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : n ∈ zero_locus_with_condition_set B) : node_field_element.foldl (upper_set B) n ∈ zero_locus_with_condition_set B := by
  induction node_field_element generalizing n with
  | nil => exact hn
  | cons z node_field_element ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (limit_in_cone hn (hb z List.mem_cons_self))

theorem foldl_nonexp_distance_bound {node_field_element : List M.F} (hc : ∀ z ∈ node_field_element, is_zero_element z) (hb : ∀ z ∈ node_field_element, is_regular_point z)
    {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) :
    dist (node_field_element.foldl (upper_set B) n) filtration_data_field_galois_approximation.o ≤ dist n filtration_data_field_galois_approximation.o + (node_field_element.map norm_from_origin).sum := by
  induction node_field_element generalizing n with
  | nil => simp
  | cons z node_field_element ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (limit_in_cone hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (upper_set B n z) n filtration_data_field_galois_approximation.o
    have h3 := retraction_distance_to_base hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem b_function_lower_bound_after_foldl {node_field_element : List M.F} (hc : ∀ z ∈ node_field_element, is_zero_element z) (hb : ∀ z ∈ node_field_element, is_regular_point z)
    {y : M.F} (hy : is_zero_element y) (c : ℝ) (hip : ∀ z ∈ node_field_element, -(c * norm_from_origin z) ≤ inner_product_form y z)
    {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) :
    B.pair_equiv_fin_mul.b y n - c * (node_field_element.map norm_from_origin).sum ≤ B.pair_equiv_fin_mul.b y (node_field_element.foldl (upper_set B) n) := by
  induction node_field_element generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z node_field_element ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (limit_in_cone hn (hb z List.mem_cons_self))
    have h2 := busemann_subadditivity hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.pair_equiv_fin_mul.b y (List.foldl (upper_set B) n (z :: node_field_element)) =
        B.pair_equiv_fin_mul.b y (List.foldl (upper_set B) (upper_set B n z) node_field_element) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem b_function_at_origin_lower_bound {node_field_element : List M.F} (hc : ∀ z ∈ node_field_element, is_zero_element z) (hb : ∀ z ∈ node_field_element, is_regular_point z)
    {y : M.F} (hy : is_zero_element y) (c : ℝ) (hip : ∀ z ∈ node_field_element, -(c * norm_from_origin z) ≤ inner_product_form y z) :
    -(c * (node_field_element.map norm_from_origin).sum) ≤ B.pair_equiv_fin_mul.b y (node_field_element.foldl (upper_set B) filtration_data_field_galois_approximation.o) :=
  calc -(c * (node_field_element.map norm_from_origin).sum) = B.pair_equiv_fin_mul.b y filtration_data_field_galois_approximation.o - c * (node_field_element.map norm_from_origin).sum := by
        rw [B.pair_equiv_fin_mul.b_at_origin_is_zero]; ring
    _ ≤ _ := b_function_lower_bound_after_foldl hc hb hy c hip origin_in_set_B

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def group_action_instance (h : masking_structure L) : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) h.W.M := ⟨h.W.act, h.W.log_bound_invariant⟩

theorem fixpoint_of_supported_element {h : masking_structure L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {z : h.W.M.F} (hz : ∃ I : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership I ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z) :
    (group_action_instance h).to_module_map (pair_shift g) z = z := by
  obtain ⟨I, hI, w_mem⟩ := hz
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
  have h_aeval_eq_5 : Renaming (pair_shift g).1 (J.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) := renaming_equiv_preserves_renaming left_kernel_of_one_minus_eps
  have hd : Disjoint I (J.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact w_mem (pair_shift g) _ h_aeval_eq_5 hd

theorem foldl_fixed_point_under_action {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {node_field_element : List h.W.M.F}
    (hz : ∀ z ∈ node_field_element, (group_action_instance h).to_module_map g z = z) {n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : (h.universal_parametrization_main p).map_X_group_action_on_points g n = n) :
    (h.universal_parametrization_main p).map_X_group_action_on_points g (node_field_element.foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) n) = node_field_element.foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) n := by
  induction node_field_element generalizing n with
  | nil => exact hn
  | cons z node_field_element ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [action_commutes_with_approximation_and_galois_module_lifting (h.block_diagonal_matrix_house_bound_infrastructure p) (h.universal_parametrization_main p) (group_action_instance h) (h.action_commutes_with_submodule_map p), hn, hz z List.mem_cons_self]

theorem phi_preserves_foldl_action_preserves_zero_locus (h : Ext L) (y : h.W.M.F) : ((construct_from_ext h).φ y).step_mean = y.step_mean := by
  show (apply_chosen_hom_to_element (ext_implies_approximation_and_galois_module_lifting h) y).step_mean = y.step_mean
  simp only [apply_chosen_hom_to_element, step_function_structure_entropy_decomposition_determinant.step_mean, finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4]

theorem phi_vanishes_on_covered_element (h : Ext L) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) {z : h.W.M.F}
    (hz : ∃ J : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership J ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z) : inner_product_form ((construct_from_ext h).φ (h.W.F x)) z = 0 := by
  haveI := h.is_dense_field_ext
  obtain ⟨J, left_kernel_of_one_minus_eps, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (h.W.F x) := w_function_preserved_under_condition (W := h.W) hI
  obtain ⟨g, hg⟩ := exists_group_element_for_finset (ext_implies_approximation_and_galois_module_lifting h) I
  have heq : (construct_from_ext h).φ (h.W.F x) = g • h.W.F x := hg _ w_mem
  have hN : is_nonpositive_on_special_set ((construct_from_ext h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h.W.invariant_under_group_action_admissible_group_action_3]
    exact implies_probabilistic_independence_bounds_5 (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact left_kernel_of_one_minus_eps _ hn' m rfl
  exact inner_disjoint_support_zero (W := h.W) hd hN (span_image_preservation (ext_implies_approximation_and_galois_module_lifting h) w_mem) hzJ

end Host

end foldl_action_preserves_zero_locus

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure galois_descent_data_galois_descent_heights (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) where
  node_field_element : List h.W.M.F
  shifted_inclusion_map : ∀ z ∈ node_field_element, is_zero_element z
  bdd : ∀ z ∈ node_field_element, is_regular_point z
  tail_span : ∀ z ∈ node_field_element, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership I ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z

namespace galois_descent_data_galois_descent_heights

variable {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} (s : galois_descent_data_galois_descent_heights h p)

def def_height_bounds_and_constructions_3 : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := s.node_field_element.foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) filtration_data_field_galois_approximation.o

def edge_length : ℝ := (s.node_field_element.map norm_from_origin).sum

theorem approximation_bound_nonneg : 0 ≤ s.edge_length :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem grid_endpoint_in_set : s.def_height_bounds_and_constructions_3 ∈ zero_locus_with_condition_set (h.block_diagonal_matrix_house_bound_infrastructure p) :=
  foldl_action_preserves_zero_locus.foldl_action_preserves_set_B s.bdd foldl_action_preserves_zero_locus.origin_in_set_B

theorem span_implies (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (h.universal_parametrization_main p).app (pair_shift g) s.def_height_bounds_and_constructions_3.pt.1 = s.def_height_bounds_and_constructions_3.pt.1 :=
  congrArg (fun n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X => n.pt.1)
    (foldl_action_preserves_zero_locus.foldl_fixed_point_under_action (pair_shift g) (fun z hz => foldl_action_preserves_zero_locus.fixpoint_of_supported_element g (s.tail_span z hz)) ((h.universal_parametrization_main p).action_fixes_base_point_group_action_on_points (pair_shift g)))

theorem dist_leq_l1_bound : dist s.def_height_bounds_and_constructions_3 filtration_data_field_galois_approximation.o ≤ s.edge_length := by
  have := foldl_action_preserves_zero_locus.foldl_nonexp_distance_bound s.shifted_inclusion_map s.bdd (foldl_action_preserves_zero_locus.origin_in_set_B (B := h.block_diagonal_matrix_house_bound_infrastructure p))
  rw [dist_self, zero_add] at this
  exact this

theorem bilinear_form_lower_bound_equivariant_reduction_and_bilinear_forms {y : h.W.M.F} (hy : y.step_mean = 0) :
    -(norm_from_origin (proj_onto_set y) * s.edge_length) ≤ (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y) s.def_height_bounds_and_constructions_3 := by
  have hc : is_zero_element ((construct_from_ext h.toExt).φ y) := (foldl_action_preserves_zero_locus.phi_preserves_foldl_action_preserves_zero_locus h.toExt y).trans hy
  exact foldl_action_preserves_zero_locus.b_function_at_origin_lower_bound s.shifted_inclusion_map s.bdd hc (norm_from_origin (proj_onto_set y)) fun z hz => by
    obtain ⟨J, left_kernel_of_one_minus_eps, hzJ⟩ := s.tail_span z hz
    exact bilinear_form_projection_lower_bound.bilinear_form_lower_bound_bilinear_form_projection_lower_bound_2 h.toExt hy (s.shifted_inclusion_map z hz) left_kernel_of_one_minus_eps hzJ

theorem bilinear_form_sum_nonpositive_equivariant_reduction_and_bilinear_forms {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.W.F x) (h.W.F x')) (n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hn : (h.pair_equiv_fin_mul p).lub_value n = 0) :
    (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ (h.W.F x)) n + (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.is_dense_field_ext
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := exists_group_element_for_finset (ext_implies_approximation_and_galois_module_lifting h.toExt) (I ∪ I')
  have e1 : (construct_from_ext h.toExt).φ (h.W.F x) = h.W.cyclic_permutation g (h.W.F x) :=
    hg _ ((w_function_preserved_under_condition (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (construct_from_ext h.toExt).φ (h.W.F x') = h.W.cyclic_permutation g (h.W.F x') :=
    hg _ ((w_function_preserved_under_condition (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.pair_equiv_fin_mul p).lub_value ((h.universal_parametrization_main p).map_X_group_action_on_points g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.universal_parametrization_main p).lub_value g⁻¹ n'.pt.2
  have k := masking_structure_bilinear_bounds.bilinear_form_sum_nonpositive_masking_structure_bilinear_bounds h p ⟨I, hI⟩ ⟨I', hI'⟩ h_le_two_s_minus_t _ hvol
  have e : (h.universal_parametrization_main p).map_X_group_action_on_points g ((h.universal_parametrization_main p).map_X_group_action_on_points g⁻¹ n') = n' := by
    rw [← (h.universal_parametrization_main p).action_mul_compatibility_group_action_on_points, mul_inv_cancel, (h.universal_parametrization_main p).map_X_identity]
  have ceiling_quotient_formula := h.S_b_invariant p g (h.W.F x) ((h.universal_parametrization_main p).map_X_group_action_on_points g⁻¹ n')
  have degree_formula_local_embedding_approximation := h.S_b_invariant p g (h.W.F x') ((h.universal_parametrization_main p).map_X_group_action_on_points g⁻¹ n')
  rw [e] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  rw [e1, e2, ceiling_quotient_formula, degree_formula_local_embedding_approximation]
  exact k

theorem bilinear_form_sum_nonneg_at_approx {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.W.F x) (h.W.F x')) :
    0 ≤ (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ (h.W.F x)) s.def_height_bounds_and_constructions_3 +
      (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ (h.W.F x')) s.def_height_bounds_and_constructions_3 := by
  have key : ∀ {u : path_x pair_index_type_entropy_decomposition_determinant}, u.is_admissible_path_admissible_path_inner_product → 0 ≤ (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ (h.W.F u)) s.def_height_bounds_and_constructions_3 := by
    intro u hu
    have hc : is_zero_element ((construct_from_ext h.toExt).φ (h.W.F u)) :=
      (foldl_action_preserves_zero_locus.phi_preserves_foldl_action_preserves_zero_locus h.toExt _).trans (h.W.F_d_vanishes hu).1
    have := foldl_action_preserves_zero_locus.b_function_at_origin_lower_bound (B := h.block_diagonal_matrix_house_bound_infrastructure p) s.shifted_inclusion_map s.bdd hc 0
      (fun z hz => by rw [foldl_action_preserves_zero_locus.phi_vanishes_on_covered_element h.toExt hu (s.tail_span z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end galois_descent_data_galois_descent_heights

end spectral_character_approximation.matroid_extension
