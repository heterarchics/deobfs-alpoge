module
public import Proofs.fiber_graph_weight_data
public import Proofs.diophantine_approx_polynomials
public import Proofs.frame_integrality_submodule
public import Proofs.coeff_sum_trace

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev degree_bound_polynomial_linear_recurrence_and_polynomial_bounds (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev bounded_by_Q (g d : ℕ) : Type := Fin 3 → Fin (basis_count_formula g d) → Fin (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g + 1)

def geometric_setup_linear_recurrence_and_polynomial_bounds.local_covering_condition_linear_recurrence_and_polynomial_bounds {g d : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) (e : Fin (basis_count_formula g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : reduction_data_structure_linear_recurrence_and_polynomial_bounds X.K X.convex_closure X.L l) (la la' : bounded_by_Q g d) : Prop :=
  ∃ (e' : Fin (basis_count_formula g d) → r.reduction_type) (G G' : r.kernel_of_derivation_degree_bound_rational_evaluation[X][Y]),
    (∀ a, e' a = r.reduction.reduce_element (algebraMap X.K X.L (e a / dual_derivation X.F X.x r.coord ^ 4))) ∧
    full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation r.kernel_of_derivation_degree_bound_rational_evaluation (r.reduction.reduce_element (algebraMap X.K X.L r.coord)))
      (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' la) G ∧
    full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation r.kernel_of_derivation_degree_bound_rational_evaluation (r.reduction.reduce_element (algebraMap X.K X.L r.coord)))
      (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' la') G' ∧
    ∀ P : place_type_measure_minkowski_constructions r.kernel_of_derivation_degree_bound_rational_evaluation r.reduction_type,
      (P.1 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' la)) ≤ 1 ∧ P.1 (aeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' la)) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G)) = 1) ∨
        valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' la')) G' P

variable {s : graph_data_with_weight_condition} {d : ℕ}

structure global_covering_structure (la : s.σ.Γ → bounded_by_Q s.σ.g d) (X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d) (e : Fin (basis_count_formula s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  affine_open_contains_evaluation_range : ∀ c, X.good_polynomial_condition_diophantine_approximation_bounds_5 e (la c) (G c)
  covers : X.ratio_set_condition e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L,
    P.to_fin_conversion (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la s.σ.base_point_of_sigma) 0)) + X.scaled_generator_x P ≤ 1
  monic : coeff_one_and_degree_le s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la s.σ.base_point_of_sigma))) π) →
    ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L, P.1 (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la s.σ.base_point_of_sigma)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.convex_closure (a i)) → P.to_fin_conversion (t - algebraMap X.convex_closure X.L (P.ev t)) = 1
  submodule_family_from_aux : ∀ l (hl : l ∉ X.S), X.local_covering_condition_linear_recurrence_and_polynomial_bounds e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem geometric_setup_linear_recurrence_and_polynomial_bounds.transcendental_conjugate_product_eq_one {g d : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) {T : X.K} (hT : Transcendental X.F T) :
    dual_derivation X.F T X.x * dual_derivation X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := transcendental_implies_valuation_condition X.convex_closure X.L hT
  have h := tangent_vector_chain_rule hTs (transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental) (algebraMap X.K X.L T)
  rw [differential_at_tangent_vector_of_unit hTs] at h
  rw [map_mul, map_one, commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L hT, commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L X.transcendental]
  exact h.symm

private theorem vandermonde_determinant_nonzero_linear_recurrence_and_polynomial_bounds {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : gowers_sphere_energy_bounds ι → F)
    (v : derivative_condition ι) : pair_polynomial_construction r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def graph_data_with_weight_condition.auxiliary_degree_sq_plus_r (s : graph_data_with_weight_condition) : ℕ := s.σ.degree_param_map_ring_hom_group ^ 2 + s.β.r

def graph_data_with_weight_condition.local_height_error_bound (s : graph_data_with_weight_condition) : ℕ :=
  Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types * ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r)

namespace global_covering_structure

variable {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d} {e : Fin (basis_count_formula s.σ.g d) → X.K} (C : global_covering_structure la X e)

abbrev eval_at_gamma (_C : global_covering_structure la X e) (c : s.σ.Γ) : X.K := ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c))

abbrev eval2_at_gamma (_C : global_covering_structure la X e) (c : s.σ.Γ) : X.K := ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c))

abbrev jensen_bihomomorphism (c : s.σ.Γ) : X.K := aevalAeval (C.eval_at_gamma c) (C.eval2_at_gamma c) (derivative (C.G c))

def eta_map : s.extended_vertex_type → X.K
  | .inl c => C.eval_at_gamma c
  | .inr v => (aeval (C.eval_at_gamma s.σ.base_point_of_sigma) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def zeta_map : s.extended_vertex_type → X.K
  | .inl c => C.jensen_bihomomorphism c ^ s.σ.degree_param_map_ring_hom_group
  | .inr v => aeval (C.eta_map (.inr v)) (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a) v)

private theorem degree_strictly_positive : 0 < s.σ.degree_param_map_ring_hom_group := by
  have := s.σ.two_le
  unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
  omega

private theorem G_c_satisfies_degree_condition (c : s.σ.Γ) : coeff_one_and_degree_le s.σ.degree_param_map_ring_hom_group (C.G c) := by
  have e : (C.G c).natDegree = s.σ.degree_param_map_ring_hom_group := (C.affine_open_contains_evaluation_range c).nat_degree_equals_A_degree s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.monic.coeff_natDegree

private theorem denominator_nonzero_perturbed_var_map_bounds (v : derivative_condition (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem aeval_linear_substitution_identity_perturbed_var_map_bounds (v : derivative_condition (Fin s.β.r)) : aeval (C.eval_at_gamma s.σ.base_point_of_sigma) C.π =
    aeval (C.eta_map (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [eta_map]
  rw [mul_div_cancel₀ _ (C.denominator_nonzero_perturbed_var_map_bounds v), sub_add_cancel]

private theorem field_adjoin_equality (v : derivative_condition (Fin s.β.r)) :
    X.F⟮C.eta_map (.inr v)⟯ = X.F⟮aeval (C.eval_at_gamma s.σ.base_point_of_sigma) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [eta_map]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.aeval_linear_substitution_identity_perturbed_var_map_bounds v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem eta_is_transcendental (η : s.extended_vertex_type) : Transcendental X.F (C.eta_map η) := by
  cases η with
  | inl c => exact (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.transcendental
  | inr v =>
    have H := (C.affine_open_contains_evaluation_range s.σ.base_point_of_sigma).poly_c_g_satisfies_condition.transcendental_aeval_pi s.β.d_pos C.monic
    rw [C.aeval_linear_substitution_identity_perturbed_var_map_bounds v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem finrank_of_adjoin_eta (η : s.extended_vertex_type) : finrank X.F⟮C.eta_map η⟯ X.K = s.σ.degree_param_map_ring_hom_group * s.weight_map_extended_vertex_fiber_types η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.eval_at_gamma c⟯ X.K = s.σ.degree_param_map_ring_hom_group * 1
    rw [mul_one, ← (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.natDegree_eq]
    exact (C.affine_open_contains_evaluation_range c).nat_degree_equals_A_degree s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.eta_map (.inr v)⟯ X.K = s.σ.degree_param_map_ring_hom_group * s.β.d
    rw [C.field_adjoin_equality v]
    exact (C.affine_open_contains_evaluation_range s.σ.base_point_of_sigma).poly_c_g_satisfies_condition.finrank_adjoin_mul_degree (C.G_c_satisfies_degree_condition _) degree_strictly_positive s.β.d_pos C.monic

theorem frame_span_is_finite_dimensional (η : s.extended_vertex_type) : FiniteDimensional X.F⟮C.eta_map η⟯ X.K := by
  have hd : 0 < s.weight_map_extended_vertex_fiber_types η := by cases η <;> simp [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.finrank_of_adjoin_eta]; exact Nat.mul_pos degree_strictly_positive hd)

theorem frame_scalar_nonzero (η : s.extended_vertex_type) : C.zeta_map η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.affine_open_contains_evaluation_range c).map_ne_zero_2.2.1
  | inr v => exact fun h => C.eta_is_transcendental (.inr v) ⟨_, vandermonde_determinant_nonzero_linear_recurrence_and_polynomial_bounds _ v, h⟩

theorem frame_valuation_at_x (η : s.extended_vertex_type) :
    dual_derivation X.F (C.eta_map η) X.x ≠ 0 ∧ dual_derivation X.F (C.eta_map η) X.x * dual_derivation X.F X.x (C.eta_map η) = 1 := by
  have h := X.transcendental_conjugate_product_eq_one (C.eta_is_transcendental η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def build_frame (η : s.extended_vertex_type) : Frame X.F X.K where
  T := C.eta_map η
  μ := C.zeta_map η * dual_derivation X.F (C.eta_map η) X.x
  transcendental := C.eta_is_transcendental η
  finite := C.frame_span_is_finite_dimensional η
  mu_ne_zero := mul_ne_zero (C.frame_scalar_nonzero η) (C.frame_valuation_at_x η).1

def height_one_index_set (l : HeightOneSpectrum (𝓞 X.F)) : Set (gowers_sphere_energy_bounds (Fin s.β.r)) :=
  tree_data_witt_verschiebung_filtration_2.bounded_cross_ratio_set (FinitePlace.mk l).1 C.a 1

def infinite_place_index_set (v : InfinitePlace X.F) : Set (gowers_sphere_energy_bounds (Fin s.β.r)) :=
  tree_data_witt_verschiebung_filtration_2.bounded_cross_ratio_set v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def lift_index_set_to_sum (Q : Set (gowers_sphere_energy_bounds (Fin s.β.r))) : Set s.extended_vertex_type := Sum.inr '' {v | pair_satisfies_condition Q v}

theorem height_one_index_set_nonempty (hT : combined_properties_bundle_structure) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    tree_data_witt_verschiebung_filtration_2.admissible_growth (C.height_one_index_set l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.vandermonde_bound (Fin s.β.r) X.F _ C.a C.injective hna i

theorem infinite_place_index_set_nonempty (hT : combined_properties_bundle_structure) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    tree_data_witt_verschiebung_filtration_2.admissible_growth (C.infinite_place_index_set v) Finset.univ i :=
  hT.abs_value_injective_bound (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def build_covering_data (hT : combined_properties_bundle_structure) : frame_indexing_data X.F X.K s.extended_vertex_type where
  frame := C.build_frame
  spectrum_to_set l := if l ∈ X.S then lift_index_set_to_sum (C.height_one_index_set l) else {.inl (C.pair l).1}
  place_to_set v := lift_index_set_to_sum (C.infinite_place_index_set v)
  indexing_nonempty l := by
    split_ifs
    · obtain ⟨v, frame_derivative_formula⟩ := exists_pair_from_large_finset_satisfies_condition (C.height_one_index_set_nonempty hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, frame_derivative_formula, rfl⟩
    · exact Set.singleton_nonempty _
  h_nonempty_4 v := by
    obtain ⟨w, hw⟩ := exists_pair_from_large_finset_satisfies_condition (C.infinite_place_index_set_nonempty hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def scalar_family_evaluation (f : fiber_index_type s.σ.g → X.K) (η : s.extended_vertex_type) : extended_fiber_index s.σ.g → X.K
  | .inl i => (C.build_frame η).triv i.1.1 (f i)
  | .inr true => C.zeta_map η
  | .inr false => C.eval2_at_gamma (s.vertex_projection η)

structure ring_aut_extension_structure (f : fiber_index_type s.σ.g → X.K) (b : coefficient_data s X.F) : Prop where
  cone_membership_from_bound : b.validity_conditions_ring_homomorphism_compatibility
  eqn_poly : ∀ c, b.eqn_poly c = C.G c
  poly : tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi b.branch = C.π
  value : b.gen_element_of_index_schanuel_main_existence = C.a
  index_zero_index_type_constructors_3 : ∀ c i, aevalAeval (C.eval_at_gamma c) (C.eval2_at_gamma c) (b.index_zero_index_type_constructors_3 c (s.basis i)) * dual_derivation X.F X.x (C.eval_at_gamma c) ^ i.1.1 =
    f i * C.jensen_bihomomorphism c ^ (i.1.1 * s.σ.degree_param_map_ring_hom_group)
  local_deriv_bound : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.eval_at_gamma c) (C.eval2_at_gamma c) (b.index_zero_index_type_constructors_3 c (s.σ.s c' j)) * dual_derivation X.F X.x (C.eval_at_gamma c) ^ 4 =
      t • triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c') j * C.jensen_bihomomorphism c ^ (4 * s.σ.degree_param_map_ring_hom_group)

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
