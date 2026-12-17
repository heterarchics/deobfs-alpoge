module

public import Proofs.one_point_mobius_interp
import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X Y Z : full_equivalence_data a}

theorem midpoint_relation_for_shifted (h : all_four_evals_vanish Z X) (s) : sieve_parameter_conditions ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.midpoint_def s) :=
  (X.v_and_v_prime_orthogonal.mirror_eq_alternate_char.1 (h.equiv_preserves_betweenness_with_vertices s).1).subrelation_scalar_mult _
theorem midpoint_relation_both_shifts (h : all_four_evals_vanish Z X) : sieve_parameter_conditions ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    sieve_parameter_conditions ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.equiv_preserves_betweenness_with_vertices (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.equiv_preserves_betweenness_with_vertices OnePoint.infty
  rw [at_zero_is_e0] at f₀
  rw [bounded_linear_combination_hom_at_zero_eq_h_one] at h₁
  exact ⟨((X.v_and_v_prime_orthogonal.mirror_eq_alternate_char.1 (X.v_and_v_prime_orthogonal.mirror_add f₀ f₁)).subrelation_scalar_mult _).smul _,
    ((X.v_and_v_prime_orthogonal.mirror_eq_alternate_char.1 (X.v_and_v_prime_orthogonal.mirror_add h₀ h₁)).subrelation_scalar_mult _).smul _⟩

def half_sum_definition (Z X : full_equivalence_data a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem decomposition_with_half_sum (h : all_four_evals_vanish Z X) (s t) :
    Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_to_dual t) = (Z.midpoint_def s ⊞₂ X.midpoint_def t) ⊞₂ half_sum_definition Z X := by
  rw [← (Z.point_decomposition_via_midpoint s).1, ← (X.point_decomposition_via_midpoint t).2]
  exact sieve_parameter_conditions.add_add_comm_cone (Z.v_and_v_prime_orthogonal.smul _) (X.v_and_v_prime_orthogonal.smul _).symm (midpoint_relation_for_shifted Z.equiv_relation_reflexive s) (midpoint_relation_for_shifted h.symm t)
    (midpoint_relation_for_shifted h s).symm (midpoint_relation_for_shifted X.equiv_relation_reflexive t).symm (midpoint_relation_both_shifts h).1.symm

theorem symmetric_double_half_sum (h : all_four_evals_vanish Z X) {s t} (hst : s ≠ t) :
    (Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_to_dual t)) ⊞₂ (Z.F (one_point_to_finsupp t) ⊞₂ X.H (one_point_to_dual s)) = half_sum_definition Z X ⊞₂ half_sum_definition Z X := by
  obtain ⟨H_dominates_image, par⟩ := box_product_relation (X.v_and_v_prime_orthogonal.smul (1 / 2)).symm (Z.v_and_v_prime_orthogonal.smul (1 / 2)) (midpoint_relation_both_shifts h).1.symm
    (midpoint_relation_both_shifts h).2.symm
  have eval_with_bound := fun s t => sieve_parameter_conditions.box H_dominates_image (par _ (midpoint_relation_for_shifted h s).symm (midpoint_relation_for_shifted Z.equiv_relation_reflexive s))
    (par _ (midpoint_relation_for_shifted X.equiv_relation_reflexive t).symm (midpoint_relation_for_shifted h.symm t))
  have zero := (box_product_relation (X.point_subspaces_orthogonal hst.symm) (Z.point_subspaces_orthogonal hst) (triple_product_same_index_combined_element_construction h hst).symm (triple_product_same_index_combined_element_construction h hst.symm)).1
  rw [decomposition_with_half_sum h, decomposition_with_half_sum h, half_sum_definition,
    sieve_parameter_conditions.add_add_comm_cone H_dominates_image H_dominates_image (eval_with_bound s t) (eval_with_bound t s) (eval_with_bound s t) (eval_with_bound t s) (zero_mem_congruence_set H_dominates_image), zero, midpoint_zero_left]

theorem independent_of_second_index.half_module (hf : independent_of_second_index Z X) (h : all_four_evals_vanish Z X) {s t u} (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) :
    Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_to_dual t) = Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_to_dual u) := by
  rw [decomposition_with_half_sum h, decomposition_with_half_sum h, hf s t u hst transcendence_basis_implies_intermediate_field_generation]

theorem existence_of_g_for_characters {d : finsupp_zmod_p p} {φ φ' : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = d ∧ finite_support_shift g (dual_eval_map p 0) = φ ∧ finite_support_shift g (dual_eval_map p 0 - dual_eval_map p 1) = φ' := by
  have hψ : is_nonzero_vanishing_eventually p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, boolean_component_weight⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using boolean_component_weight)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [finite_support_shift, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem independent_of_second_index.submodule_x (hf : independent_of_second_index Z X) (h : all_four_evals_vanish Z X) {d : finsupp_zmod_p p} {φ φ' : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ)
    (hφ' : is_nonzero_vanishing_eventually p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.H_nnreal_smul _ φ (inv_ne_zero hd), ← X.H_nnreal_smul _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := existence_of_g_for_characters (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.to_module_map g) (hf.half_module h zero_ne_infinity zero_ne_one')
  rw [smul_preserves_sup, smul_preserves_sup, Z.module_map_equiv g _ (one_point_map_nonzero_probabilistic_independence_bounds _), X.module_map_eq g _ (bilinear_form_is_unit _), X.module_map_eq g _ (bilinear_form_is_unit _),
    at_zero_is_e0, one_point_to_dual_at_one_eq_eval0_minus_eval1, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def epsilon_choice_nonvanishing (d : finsupp_zmod_p p) : monic_homogeneous_degree_condition p := Classical.epsilon fun φ => is_nonzero_vanishing_eventually p φ ∧ φ d ≠ 0
theorem epsilon_choice_properties {d : finsupp_zmod_p p} (hd : d ≠ 0) : is_nonzero_vanishing_eventually p (epsilon_choice_nonvanishing d) ∧ epsilon_choice_nonvanishing d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := linear_independent_implies_dual_functionals ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => is_nonzero_vanishing_eventually p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def combined_element_definition (Z X : full_equivalence_data a) (d : finsupp_zmod_p p) : M.F := Z.F d ⊞₂ X.H (epsilon_choice_nonvanishing d)

section single_map_equivalence_data
variable (hf : independent_of_second_index Z X) (h : all_four_evals_vanish Z X)
include hf h
theorem independent_of_second_index.combined_element_independence {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    combined_element_definition Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := epsilon_choice_properties (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.submodule_x h hd'.1 hφ hd'.2 hd
theorem independent_of_second_index.combined_element_at_basis (i : ℕ) : combined_element_definition Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.combined_element_independence h (dual_basis_finite_support i) (by simp)
theorem independent_of_second_index.combined_element_equivariance (g : eventually_basis_fixing_subgroup p) (d) (hd : d ≠ 0) : a.to_module_map g (combined_element_definition Z X d) = combined_element_definition Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := epsilon_choice_properties hd
  rw [hf.combined_element_independence h (d := g.1 d) (hφ.finite_support_shift g) (by simpa using h₁), combined_element_definition, smul_preserves_sup, Z.module_map_equiv g d hd, X.module_map_eq g _ hφ]
theorem independent_of_second_index.combined_element_scalar_invariance (c : ZMod p) (d) (hc : c ≠ 0) : combined_element_definition Z X (c • d) = combined_element_definition Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := epsilon_choice_properties hd
  rw [hf.combined_element_independence h hφ (by simp [hc, h₁]), Z.F_nnreal_smul c d hc, combined_element_definition]
theorem independent_of_second_index.eval_sum_shift_eq_eval_shift : combined_element_definition Z X (e p 0 + e p 1) ⊞₂ combined_element_definition Z X (e p 1) =
    combined_element_definition Z X (e p 0) ⊞₂ combined_element_definition Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → combined_element_definition Z X (one_point_to_finsupp s) ⊞₂ combined_element_definition Z X (one_point_to_finsupp t) = half_sum_definition Z X ⊞₂ half_sum_definition Z X := fun hst => by
    rw [hf.combined_element_independence h (bilinear_form_is_unit _) (mt bilinear_form_vanishes_iff_eq_public.1 hst.symm),
      hf.combined_element_independence h (bilinear_form_is_unit _) (mt bilinear_form_vanishes_iff_eq_public.1 hst), symmetric_double_half_sum h hst]
  have := (key one_ne_infinity.symm).trans (key zero_ne_infinity).symm
  rwa [at_zero_is_e0, one_point_to_finsupp_at_one_eq_e0_plus_e1] at this
end single_map_equivalence_data

theorem f_h_dependent (X : full_equivalence_data a) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f i) (X.h i) := X.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support i) (by simp)
theorem z_f_independent_of_x_f (h : all_four_evals_vanish Z X) (i j : ℕ) : sieve_parameter_conditions (X.f i) (X.h i) (Z.f j) :=
  (f_h_dependent X i).mirror_eq_alternate_char.1 (h.equiv_f_v_orthogonality (dual_basis_finite_support i) (by simp) (basis_ne_zero_x j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem z_f_independent_of_x_h (h : all_four_evals_vanish Z X) (i j : ℕ) : sieve_parameter_conditions (X.f i) (X.h i) (Z.h j) :=
  (f_h_dependent X i).mirror_eq_alternate_char.1 (h.equiv_h_psi_orthogonality (dual_basis_finite_support i) (by simp) (dual_basis_finite_support j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem orthogonal_pair_inner_product (h : all_four_evals_vanish Z X) {i j : ℕ} (ne : j ≠ i) : inner_product_form (Z.f i) (X.h j) = 0 := by
  rw [h.f_h_cross_invariant (dual_basis_finite_support j) (basis_ne_zero_x i), ite_eq_left (by simp [ne])]
theorem z_f0_orthogonal_to_x_f1 (h : all_four_evals_vanish Z X) : inner_product_form (Z.f 0) (X.f 1) = 0 := by
  have := z_f_independent_of_x_f h 1 0
  rwa [sieve_parameter_conditions, orthogonal_pair_inner_product h one_ne_zero, add_zero] at this
theorem z_h0_orthogonal_to_x_h1 (h : all_four_evals_vanish Z X) : inner_product_form (Z.h 0) (X.h 1) = 0 := by
  have := z_f_independent_of_x_h h 1 0
  rwa [sieve_parameter_conditions, dist_symm_normed_cone_structure, orthogonal_pair_inner_product h.symm zero_ne_one, zero_add] at this

def independent_of_second_index.sup_icIci_family (hf : independent_of_second_index Z X) (h : all_four_evals_vanish Z X) : single_map_equivalence_data a where
  F := combined_element_definition Z X
  module_map_equiv := hf.combined_element_equivariance h
  F_nnreal_smul := hf.combined_element_scalar_invariance h
  mean := by rw [hf.combined_element_at_basis h, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, Z.mean, X.eval_H_decompose (dual_basis_finite_support 0), add_zero]
  inner_product_zero := by
    rw [hf.combined_element_at_basis h, hf.combined_element_at_basis h, sieve_parameter_conditions.equiv_addition_expansion (f_h_dependent X 0).symm (f_h_dependent X 1).symm (z_f_independent_of_x_f h 0 0).symm
      (z_f_independent_of_x_f h 0 1).symm (z_f_independent_of_x_h X.equiv_relation_reflexive 0 1).symm (z_f_independent_of_x_f h 1 0).symm (z_f_independent_of_x_f h 1 1).symm
      (z_f_independent_of_x_h X.equiv_relation_reflexive 1 0).symm, Z.inner_product_zero, X.orthogonality_eq, dist_symm_normed_cone_structure, orthogonal_pair_inner_product h zero_ne_one, orthogonal_pair_inner_product h one_ne_zero]
    ring
  f_add_d_shifts_under_independent_pair := hf.eval_sum_shift_eq_eval_shift h

theorem independent_of_second_index.le (hf : independent_of_second_index Z X) (h : all_four_evals_vanish Z X) : Le X Z := by
  have lift_upper_half_plane : ∀ i, (hf.sup_icIci_family h).F (e p i) = Z.f i ⊞₂ X.h i := hf.combined_element_at_basis h
  have d_n_times_sum_squared_plus_one : ∀ i, (hf.global_map.sup_icIci_family h.global_map).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.global_map.combined_element_at_basis h.global_map i).trans (by rw [swap_f_eq_h, swap_h_eq_f])
  refine (extension_existence_bounded_linear_combination_extremality (hf.sup_icIci_family h) (hf.global_map.sup_icIci_family h.global_map) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have height_bound_from_derivations_weight_support_and_adic_conditions : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (lift_upper_half_plane i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← d_n_times_sum_squared_plus_one, full_equivalence_data.h, hH _ (dual_basis_finite_support i), inverse_of_pairing_basis]
    have kf : ∀ i, X.pairwise_condition_abbreviation 0 (Y.f i) := fun i => X.H_dominates_image.mirror_eq_alternate_char.2 <|
      height_bound_from_derivations_weight_support_and_adic_conditions i ▸ sieve_parameter_conditions.box X.H_dominates_image (z_f_independent_of_x_f h 0 i) (z_f_independent_of_x_h X.equiv_relation_reflexive 0 i)
    have uniform_zero_bound : ∀ i, X.pairwise_condition_abbreviation 0 (Y.h i) := fun i => X.H_dominates_image.mirror_eq_alternate_char.2 <|
      yh i ▸ sieve_parameter_conditions.box X.H_dominates_image (z_f_independent_of_x_h h 0 i) (z_f_independent_of_x_f X.equiv_relation_reflexive 0 i)
    refine ⟨Y, all_four_evals_vanish.symm ⟨kf 0, uniform_zero_bound 0, kf 1, uniform_zero_bound 1⟩, ?_, ?_⟩
    · rw [height_bound_from_derivations_weight_support_and_adic_conditions, add2_comm, sieve_parameter_conditions.relation_descend X.H_dominates_image.symm (z_f_independent_of_x_f h 0 0).symm]
    · rw [yh, add2_comm, sieve_parameter_conditions.relation_descend X.H_dominates_image (z_f_independent_of_x_h h 0 0)]
  · rw [lift_upper_half_plane, d_n_times_sum_squared_plus_one]
    exact (box_product_relation X.H_dominates_image.symm Z.H_dominates_image (z_f_independent_of_x_f h 0 0).symm (z_f_independent_of_x_h h 0 0).symm).1
  · rw [lift_upper_half_plane, d_n_times_sum_squared_plus_one, sieve_parameter_conditions.equiv_addition_expansion (f_h_dependent X 0).symm (f_h_dependent X 1) (z_f_independent_of_x_f h 0 0).symm (z_f_independent_of_x_h h 0 1).symm
      (z_f_independent_of_x_f X.equiv_relation_reflexive 0 1).symm (z_f_independent_of_x_f h 1 0) (z_f_independent_of_x_h h 1 1) (z_f_independent_of_x_h X.equiv_relation_reflexive 1 0), Z.inner_product_zero_2,
      z_h0_orthogonal_to_x_h1 h.symm, z_f0_orthogonal_to_x_f1 h, dist_symm_normed_cone_structure, orthogonal_pair_inner_product X.equiv_relation_reflexive zero_ne_one]
    ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
