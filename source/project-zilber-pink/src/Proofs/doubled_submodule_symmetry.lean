import Proofs.lie_algebra_embedding_nilpotent
import Proofs.automorphic_transfer_sets
import Proofs.group_action_composition
import Proofs.monomial_subfield_independence

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure theta_series_lie_algebra.LT.block_matrix_bilinear augmented_filter_structure
open matrix_quadratic_form_bounds (matrix_over triplet_structure)
open theta_series_lie_algebra (combine_integrals extended_siegel_domain pair_well_formed extend_scalars_submodule_theta_series_lie_algebra corner_pair)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r}

def double_submodule_via_product (𝔲 : theta_series_lie_algebra.Sub r) : theta_series_lie_algebra.Sub (r + r) := (𝔲.prod 𝔲).map (make_tuple ℚ finSumFinEquiv).toLinearMap
theorem symmetry_preserved_under_double (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ double_submodule_via_product 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (witt_trunc_lift _ u) transpose_zero (witt_trunc_lift _ v)).submatrix _
theorem mem_double_iff_pair_decomposition {S : triplet_structure (r + r)} : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (double_submodule_via_product 𝔲) ↔ ∃ P ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, ∃ Q ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, S = make_tuple ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲).prod (extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲)).map (make_tuple ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (symplectic_pairing_map_ring_hom S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact theta_series_lie_algebra.analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions.2 fun f => ⟨(_, _), ⟨theta_series_lie_algebra.analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions.1 u f, theta_series_lie_algebra.analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions.1 v f⟩, (symplectic_pairing_map_ring_hom (P, Q) _ f.map_zero).symm⟩⟩
theorem pairing_additive_in_second_arg_integrality_embedding_bounded (P Q : triplet_structure r) : corner_pair (g + g) (make_tuple ℂ finSumFinEquiv (P, Q)) = combine_integrals (corner_pair g P) (corner_pair g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (theta_series_lie_algebra.box_add_rearrangement g r g r).surjective a
  obtain ⟨b, rfl⟩ := (theta_series_lie_algebra.box_add_rearrangement g r g r).surjective b
  rw [combine_integrals, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, sum_inl_castAdd_eq_castAdd_castAdd, sum_inl_natAdd_eq_natAdd_castAdd, sum_inr_castAdd_eq_castAdd_natAdd, sum_inr_natAdd_eq_natAdd_natAdd, corner_pair, bilinear_map_equality, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) {T T' : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r)
include l witt_trunc_lift h
theorem mem_span_double_iff_pair (h' : T' ∈ extended_siegel_domain g r) {Y} : Y ∈ theta_series_lie_algebra.shifted_set (pair_well_formed (g + g) (double_submodule_via_product 𝔲)) (combine_integrals T T') ↔
    ∃ Z ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T, ∃ Z' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T', Y = combine_integrals Z Z' := by
  rw [theta_series_lie_algebra.C.orbit_under_symmetric_subspace l (symmetry_preserved_under_double witt_trunc_lift) ((mem_set_block_diag_iff _ _).2 ⟨h, h'⟩), theta_series_lie_algebra.C.orbit_under_symmetric_subspace l witt_trunc_lift h, theta_series_lie_algebra.C.orbit_under_symmetric_subspace l witt_trunc_lift h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := mem_double_iff_pair_decomposition.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [pairing_additive_in_second_arg_integrality_embedding_bounded, additive_block_matrix_bilinear]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, mem_double_iff_pair_decomposition.2 ⟨P, u, Q, v, rfl⟩, by rw [pairing_additive_in_second_arg_integrality_embedding_bounded, additive_block_matrix_bilinear]⟩
theorem le_of_span_inclusion {𝔨 : matrix_quadratic_form_bounds.Lie (g + r)} (s : theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T ⊆ theta_series_lie_algebra.shifted_set 𝔨 T) : pair_well_formed g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((theta_series_lie_algebra.C.orbit_under_symmetric_subspace l witt_trunc_lift h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.orbit_decomposition_axioms_2 g r).1 T h
  obtain ⟨-, c1, c2, abs_le_one_cases, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 (theta_series_lie_algebra.delta_i T) h.2 (theta_series_lie_algebra.abs_ev T) _ (b.add ((witt_trunc_lift S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 abs_le_one_cases
  have e : theta_series_lie_algebra.to_onnf_abbrev (T + corner_pair g (S.map Rat.cast)) = theta_series_lie_algebra.to_onnf_abbrev T + (2 * I) • theta_series_lie_algebra.toC (theta_series_lie_algebra.submodule_of_sub 0 0 0 S) := by
    rw [(l.complex_conjugation_axioms_2 g r _ m).2.2.1, (l.complex_conjugation_axioms_2 g r _ h).2.2.1, c1, c2, abs_le_one_cases, show theta_series_lie_algebra.toC _ = _ from theta_series_lie_algebra.galois_descent_framework.map_ring_hom_special_eigenspace_transform_2 (Rat.castHom ℂ) _ _ _ _,
      ((l.seminorm_axioms_2 g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev pair_element (p z : B.P r) : B₂.P (r + r) := (combine_integrals p.1 z.1, probability_x e p.2 z.2)
variable {e} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (perm_cond_apply : is_product_embedding e) {p z : B.P r} {l : B₂.L (r + r)}
include perm_cond_apply
theorem pair_element_in_X_iff : pair_element e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (mem_set_block_diag_iff _ _) (perm_cond_apply.2.1 _ _)).trans and_and_and_comm
theorem pair_in_X_implies_components_in_X (h : good_sequence_properties l (pair_element e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (pair_element_in_X_iff perm_cond_apply).1 ⟨h.1.1, (maps_into_E_X B₂ h.1.1).1 h.2.1⟩
include a
theorem exists_equiv_pair_condition {E₂ : data_bundle_almost_complex_lattice_automorphic} {e₂} (p₂ : is_product_embedding (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, good_sequence_properties l (pair_element e p z) ↔ paired_relation_structure B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := def_family_of_subgroups.good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨b₂, -, m₂⟩ := def_family_of_subgroups.good_config_implies_basis B₂.pi_single_one_degree_bound
  obtain ⟨Λ, h⟩ := lifting_exists perm_cond_apply p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, double_poly_map⟩ := (mem_set_block_diag_iff _ _).1 u.1
  refine and_congr ((maps_into_E_X B₂ u.1).trans ((perm_cond_apply.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (maps_into_E_X B m1) (maps_into_E_X B double_poly_map))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.commutator_x]; exact s _ c _ d)) ?_)
  rw [h.shifted_value a.l m1 double_poly_map, ← int_cast_q_to_r_commutes]
  exact span_rational_comap_iff.symm
theorem exists_compatible_derivatives (lv : F.theta_abelian_variety_heights) (m : p ∈ B.X r) {γ} (u : theta_series_lie_algebra.fixes_low_vectors γ) {δ} (v : δ ∈ B.D.tag_of 3) :
    ∃ γ', theta_series_lie_algebra.fixes_low_vectors γ' ∧ ∃ δ' ∈ B₂.D.tag_of 3, ∀ w ∈ B.X r, pair_element e p (map_submodule_by_linear γ δ w) = map_submodule_by_linear γ' δ' (pair_element e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.pair_product_compat g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (mem_special_subset_iff_pair perm_cond_apply lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (combine_integrals · _) (theta_series_lie_algebra.gl_rep_one _))).symm
  · exact ((action_pair_decompose 1 δ p.2 w.2).trans (congrArg (vec_concat e · (multiplicative_action_instance δ w.2)) (bounded_lattice_approximation.gl_rep_one p.2))).symm
variable (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm)
include y witt_trunc_lift
omit perm_cond_apply y in
theorem h_pair_preserves_relation {𝔥} (u : pair_well_formed (g + g) (double_submodule_via_product 𝔲) ≤ 𝔥) (T T' : triplet_structure (g + r)) (h : theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals T T')) :
    ∀ Z ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T, ∀ Z' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T', theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals Z Z') := fun Z c Z' d => h.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset u _
  ((mem_span_double_iff_pair a.l witt_trunc_lift ((mem_set_block_diag_iff _ _).1 h.1).1 ((mem_set_block_diag_iff _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem box_sum_over_finite_set (h : good_sequence_properties l (pair_element e p z)) (u : pair_well_formed (g + g) (double_submodule_via_product 𝔲) ≤ l.1) : ∃ k, compatible_tau_lie k z ∧ pair_well_formed g 𝔲 ≤ k.1 ∧ shifted_set k z = {w | good_sequence_properties l (pair_element e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := exists_equiv_pair_condition a perm_cond_apply p₂ h.2.2.1
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse, -⟩ := (a.l.pair_product_compat g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := ((q p z).1 h).2
  obtain ⟨m1, double_poly_map⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ real_span_lie (G.comap (matrix_sum_linear_map ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ vec_concat e₂ 0 w ∈ real_span_lie G := fun w =>
    toR_mem_span_toR.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ vec_concat e₂ 0 w = vec_concat e₂ 0 (φ ∘ w) from (sum_embedding_map_commutes 0 w φ).trans (congrArg (vec_concat e₂ · _) (funext fun _ => φ.map_zero))]; rfl) toR_mem_span_toR.symm)
  refine ⟨(𝔨, G.comap (matrix_sum_linear_map ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨matrix_right_inverse, double_poly_map, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    le_of_span_inclusion a.l witt_trunc_lift matrix_right_inverse.1 fun T t => matrix_left_inverse.ge (h_pair_preserves_relation a witt_trunc_lift u _ _ h.1 _ (theta_series_lie_algebra.y_in _ (pair_in_X_implies_components_in_X perm_cond_apply h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (matrix_left_inverse ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (vec_concat e₂ 0 v) i (vec_concat e₂ 0 w) j
    rwa [product_adjoint_mul_compat p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (vec_concat e₂ _ _) *ᵥ vec_concat e₂ 0 _ ∈ real_span_lie G := sub_implies_lie_sub t2 (vec_concat e₂ _ _) sum_bounded_by_next_growth _ ((c _).1 (coe_mem_real_span j))
    rwa [product_adjoint_mul_compat p₂, mulVec_zero] at this
  · rw [show vec_concat e₂ 0 (B.shifted_value w - B.shifted_value z) = vec_concat e₂ (B.shifted_value p) (B.shifted_value w) - vec_concat e₂ (B.shifted_value p) (B.shifted_value z) by rw [sum_embedding_sub, sub_self]]
    exact (real_span_lie G).sub_mem_iff_left sum_bounded_by_next_growth
theorem membership_iff_exists_line_segment (iterated_power_tower_bounded_height_finiteness : polynomial_step_bound) {S} : is_special_set_automorphic_transfer_framework M 𝔲 p S ↔ ∃ l z, good_sequence_properties l (pair_element e p z) ∧ pair_well_formed (g + g) (double_submodule_via_product 𝔲) ≤ l.1 ∧ S = jet_universe_contains_special_set M {w | good_sequence_properties l (pair_element e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, iterated_power_tower_bounded_height_finiteness⟩ := iterated_power_tower_bounded_height_finiteness g r B B B₂ e E₂ e₂ perm_cond_apply p₂
    obtain ⟨U, -, iterated_power_tower_bounded_height_finiteness⟩ := iterated_power_tower_bounded_height_finiteness G
    refine ⟨(𝔥, U), z, (iterated_power_tower_bounded_height_finiteness _ _ _).2 t, le_of_span_inclusion a.l (symmetry_preserved_under_double witt_trunc_lift) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (iterated_power_tower_bounded_height_finiteness _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (mem_span_double_iff_pair a.l witt_trunc_lift ((mem_set_block_diag_iff _ _).1 t.1.1).1 ((mem_set_block_diag_iff _ _).1 t.1.1).2).1 c
    exact t.1.kernel_membership_iff_stability.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := exists_equiv_pair_condition a perm_cond_apply p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, element_in_closure h⟩, h_pair_preserves_relation a witt_trunc_lift u, congrArg _ (Set.ext (q p))⟩
end automorphic_transfer_framework.T
