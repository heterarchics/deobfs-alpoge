import Proofs.integrally_bounded_matrices
import Proofs.dense_orbit_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Top (good_subspace_with_prime_rank)
open matrix_determinant_diophantine_approximation (map_ofReal_formula exists_good_decomposition_basis_existence_decomposition)
variable {S : zeta_measure_structure} {D D' D'' : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}

variable (S U y) in
def presentation_data_closed_sub_lattice_presentation (𝒰 : Set (nat_le_mul_class D'.n)) (α : compatible_embedding_structure D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ real_span_lie W, ∃ k t,
  (S.C D').monotone_predicate_le k x ∧ (S.C D').bounded_growth_embeddings k x B ∧ finrank ℚ k ≤ B ∧ height_growth_structure D' x (U.map α.mulVecLin) t B ∧ is_morphism_data D D' U α y x
theorem product_sum_eval (X : Ext S) (ty : eigenspace_decomposition_condition) (coefficient_true_branch : real_field_extension_bound S) (r1 : bad_reduction_condition S) (gamma_existence_2 : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation)
    (action_preserves_subspace_and_rank : F.axiom_equivariance) (fd : F.axiom_finite_centers_finite) (submatrix_2 : Ab_condition_def) (p0 : exists_norm_bounding_vector) (t1 : analytic_diophantine_approximation) (opaque_implication_3 : diophantine_approximation_and_covering) {α : compatible_embedding_structure D D'} {U₀} (h : D.Hom D' α) (s : good_subspace_with_prime_rank D' U₀)
    (cr : exists_good_decomposition_basis_existence_decomposition D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (nat_le_mul_class D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, good_subspace_with_prime_rank D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → valuation_det_bounds D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.tag_of 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → presentation_data_closed_sub_lattice_presentation S U y 𝒰 (int_vec_to_rat γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.good_sequence_properties U₀ (map_to_real_x α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, toR_mem_span_toR.2 fun φ => qlinear_map_matrix_vecMul_commute φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (le_H_plus_one_times_pi _ _ _ (strong_implies_weak_condition (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, gamma_existence_2⟩ := gamma_existence_2 D'
  have fin : {W | good_subspace_with_prime_rank D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.valuation_divisibility_property_bounded_integer_matrix_constructions U N₀ ∧ ∃ y, D'.approximable_by_witness P c₀ y ∧ D'.compatible_tau_lie U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.ite_choice.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := equiv_extension_preserves_injectivity fin fun W u => r1 D' W u.1
  obtain ⟨c₃, sum_of_coefficients⟩ := equiv_extension_preserves_injectivity PP.finite_toSet fun P _ => main_approximation_theorem_simple_lie_algebra_realization monomial_inverse_map le_H_plus_one_times_pi field_descent_valuation_3 submatrix_2 p0 t1 D' P c0
  obtain ⟨c₄, coefficient_true_branch⟩ := coefficient_true_branch D' cr
  obtain ⟨e₁, bound_iterated⟩ : rho_structure fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, k_leq_R_bound⟩ : rho_structure fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B i_two_ge_one h1 ex z b => ?_⟩
  have eta_pos := h1.1
  have integer_matrix_one : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace bound_iterated := bound_iterated Z (by omega)
  replace k_leq_R_bound := (k_leq_R_bound Z (by omega)).trans b
  beta_reduce at bound_iterated k_leq_R_bound
  obtain ⟨k₁, -, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := hm y k η i_two_ge_one h1
  replace matrix_right_inverse := matrix_right_inverse.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans integer_matrix_one))
  obtain ⟨γ, g1, P, g2, eta2_over_eta3_cubed⟩ := gamma_existence_2 _ matrix_left_inverse.1
  refine ⟨γ, g1, fun i => ?_⟩
  have property_N := (((lv D' 3).1 γ).1 g1).1
  have h' := hom_compose h ((lv D' 3).2 γ property_N).2.2
  have i' : ∀ a ∈ U, (int_vec_to_rat γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← is_unit_inverse γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := hom_implies_morphism_data (U := U) h' i_two_ge_one.1
  have e' := w.energy_minus_max_def ex i' ((Submodule.map_mono ex.2.1).trans (hom_map_mul_vec_le h' i_two_ge_one.1))
  rw [show map_to_real_x (int_vec_to_rat γ * α) *ᵥ y = multiplicative_action_instance γ (W.integrality_conditions_main α y) by rw [rat_det_mul, ← mulVec_mulVec, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]; rfl] at w e'
  have o := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank property_N (strong_implies_weak_condition (a0 y i_two_ge_one.1))).1
  have m := bounded_lattice_approximation.span_membership_under_map (γ := γ) (a0 y i_two_ge_one.1).2.2
  have u := And.intro (diagonal_matrix_map property_N s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.valuation_divisibility_property_bounded_integer_matrix_constructions U N₀ ∧ ∃ y, D'.approximable_by_witness P c₀ y ∧ D'.compatible_tau_lie U y}) g2
    ⟨bounded_lattice_approximation.map_preserves_dependence property_N n0, _, eta2_over_eta3_cubed, o⟩)
  replace unit_shift_lemma := relation_preserved_under_gamma_simple_lie_algebra_realization g1 matrix_left_inverse.1 eta2_over_eta3_cubed.1 (abs_le_mul_height_one (η' := (Z ^ c₁ : ℕ)) unit_shift_lemma le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace matrix_left_inverse := (opaque_implication_3 D' _ k₁ _ matrix_left_inverse).1 γ g1
  obtain ⟨c', q_bracket_bound, pm_identity⟩ := r1 _ u
  obtain ⟨N, n1, shift_two⟩ := pm_identity _ m k₁ _ _ matrix_left_inverse unit_shift_lemma e'
  replace shift_two : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast shift_two).trans
    ((pow_le_pow (by omega) (by omega) q_bracket_bound).trans ((le_self_add.trans le_self_add).trans bound_iterated))
  obtain ⟨c'', ev_negation_identity, four_arg_typed_product⟩ := sum_of_coefficients P g2
  obtain ⟨t, x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ := four_arg_typed_product _ (U.map (int_vec_to_rat γ * α).mulVecLin) _ (Z ^ e₁) (by omega) eta2_over_eta3_cubed m u.1.1 (forall_image_of_forall fun a _ =>
    ⟨_, l a, mulVec_mulVec a (int_vec_to_rat γ) α⟩) e' ⟨N, shift_two, n1⟩ ⟨N₀, by omega, bounded_lattice_approximation.map_preserves_dependence property_N n0⟩
  have field_extension_rational_function_closure := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) ev_negation_identity
  obtain ⟨k', -, delta_x_expansion_sum, delta_eq_difference, h_main_implication, -⟩ := coefficient_true_branch _ k₁ _ _ t x _ matrix_left_inverse unit_shift_lemma (preserved_by_extension_simple_lie_algebra_realization_3 e'.1) (den_cocycle_identity n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (orthogonality_in_dual_space.symm ▸ x1) (orthogonality_in_dual_space.symm ▸ n0_times_c0_cubed_bound.linear_form_in_ideal.1) (delta_le_v0_times_two_pow_T.trans (Int.ofNat_le.2 (field_extension_rational_function_closure.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have pointwise_has_witness : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) shift_two
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans k_leq_R_bound)
  have h_mono_bound_4 := field_extension_rational_function_closure.trans (le_add_self.trans k_leq_R_bound)
  exact ⟨i', _, u, x, c0_prime_bound, k', t, delta_eq_difference, abs_le_mul_height_one h_main_implication le_rfl pointwise_has_witness, Nat.cast_le.1 (delta_x_expansion_sum.trans pointwise_has_witness), ⟨⟨n0_times_c0_cubed_bound.energy_minus_max_def.1, n0_times_c0_cubed_bound.energy_minus_max_def.2.imp fun _ v =>
    ⟨v.1.trans h_mono_bound_4, v.2⟩⟩, n0_times_c0_cubed_bound.linear_form_in_ideal.1, fun j => (n0_times_c0_cubed_bound.linear_form_in_ideal.2.1 j).trans (Int.ofNat_le.2 h_mono_bound_4), n0_times_c0_cubed_bound.linear_form_in_ideal.2.2⟩,
    Matrix.one_mul (int_vec_to_rat γ * α) ▸ w.comp (identity_morphism_data x1) fun a v => ⟨a, v, rfl⟩⟩
theorem iterate_R_ge_two (pa : proportional_to_algebraic S) (l_fixes_vector_c : uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (m0 : galois_analytic_division_framework) (k : K) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (pc : expressible_by_small_circuit) {𝒰 𝒰'} (cr : exists_good_decomposition_basis_existence_decomposition D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, good_subspace_with_prime_rank D' W) (s' : ∀ W ∈ 𝒰', good_subspace_with_prime_rank D'' W) : ∃ c : ℕ, ∀ U y (α : compatible_embedding_structure D D')
      (α' : compatible_embedding_structure D D'') B e e' (ψ : algebraic_structure_data_centralizer_adjoin_approximation D''.n D'.n ℂ), 2 ≤ B → D.compatible_tau_lie U y → presentation_data_closed_sub_lattice_presentation S U y 𝒰 α B → presentation_data_closed_sub_lattice_presentation S U y 𝒰' α' B →
      idempotent_projection_properties D'.L (cons_bit (closure_transfer_across_spans D' (U.map α.mulVecLin))) e → idempotent_projection_properties D''.L (cons_bit (closure_transfer_across_spans D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ cons_bit U, ψ *ᵥ map_ofReal_formula α *ᵥ a = (e' * map_ofReal_formula α') *ᵥ a) → integrally_bounded (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := equiv_extension_preserves_injectivity (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩
    ⟨i', W', w', x', m', k₂, _, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := ackermann_bound_by_A.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have D4_vec_mul_injective := d2.comp le_two_pow_T (forall_image_of_forall fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := bound_iterated.2.1
  obtain ⟨N, ⟨n1, j, shift_two⟩, degree_triple⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (condition_k_monotone_in_k a1 le_sup_left inferInstance)
    (abs_le_mul_height_one a2 le_sup_left le_rfl) (condition_k_monotone_in_k bound_iterated le_sup_right inferInstance) (abs_le_mul_height_one k_leq_R_bound le_sup_right le_rfl) a_le_t_minus_invR_times_J_with_Q block_matrix_assembly.energy_minus_max_def.1 block_matrix_assembly.energy_minus_max_def.2
    ⟨⟨eigenvalue_equiv_extended_module.2 h, eigenvalue_equiv_extended_module.2 h'⟩, ⟨le_antisymm (forall_image_of_forall (forall_image_of_forall fun a u => ⟨a, u, (d3 a u).symm⟩)) (forall_image_of_forall fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨forall_image_of_forall (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (D4_vec_mul_injective.2 a u).1⟩⟩, p1, fun a u => (vec_action_extension (B := e' * map_ofReal_formula (α' * β))
          (forall_image_of_forall fun a u => by rw [← mulVec_mulVec, rational_matrix_complexification_compat, d3 a u, mulVecLin_apply, ← rational_matrix_complexification_compat, ← rational_matrix_complexification_compat, p2 _ (set_Q_membership u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => morphism_data_transfer_bracket l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose direct_sum_submodule_correspondence_instance pc ⟨a_le_t_minus_invR_times_J_with_Q.energy_minus_max_def.1.1, D4_vec_mul_injective⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 card_le_two_pow_T)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast degree_triple).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using shift_two i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem cone_element_scaling_dichotomy (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (sp : step_2_commutator_property) {α : compatible_embedding_structure D D'} (h : D.Hom D' α) (m : decision_tree_structure D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.special_element_embedding.invariant_subspace_under_lie_action le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((hom_implies_morphism_data h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem pair_shift (X : Ext S) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (sp : step_2_commutator_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → data_bundle_almost_complex_lattice_automorphic) (α : ∀ j, compatible_embedding_structure D (E j)) (β : ∀ j, compatible_embedding_structure (E j) D), (∀ j, D.Hom (E j) (α j) ∧ exists_good_decomposition_basis_existence_decomposition (E j) ∧ ∃ U₀, good_subspace_with_prime_rank (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, valuation_det_bounds D U y → decision_tree_structure D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.ite_choice.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 g_inverse_lipschitz using fun j : {j // ¬ p j} => X.ite_choice.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (g_inverse_lipschitz ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => vec_2 (E j).n ℚ) j)), fun j => ⟨hom_compose (d1 j).2.2.1 ⟨(g_inverse_lipschitz j).2.2.1, (g_inverse_lipschitz j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex basis_product a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (cone_element_scaling_dichotomy le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 sp (d1 j).2.2.1 basis_product).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := hom_implies_morphism_data (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (char_of.1 ex).2.2 U le_rfl basis_product.1.2 ex.1 (w.signed_sup_helper (U' := ⊤) i (fun _ _ => trivial) (top_morphism_data_lie_rep on c w.1))

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
