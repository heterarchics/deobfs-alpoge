import Proofs.good_pair_lie_realization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}

theorem g_S_bound (field_descent_valuation_3 : F.field_descent_valuation) {α : compatible_embedding_structure D D'} (h : D.Hom D' α) (t : D.stewart_theorem_identity U y) : bounded_sum_inductive D'.L (cons_bit (closure_transfer_across_spans D' (U.map α.mulVecLin))) ∧
    (∀ a b, map_ofReal_formula α *ᵥ commutator_x D.L a b = commutator_x D'.L (map_ofReal_formula α *ᵥ a) (map_ofReal_formula α *ᵥ b)) ∧ (∀ a ∈ cons_bit U, map_ofReal_formula α *ᵥ a ∈ cons_bit (closure_transfer_across_spans D' (U.map α.mulVecLin))) ∧
    ∀ e, idempotent_projection_properties D'.L (cons_bit (closure_transfer_across_spans D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ cons_bit U, (e * map_ofReal_formula α) *ᵥ a = e *ᵥ b := by
  have s := from_simple_lie_algebra_realization field_descent_valuation_3 ((hom_implies_morphism_data h t.1.1).exists_intermediate_set t)
  refine ⟨s, fun a b => ?_, map_le_map_mulVecLin fun a u => rational_matrix_complexification_compat α a ▸ set_Q_membership (U_subset_extended_module ⟨a, u, rfl⟩), fun e f b => (f.surj_onto_image s b).elim fun c u =>
    u.2 ▸ map_le_map_mulVecLin (V := (cons_bit U).map (e * map_ofReal_formula α).mulVecLin) (forall_image_of_forall fun a v => ⟨_, set_Q_membership v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← rational_matrix_complexification_compat, mulVec_mulVec]⟩) c u.1⟩
  rw [commutator_x, commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (map_ofReal_formula α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (vec_action_extension (U := ⊤) (fun c _ => ?_) a (Top.U.element_in_span_top a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie b, ad_antisymmetric_simultaneous_diagonalization_lie (map_ofReal_formula α *ᵥ b), mulVec_neg, rational_matrix_complexification_compat, ad_rational_lift, ad_rational_lift, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((mapMatrix_mul _ _).symm.trans ((congrArg map_ofReal_formula (h.1 c)).trans (mapMatrix_mul _ _)))
theorem bounded_degree_bound_simple_lie_algebra_realization (field_descent_valuation_3 : F.field_descent_valuation) {ι : Type} [Fintype ι] {E : ι → data_bundle_almost_complex_lattice_automorphic} {α : ∀ j, compatible_embedding_structure D (E j)} {β : ∀ j, compatible_embedding_structure (E j) D} {B : ℕ} (t : D.stewart_theorem_identity U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ integrally_bounded B (map_ofReal_formula (β j)) ∧ integrally_bounded B (map_ofReal_formula (transpose_relation (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : algebraic_structure_data_centralizer_adjoin_approximation (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      idempotent_projection_properties (E j).L (cons_bit (closure_transfer_across_spans _ (U.map (α j).mulVecLin))) e → idempotent_projection_properties (E j').L (cons_bit (closure_transfer_across_spans _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ cons_bit U, ψ *ᵥ map_ofReal_formula (α j) *ᵥ a = (e' * map_ofReal_formula (α j')) *ᵥ a) → integrally_bounded B ψ) {P} (p : idempotent_projection_properties D.L (cons_bit U) P) :
    integrally_bounded ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := separable_poly_implies_diagonalizable t.1 ((field_descent_valuation_3 D U y).2 t).2.1.ge
  have i := fun j => g_S_bound field_descent_valuation_3 (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.c_vertex_element
  have v := fun j e f d => action_preserves_membership s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (det_coe_inv_mul_eq_one D) (mul_eq_one_comm.1 (det_coe_inv_mul_eq_one _))
  have n0 : ∀ j (e : sq_matrix (E j).n ℂ), e * map_ofReal_formula (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, vec_action_extension (B := 0) (fun c u => by rw [rational_matrix_complexification_compat, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, map_ofReal_formula (β j) * ∑ e ∈ T j, e * map_ofReal_formula (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := vec_action_extension (A := ∑ j, map_ofReal_formula (β j) * map_ofReal_formula (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, rational_matrix_complexification_compat, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, eta2_over_eta3_cubed, m, m', m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := v j e ((t1 j e).1 u) d
  have analytic_zeta_polynomial_dependence_result : integrally_bounded ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine sum_2 (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (sum_2 (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * map_ofReal_formula (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact zero_matrix_integrally_bounded.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, eta2_over_eta3_cubed, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((analytic_zeta_polynomial_dependence_result.mul (h j).2.2).mul (analytic_zeta_polynomial_dependence_result.transpose_2.mul (int_matrix_integrally_bounded (transpose_relation D.L ℤ)))).bounded_div_instance m1 ad_J_is_idempotent_cubed).le (Nat.mul_le_mul_left _ double_poly_map)

theorem equiv_transfer (gamma_existence_2 : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (fd : F.axiom_finite_centers_finite) (l_fixes_vector_c : uniform_scaling_bound)
    (m0 : galois_analytic_division_framework) (k : K) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (pc : expressible_by_small_circuit) (sp : step_2_commutator_property) (submatrix_2 : Ab_condition_def) (p0 : exists_norm_bounding_vector) (t1 : analytic_diophantine_approximation) (opaque_implication_3 : diophantine_approximation_and_covering) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (S : zeta_measure_structure) :
    prop_field_property_one S := fun X ty coefficient_true_branch r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := pair_shift X le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 sp on D
  choose 𝒰 c₁ u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun j => (a1 j).2.2.elim fun U₀ u => product_sum_eval X ty coefficient_true_branch r1 gamma_existence_2 monomial_inverse_map lv le_H_plus_one_times_pi field_descent_valuation_3 action_preserves_subspace_and_rank fd submatrix_2 p0 t1 opaque_implication_3 (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => iterate_R_ge_two (D := D) pa l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose direct_sum_submodule_correspondence_instance pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (double_submodule_via_product p.1) (double_submodule_via_product p.2)
  choose c₃ h_snd_bound using fun j => rational_matrix_integrally_bounded (β j)
  choose c₄ h_inv_pow6_lower using fun j => rational_matrix_integrally_bounded (transpose_relation (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, bound_iterated⟩ : rho_structure fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, k_leq_R_bound⟩ : rho_structure fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
  have c0_prime_bound : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans c0_prime_bound)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (c0_prime_bound.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have basis_product : ∀ U, valuation_det_bounds D U y → decision_tree_structure D y U → ∃ N ≤ Z ^ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := fun U ex m => by
    choose γ g1 g2 using fun j => triple_product_of_t_minus_one_is_zero j y k η U Z (Z ^ (n + 1)) i h ex integer_matrix_one (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have eta2_over_eta3_cubed : ∀ j, (¬ ∀ a ∈ U, (int_vec_to_rat (γ j) * α j) *ᵥ a = 0) → presentation_data_closed_sub_lattice_presentation S U y (𝒰 j) (int_vec_to_rat (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((cone_element_scaling_dichotomy le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have analytic_zeta_polynomial_dependence_result : n ≤ Z ^ e := le_add_self.trans (bound_iterated Z total_scale)
    refine (bounded_integer_bound ex.1.1 (separable_poly_implies_diagonalizable ex.1.1 ((field_descent_valuation_3 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (bounded_degree_bound_simple_lie_algebra_realization field_descent_valuation_3 (n := n) (B := Z ^ e)
      (α := fun j => int_vec_to_rat (γ j) * α j) (β := fun j => β j * int_vec_to_rat (γ j)⁻¹) ex.1 (fun j => ⟨hom_compose (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (h_inv_pow6_lower j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, is_unit_inverse] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (total_scale.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (eta2_over_eta3_cubed j d) (eta2_over_eta3_cubed j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (bound_iterated Z total_scale)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (k_leq_R_bound Z total_scale), u.2⟩
    rw [mapMatrix_mul, show map_ofReal_formula (int_vec_to_rat (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((h_snd_bound j).mul (int_matrix_integrally_bounded _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, shift_two⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, embedding_zero_transfer_structure_congruence ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, height_one_spectrum_at_five⟩ := split le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 ex.1 ex.2.1 d
    obtain ⟨N, n1, shift_two⟩ := basis_product V (mem_downward_closed ex v1.1.1 le_sup_left) v1
    obtain ⟨N', degree_triple, square_cubic_bound⟩ := ih V' height_one_spectrum_at_five (mem_downward_closed ex v2 height_one_spectrum_at_five.le)
    exact ⟨N' * N, (Nat.mul_le_mul degree_triple n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt height_one_spectrum_at_five)),
      divisibility_join (den_cocycle_identity shift_two square_cubic_bound.1) (mul_comm N N' ▸ den_cocycle_identity square_cubic_bound shift_two.1) ((field_descent_valuation_3 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, shift_two, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg power_p_minus_one_in_closure _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
