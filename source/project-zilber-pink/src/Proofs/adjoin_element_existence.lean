import Proofs.homomorphism_surjectivity_growth
import Proofs.weight_space_subalgebra
import Proofs.lie_algebra_spectrum_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence IsUltrametricDist Filter Topology
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
open frobenius_lift_framework (is_clearable_by_scaling)
open Algebra (adjoin)
section
variable {l : ℕ} [Fact l.Prime] {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D₀ D} {C : D₀.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D₀.n ℝ} {g : sq_matrix D₀.n ℚ_[l]}
theorem element_in_adjoin_subalgebra (theta_log_map : p_adic_log_spectrum_bound) (n : ∀ u, rep_pair_admissibility C k y u → congruent_mod_n (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ good_p_adic_elements l C k y) :
    ∃ a, auxiliary_structure_hypotheses_transcendence_flatness_framework D₀.L g a ∧ g ∈ adjoin ℚ_[l] {ad D₀.L ℚ_[l] a} :=
  let ⟨⟨a, p⟩, q⟩ := theta_log_map _ D₀.L l g ⟨_, D₀.mem⟩ (g_is_admissible m)
  ⟨a, p, (q a p).2.2 (norm_bound_implies_convergence (j := 0) (norm_bound_by_l_power_j (fun u v => ⟨_, one_le_pow_2 2, dvd_rfl, n u v⟩) m))⟩
theorem exists_extension_in_meet_of_graded (x : transfer_data_e7_padic_matrix_and_dense_action ι) {u : gl_n_over_l D₀.n l} (a : u ∈ units_subgroup l D₀.L ⊓ bounded_at_level l D₀.L) : ∃ u' ∈ units_subgroup l D.L ⊓ bounded_at_level l D.L, u'.1 = x.ex _ u.1 :=
  let ⟨u', p, q⟩ := integral_unit_subgroup_surj (x.ex_preserves_padic a.2.2 (integral_unit_subgroup_iff.1 a.1))
  ⟨u', ⟨p, p.1, q ▸ x.ex_in_integral_set a.2.2⟩, q⟩
theorem exists_element_matching_g (a : unitary_condition D₀.L g) (b : linear_constraints D₀ g) : ∃ u ∈ units_subgroup l D₀.L ⊓ bounded_at_level l D₀.L, u.1 = g :=
  let ⟨u, p, q⟩ := integral_unit_subgroup_surj a
  ⟨u, ⟨p, p.1, q ▸ centralizer_iff_padic_condition.1 b⟩, q⟩
theorem commute_ex_scalar (theta_log_map : p_adic_log_spectrum_bound) (t1 : ring_homomorphism_properties) (x : transfer_data_e7_padic_matrix_and_dense_action ι) {𝔱} (a : D₀.good_sequence_properties 𝔱 y) (c : D₀.exists_commute 𝔱 = 𝔱) {t : sq_matrix D.n ℚ} (h : parabolic_automorphism_structure D.L t)
    (f : ∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) (n : ∀ u, rep_pair_admissibility C k y u → congruent_mod_n (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ good_p_adic_elements l C k y) :
    Commute (x.ex _ g) (theta_linear_map t) := by
  obtain ⟨b, p, q⟩ := element_in_adjoin_subalgebra theta_log_map n m
  have u := annihilated_vector_in_span_of_ad_images (U := 𝔱) (y := b) fun s v => LT.A.K.ad_orthogonal_symmetric (ad_annihilates_fixed_vector p (g_fixes_on_U t1 m (fixed_point_implies_relation_simple_lie_algebra_realization c a.2.2) v))
  rw [c] at u
  have e : theta_linear_map t *ᵥ map_int_poly_to_rat ℚ_[l] ι *ᵥ b = map_int_poly_to_rat ℚ_[l] ι *ᵥ b := (Submodule.span_le (p := LinearMap.eqLocus ((map_int_poly_to_rat ℚ_[l] t).mulVecLin ∘ₗ
    (map_int_poly_to_rat ℚ_[l] ι).mulVecLin) (map_int_poly_to_rat ℚ_[l] ι).mulVecLin)).2 (Set.image_subset_iff.2 fun s v => show map_int_poly_to_rat ℚ_[l] t *ᵥ map_int_poly_to_rat ℚ_[l] ι *ᵥ p_adic_val _ s = map_int_poly_to_rat ℚ_[l] ι *ᵥ p_adic_val _ s by
      rw [matrix_rat_cast_vec_mul, matrix_rat_cast_vec_mul, f s v]) u
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (x.ex_maps_adjoin_to_adjoin q) ((matrix_set_preserved_under_ring_hom (Rat.castHom ℚ_[l]) h _).trans
    (congrArg (ad D.L _ · * _) e))).symm
theorem le_factorial {n : ℕ} {L : structure_alt_jac n} {γ w g g₀ W : gl_n_over_l n l} {r : ℝ} (a : g ∈ units_subgroup l L) (b : g₀ ∈ units_subgroup l L) (c : w ∈ units_subgroup l L) (d : W ∈ units_subgroup l L)
    (p : ‖g.1 * γ.1 - g₀.1‖ ≤ r) (q : ‖W.1 - w.1‖ ≤ r) : ‖(γ * w * (g⁻¹ * W * (w⁻¹ * (g₀ * w)))⁻¹).1 - 1‖ ≤ r := by
  have k := inv_mem (mul_mem (mul_mem (inv_mem a) d) (mul_mem (inv_mem c) (mul_mem b c)))
  have e : (γ * w).1 - (g⁻¹ * W * (w⁻¹ * (g₀ * w))).1 = g⁻¹.1 * ((g.1 * γ.1 - g₀.1) * w.1 - (W.1 - w.1) * (w⁻¹ * (g₀ * w)).1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    abel
  rw [Units.val_mul, ← (g⁻¹ * W * (w⁻¹ * (g₀ * w))).mul_inv, ← sub_mul, e]
  refine (fiber_norm_scaling k.2.1 _).trans ((coordinate_cell a.2.2 _).trans (three_way_shifted_sum (b := 0) ?_ ?_))
  · rw [sub_zero]; exact (fiber_norm_scaling c.2.1 _).trans p
  · rw [zero_sub, norm_neg]; exact (fiber_norm_scaling (mul_mem (inv_mem c) (mul_mem b c)).2.1 _).trans q
end

set_option maxHeartbeats 1000000 in
theorem property_holds_under_many_hypotheses (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (sp : step_2_commutator_property) (triple_y_one_one_y_inv : homomorphism_compatibility) (t1 : ring_homomorphism_properties) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (opaque_implication_3 : diophantine_approximation_and_covering) (m0 : galois_analytic_division_framework)
    (property_B_monotone_in_R : E.nilpotent_exp_approximation) (ul : commutativity_condition) (is_rat_of : spectral_gap_inequality) (finsupp_of_tuple : property_with_bound) (theta_log_map : p_adic_log_spectrum_bound) (product_at_index_definition : invariant_element_integral_closure) (ad_orthogonality : weight_decomposition_proximity.orbit_covering_bound) {S : zeta_measure_structure} (w_of_WEx_identity : matrix_determinant_diophantine_approximation.parametric_transfer_property S) (hm : homomorphism_degree_bound S) :
    inductive_step_construction S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st D ι ε t W' 𝔥 𝔰 h Z M choice_b_le_T _ ad_J_is_idempotent_cubed map_ofReal_formula weight_div_mul_left
  classical
  obtain ⟨⟨submatrix_2, ⟨Y, quarter_min⟩, pl, scaled_sum_in_span⟩, ⟨ht, main_composite_vanishing_transfer, lt, amf_construction, h_pi_factor_eq, lw', semiconj_submodule⟩, ⟨⟨ε', conditional_index, option_elim_extend, conditional_index_2⟩, conditional_index_3, h_main_transfer⟩, paired_weight_bracket_h_e_op_o, fs, integer_matrix_one, -, power_p_minus_one_in_closure, drop_prefix_x⟩ := choice_b_le_T
  obtain ⟨block_embed⟩ := existence_of_transfer_data quarter_min scaled_sum_in_span
  have hι : D₀.Hom D ι := ⟨quarter_min.2.2.1, quarter_min.2.2.2.1⟩
  obtain ⟨W, kw, rfl⟩ := exists_element_matching_g (construction_yields_lie_element st) (construction_yields poly_size_bound st)
  obtain ⟨W', -, rfl⟩ := integral_unit_subgroup_surj h_pi_factor_eq
  have h_finset_exists : block_embed.ex _ W.1 = W'.1 := block_embed.ex_eq_ad_exp kw.2.2 (centralizer_iff_padic_condition.1 lw') semiconj_submodule
  obtain ⟨t, rfl⟩ := main_composite_vanishing_transfer.isUnit
  rw [show W'.1 * theta_linear_map t.1 * W'.1⁻¹ = (W' * weight_decomposition_proximity.shifted_finsupp_construction l t * W'⁻¹).1 by rw [← coe_units_inv]; rfl] at conditional_index_3 h_main_transfer fs
  have finite_tiling_existence : t ∈ weight_decomposition_proximity.Q D := set_Q_membership ht (centralizer_iff_commute_with_W.2 fun ω u => Matrix.map_injective (Rat.cast_injective (α := ℚ_[l]))
    ((matrix_map_rat_cast_mul _ _).trans ((lt ω u).trans (matrix_map_rat_cast_mul _ _).symm)))
  have hw : W' ∈ bounded_at_level l D.L := ⟨h_pi_factor_eq.1.2, centralizer_iff_padic_condition.1 lw'⟩
  have hT := mul_mem (mul_mem hw (Q_element_mapping finite_tiling_existence)) (inv_mem hw)
  have h_lift_algebra : IsOfFinOrder (W' * weight_decomposition_proximity.shifted_finsupp_construction l t * W'⁻¹).1 := by
    obtain ⟨N, triangular_action_conditions, e⟩ := isOfFinOrder_iff_pow_eq_one.1 main_composite_vanishing_transfer
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, triangular_action_conditions, ?_⟩
    rw [← Units.val_pow_eq_pow_val, conj_pow, ← map_pow, show t ^ N = 1 from Units.ext e, map_one, mul_one, mul_inv_cancel, Units.val_one]
  have t0 : t ≠ 1 := fun z => h_main_transfer.elim fun a u => u (by simp [z])
  obtain ⟨d, dt⟩ : ∃ d, is_clearable_by_scaling d t.1 := let ⟨d, A, B, p, q⟩ := exists_common_denominator_for_two_matrices t.1 t.1⁻¹
    ⟨d, p, ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero, A, B, q⟩
  obtain ⟨alg_independent_y, fintype_index, embed_single_coord, matrix_entry_bound_conjTranspose⟩ := st.pt
  obtain ⟨k₁, matrix_right_inverse, i_two_ge_one, n1⟩ := product_at_index_definition D₀ _ k y _ alg_independent_y (one_le_pow_2 (l := l) 2)
  obtain ⟨k₂, matrix_left_inverse, inv_gamma_mul_eq_one, shift_two⟩ := product_at_index_definition D₀ _ k₁ x _ (condition_k_monotone_in_k fintype_index matrix_right_inverse i_two_ge_one.2.1) (one_le_pow_2 (l := l) 2)
  obtain ⟨η, hη⟩ := condition_k_implies_exists_eta (condition_k_monotone_in_k i_two_ge_one matrix_left_inverse inv_gamma_mul_eq_one.2.1)
  obtain ⟨k', unit_shift_lemma, -, iterate_three_eq_compose, -⟩ := (hm D₀ D ι hι).choose_spec y k₂ η (condition_k_monotone_in_k i_two_ge_one matrix_left_inverse inv_gamma_mul_eq_one.2.1) hη
  have ceil_t_pow := matrix_right_inverse.trans (matrix_left_inverse.trans unit_shift_lemma)
  refine ⟨k', ceil_t_pow, iterate_three_eq_compose, fun c X₀ => ?_⟩
  have implies_E := adic_norm_subgroup_structure.implies_E sp submatrix_2
  have order_preserved := (Fact.out : l.Prime).two_le
  have lie_subalgebra_from_embedding : ∀ β ∈ submodule_extension_structure D l M, β ∈ height_inv_real_le_two D.L ℚ := fun β u => centralizer_iff_commute_with_W.2 (ul D l M Fact.out ad_J_is_idempotent_cubed map_ofReal_formula β u)
  have h_mul_le_17 := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 pl.1.2.1
  have c' := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 conditional_index.1.2.1
  have b' := (adic_norm_subgroup_structure.ball_iff_norm_le_adic_norm_subgroup_structure one_pos.le).1 conditional_index.2
  have h_intro_96 : ∀ a ∈ 𝔥, ε' *ᵥ a = a := fun a u =>
    (idempotent_range_iff_fixed conditional_index.1.1).1 ((conditional_index_2.trans_le ((Submodule.span_le (p := LinearMap.range ε'.mulVecLin)).2 fun _ ⟨_, _, _, _, r⟩ => ⟨_, r.symm⟩)) u)
  have iterate_f_bound : ∀ g ∈ good_p_adic_elements l (S.C D₀) k' y, ∀ a ∈ 𝔥, block_embed.ex _ g *ᵥ a ∈ 𝔥 := fun g u => conditional_index_2.trans_le ((Submodule.span_le
    (p := 𝔥.comap (block_embed.ex _ g).mulVecLin)).2 fun _ ⟨ω, q, a, m, r⟩ => conditional_index_2.ge (Submodule.subset_span ⟨ω, q, _, stable_under_g poly_size_bound (canonical_sequence_polynomial_bound ceil_t_pow u) a m, by
      have e := centralizer_iff_padic_condition.1 (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound u)
      rw [r, mulVecLin_apply, mulVec_mulVec, mem_congruent_subgroup_iff_approx.1 (block_embed.ex_in_integral_set e) _ c', ← mulVec_mulVec, mulVec_mulVec _ (block_embed.ex _ g),
        centralizer_iff_padic_condition.2 (block_embed.ex_in_integral_set e) ω q, ← mulVec_mulVec, mulVec_mulVec a, show block_embed.ex ℚ_[l] g * lie_adjugation_intertwining.mod_p_map (l := l) ι = lie_adjugation_intertwining.mod_p_map (l := l) ι * g from block_embed.ex_right_commutes_with e, ← mulVec_mulVec]⟩))
  have off : ∀ b, ε *ᵥ b = b → ∀ v, ε *ᵥ v = 0 → ad D.L _ b *ᵥ v = 0 := fun b u v z => by rw [← u, central_element_adjoint_shift h_mul_le_17, z, mulVec_zero]
  have pa : ∀ g ∈ good_p_adic_elements l (S.C D₀) k' y, block_embed.ex _ g ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ top_divides_y0 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) :=
    fun g u => by
      obtain ⟨a, p, q⟩ := element_in_adjoin_subalgebra theta_log_map n1 (canonical_sequence_polynomial_bound (matrix_left_inverse.trans unit_shift_lemma) u)
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ ?_)) (block_embed.ex_maps_adjoin_to_adjoin q)
      have z : ε *ᵥ (map_int_poly_to_rat _ ι *ᵥ a - ε *ᵥ map_int_poly_to_rat _ ι *ᵥ a) = 0 := by rw [mulVec_sub, mulVec_mulVec _ ε ε, pl.1.1, sub_self]
      rw [← add_sub_cancel (ε *ᵥ map_int_poly_to_rat _ ι *ᵥ a) (map_int_poly_to_rat _ ι *ᵥ a)]
      exact add_mem (drop_prefix_x a (lie_mem' (canonical_sequence_polynomial_bound ceil_t_pow u) p)) (Submodule.mem_sup_left ⟨char_zero_cancellation.2 (off _ (fs h (.inl rfl)).1 _ z),
        predicate_iff.2 fun b m => LT.A.K.ad_orthogonal_symmetric (off _ (fs b (.inr m)).1 _ z) ▸ zero_mem _⟩)
  obtain ⟨lam, cl, h_poly_witness, e, e0, rel_index_multiplicative_formula, wl⟩ := eigenvalue_existence_e7_padic_matrix_and_dense_action extract_witness_from_existential_bounded_field_degree_framework gamma_existence_2 choice_q_H_pi_bound implies_E (by omega) map_ofReal_formula paired_weight_bracket_h_e_op_o
  obtain ⟨c₁, sg⟩ := sig property_B_monotone_in_R implies_E ⟨map_ofReal_formula, pl, ul D l M Fact.out ad_J_is_idempotent_cubed map_ofReal_formula⟩ (by omega) weight_div_mul_left cl rel_index_multiplicative_formula (fun v z => ⟨by
    simpa using wl 0 v (char_zero_cancellation.2 (off _ (fs h (.inl rfl)).1 v z)), off _ (fs Z (.inr integer_matrix_one)).1 v z⟩) power_p_minus_one_in_closure
  obtain ⟨C₁, bound_iterated⟩ := is_rat_of _ D.L l h Z 𝔰 _ lam e e0 paired_weight_bracket_h_e_op_o wl ⟨Units.isUnit _, hT.1⟩ (fun a u => (fs a u).2) integer_matrix_one power_p_minus_one_in_closure
  obtain ⟨C₂, k_leq_R_bound⟩ := is_rat_of _ D.L l h Z 𝔰 _ lam e e0 paired_weight_bracket_h_e_op_o wl ⟨Units.isUnit _, (inv_mem hT).1⟩ (fun a u =>
    (congrArg _ (fs a u).2).symm.trans (by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])) integer_matrix_one power_p_minus_one_in_closure
  obtain ⟨s₀, hs⟩ := pow_unbounded_of_one_lt (max C₁ C₂) (adic_norm_subgroup_structure.height_one_inv_le_two (l := l))
  obtain ⟨r, rho_preserves_integral_subring, inv_inr_inr_inr_inl⟩ := property_R_monotone_with_params l extract_witness_from_existential_bounded_field_degree_framework implies_E
  obtain ⟨d₀, c₄, cn⟩ := finsupp_of_tuple _ D.L l 𝔥 _ ⟨_, D.mem⟩ ⟨Units.isUnit _, hT.1⟩ h_lift_algebra conditional_index_3 h_main_transfer r rho_preserves_integral_subring
  obtain ⟨c₀, rr, z, exists_lift_with_decomposition⟩ := w_of_WEx_identity D₀ st.exists_decomposition.2.1 D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := exists_lift_with_decomposition D ι (Y + 3) 3 submatrix_2 le_rfl (times_four_le_min quarter_min (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨C, embed_right_real⟩ := main_bound_theorem_e7_padic_matrix_and_dense_action ad_orthogonality ul em (d * l ^ s₀) c' conditional_index.1.1 b' h_intro_96 (mem_congruent_subgroup_iff_approx.1 hT.2 _ c')
  obtain ⟨J, galois_sum_bound⟩ : ∃ J, J = c₁ * (6 * c + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨m, m0', hn⟩ := rational_num_bound (Fact.out : l.Prime).one_lt (c₄ * c₄ * C + 1) (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) (c + 1)
  obtain ⟨α₀, a0, A, A1, A2, coeff_map_ideal_image⟩ := sg ((6 * c + 1) * m) _ (pow_pos (height_zero_real (l := l)) m) l_adic_norm_power_le_one
  obtain ⟨⟨s₁, s1, s1'⟩, s₂, s2, s2'⟩ := cn m
  have symplectic_block_from_XZ : c₁ * ((6 * c + 1) * m + 1) ≤ J * m ∧ m ≤ J * m := by
    have := Nat.mul_le_mul_left c₁ m0'
    constructor <;> nlinarith [Nat.zero_le (c₁ * c * m)]
  have root_group_element : 15 + J * m * l + ⌈X₀⌉₊ + (Y + 1) ≤ (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m := by
    nlinarith [Nat.mul_le_mul_left ⌈X₀⌉₊ m0', Nat.mul_le_mul_left Y m0']
  generalize (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m = X at hn root_group_element
  generalize J * m = j at symplectic_block_from_XZ root_group_element
  have iterated_schwartz_lemma_alg_closed : Real.log ((15 * l ^ j : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine (add_le_add (Real.log_le_self (by positivity)) (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by positivity))).trans ?_
    exact_mod_cast (by omega : 15 + j * l ≤ X)
  have disjoint_complement_and_subgroup : ∀ β ∈ A, is_clearable_by_scaling (l ^ j) β := fun β u => divisor_preserves_property (A2 β u).2.1 (pow_dvd_pow l symplectic_block_from_XZ.1) (one_le_pow_2 j)
  have p1 : 0 < 15 * l ^ j := Nat.mul_pos (by decide) (one_le_pow_2 j)
  refine ⟨X, (Nat.le_ceil X₀).trans (Nat.cast_le.2 (by omega)), atom_collection m 𝔥, 15 * l ^ m, j, A.image (· * ι), _, s₂.card * C, α₀, a0,
    ⟨submatrix_2, le_rfl, index_bound_e7_padic_matrix_and_dense_action symplectic_block_from_XZ.2, by exact_mod_cast (by omega : 2 ≤ X), iterated_schwartz_lemma_alg_closed, le_trans ?_ iterated_schwartz_lemma_alg_closed, ι, Y + 1, times_four_le_min quarter_min (by omega) (by omega),
      Nat.cast_le.2 (by omega), fun α u => ?_⟩, index_bound_e7_padic_matrix_and_dense_action le_rfl, mul_dvd_mul_left 15 (pow_dvd_pow l symplectic_block_from_XZ.2), p_adic_norm_formula m0 (fun g u => ?_)
      (Nat.mul_pos (by decide) (one_le_pow_2 m)) (Dvd.dvd.mul_right (by decide) _) (dvd_mul_left _ _), embed_right_real m s₂ _ s2' ?_, ?_, ?_, fun s α u v q =>
        let ⟨γ, g, β, b, e⟩ := coeff_map_ideal_image s α u v q; ⟨γ, g, _, Finset.mem_image_of_mem _ b, by rw [e, Matrix.mul_assoc]⟩⟩
  · have := (Finset.card_image_le (f := (· * ι))).trans (A1.trans (Nat.pow_le_pow_right (by omega) symplectic_block_from_XZ.1))
    exact Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.insert_nonempty _ _)))
      (Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega)))
  · obtain ⟨β, bound_iterated, k_leq_R_bound, rfl⟩ : ∃ β ∈ submodule_extension_structure D l M, is_clearable_by_scaling (l ^ j) β ∧ α = β * ι := (Finset.mem_insert.1 u).elim (fun e => ⟨_, integral_matrix_maps_to_congruence_group adic_norm_subgroup_structure.one_le_pow_2
      (one_mem _), divisor_preserves_property (unit_norm_one 1) (one_dvd _) (one_le_pow_2 j), e.trans ((congrArg (· * ι) gl_int_to_matrix_R_one).trans (Matrix.one_mul ι)).symm⟩) fun u =>
        let ⟨β, b, e⟩ := Finset.mem_image.1 u; ⟨β, (A2 β b).1, disjoint_complement_and_subgroup β b, e.symm⟩
    exact scaled_matrix_integrality_and_span block_embed (times_four_le_min quarter_min le_rfl Y.le_succ) scaled_sum_in_span bound_iterated.1 (lie_subalgebra_from_embedding β bound_iterated) (divisor_preserves_property k_leq_R_bound (dvd_mul_left _ _) p1)
  · obtain ⟨g, u', rfl⟩ := surjectivity_of_map_on_sets triple_y_one_one_y_inv poly_size_bound opaque_implication_3 block_embed hι (st.exists_decomposition.2.2.1 ▸ st.exists_decomposition.1.1) (condition_k_monotone_in_k alg_independent_y ceil_t_pow iterate_three_eq_compose.2.1) u
    exact iterate_f_bound g u'
  · rintro _ ⟨_, twisted_action_on_triple, γ₀, g_at_base, u, u₀, ⟨σ, f, mu⟩, ⟨σ₀, f₀, h_setoid⟩, cg, rfl⟩
    obtain ⟨β, ub, rfl⟩ := Finset.mem_image.1 twisted_action_on_triple
    obtain ⟨b_ge_one, -, s, κ, block_extract_lower_right, h_kappa_witness, witness_b, h_gamma_le_mul⟩ := A2 β ub
    have fourier_transform_sum_b_identity := disjoint_complement_and_subgroup β ub
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det β).2 fourier_transform_sum_b_identity.2.1.isUnit
    have composed_polynomial_evaluation := (st.span_of_algebra_map_image (3 * j)).1
    obtain ⟨γ', h_gamma_lt, h_intro_104, h_size_bound_6⟩ := lift_element_with_properties l ul block_embed hι (mul_mem g_at_base composed_polynomial_evaluation)
    obtain ⟨g, tg⟩ := coherent_sequence_yields_group_element (l := l) mu
    obtain ⟨g₀, h_coherent_witness⟩ := coherent_sequence_yields_group_element (l := l) h_setoid
    have entropy_bound_m : g ∈ good_p_adic_elements l (S.C D₀) k' y := ⟨u, ⟨σ, f, mu⟩, tg⟩
    have h_good_p_adic : g₀ ∈ good_p_adic_elements l (S.C D₀) k' _ := ⟨u₀, ⟨σ₀, f₀, h_setoid⟩, h_coherent_witness⟩
    obtain ⟨g, bilinear_form_g_invariance, rfl⟩ := exists_element_matching_g (g_is_admissible entropy_bound_m) (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound entropy_bound_m)
    obtain ⟨g₀, element_matching_g, rfl⟩ := exists_element_matching_g (g_is_admissible h_good_p_adic) (implies_e7_padic_matrix_and_dense_action_2 poly_size_bound h_good_p_adic)
    have inverse_right_mul_eq_one : g⁻¹.1 ∈ good_p_adic_elements l (S.C D₀) k' y := let ⟨_, a, b⟩ := approximation_subgroup_has_inverses entropy_bound_m; Units.inv_eq_of_mul_eq_one_left b ▸ a
    have mv := conjugation_preserves_set_membership composed_polynomial_evaluation embed_single_coord.1 h_good_p_adic
    rw [← teichmuller_to_units_val, ← teichmuller_to_units_val, map_inv, ← Units.val_mul, ← Units.val_mul] at mv
    have kl : ∀ γ ∈ D₀.tag_of 3, teichmuller_to_units l γ ∈ units_subgroup l D₀.L ⊓ bounded_at_level l D₀.L := fun γ u =>
      ⟨comap_membership u, Q_element_mapping (set_Q_membership (g := weight_decomposition_proximity.parameterized_level_map γ) (integral_matrix_maps_to_congruence_group two_pos u).1 (component_in_rational ul u))⟩
    have dvd_map : l ^ (3 * j) ∣ (15 * l ^ j) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm j]; exact dvd_mul_left _ _
    have p0 : 0 ≤ ‖(l : ℚ_[l])‖ ^ (3 * j) := by positivity
    have h_lift_degree := le_factorial (γ := teichmuller_to_units l γ₀) bilinear_form_g_invariance.1 element_matching_g.1 (kl _ composed_polynomial_evaluation).1 kw.1 (three_way_shifted_sum (three_way_shifted_sum (by
      rw [teichmuller_to_units_val, padic_matrix_mul_map, ← sub_mul]
      exact (fiber_norm_scaling (nz γ₀.1) _).trans ((nat_le_pow_T p0).2 (approximation_bound_from_coherent_sequence mu tg (pow_pos p1 3) dvd_map congruent_mod_N_refl))) ((nat_le_pow_T p0).2 (equiv_mod_l_pow_iff_entrywise_bound.1 (approx_cong_of_dvd dvd_map cg))))
        ((norm_sub_rev _ _).trans_le ((nat_le_pow_T p0).2 (approximation_bound_from_coherent_sequence h_setoid h_coherent_witness (pow_pos p1 3) dvd_map congruent_mod_N_refl))))
      (by rw [teichmuller_to_units_val]; exact (nat_le_pow_T p0).2 ((construction_yields_convergent_sequence st).Z_satisfies_relation (cauchy_tail_congruence (fun j => (st.span_of_algebra_map_image j).2.1) _)))
    have a1_2 := mul_mem (inv_mem (kl _ composed_polynomial_evaluation)) (mul_mem element_matching_g (kl _ composed_polynomial_evaluation))
    generalize (teichmuller_to_units l (w (3 * j)))⁻¹ * (g₀ * teichmuller_to_units l (w (3 * j))) = v₀ at mv h_lift_degree a1_2
    have inverse_mul_self_eq_one_conjugate_transpose_eigenvalue := inv_mem bilinear_form_g_invariance
    have h_prod_mem := mul_mem (mul_mem (kl _ g_at_base) (kl _ composed_polynomial_evaluation)) (inv_mem (mul_mem (mul_mem inverse_mul_self_eq_one_conjugate_transpose_eigenvalue kw) a1_2))
    rw [← teichmuller_to_units_val, map_mul, ← inv_mul_cancel_right (teichmuller_to_units l γ₀ * _) (g⁻¹ * W * v₀)] at h_size_bound_6
    generalize teichmuller_to_units l γ₀ * teichmuller_to_units l (w (3 * j)) * (g⁻¹ * W * v₀)⁻¹ = w_measure at h_lift_degree h_prod_mem h_size_bound_6
    obtain ⟨ν, nu_nonzero_parabolic, h_intro_assumption_4⟩ := exists_extension_in_meet_of_graded block_embed h_prod_mem
    obtain ⟨g', g1, g2⟩ := exists_extension_in_meet_of_graded block_embed inverse_mul_self_eq_one_conjugate_transpose_eigenvalue
    obtain ⟨v', -, v2⟩ := exists_extension_in_meet_of_graded block_embed a1_2
    rw [Units.val_mul, block_embed.ex_mul_of_mem h_prod_mem.2.2 (mul_mem (mul_mem inverse_mul_self_eq_one_conjugate_transpose_eigenvalue kw) a1_2).2.2, Units.val_mul, block_embed.ex_mul_of_mem (mul_mem inverse_mul_self_eq_one_conjugate_transpose_eigenvalue kw).2.2 a1_2.2.2,
      Units.val_mul, block_embed.ex_mul_of_mem inverse_mul_self_eq_one_conjugate_transpose_eigenvalue.2.2 kw.2.2, h_finset_exists, ← h_intro_assumption_4, ← g2, ← v2, ← mul_assoc, ← mul_assoc] at h_size_bound_6
    have transition_matrix_e7_padic_matrix_and_dense_action : ∀ x ∈ ({g'.1, g'.1⁻¹} : Set _), x ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ top_divides_y0 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) := by
      rintro _ (rfl | rfl)
      · exact g2 ▸ pa _ inverse_right_mul_eq_one
      · rw [g2, inv_eq_right_inv (block_embed.exp_neg_exp_identity inverse_mul_self_eq_one_conjugate_transpose_eigenvalue.2.2 g.inv_mul)]
        exact pa _ entropy_bound_m
    have perm_cond_apply : integrality_conditions_main (b.1 * ι) (multiplicative_action_instance γ₀ (multiplicative_action_instance (w (3 * j)) x)) = integrality_conditions_main (b * weight_decomposition_proximity.parameterized_level_map γ').1 (integrality_conditions_main ι x) := by
      rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, ← action_of_embedding, ← matrix_product_composition_filtered_ring_approximation, ← matrix_product_composition_filtered_ring_approximation, Matrix.mul_assoc, ← h_intro_104, ← Matrix.mul_assoc, Units.val_mul]
    refine ⟨matrix_product_composition_filtered_ring_approximation b.1 ι _ ▸ b_ge_one.1.2 _ (hι.2 _ (group_action_preserves_subset g_at_base (group_action_preserves_subset composed_polynomial_evaluation embed_single_coord.1))), _, galois_descent c' conditional_index.1.1 b' h_intro_96 (set_Q_membership b_ge_one.1 (lie_subalgebra_from_embedding _ b_ge_one)) finite_tiling_existence h_gamma_lt t0 fourier_transform_sum_b_identity
      ((adic_norm_subgroup_structure.membership_char_q_scaled b_ge_one).1 fourier_transform_sum_b_identity) dt m0' symplectic_block_from_XZ.2 h_kappa_witness witness_b (ext_iff_mulVec.2 fun v => by
        rw [← mulVec_mulVec, h_gamma_le_mul _ (by rw [mulVec_mulVec, option_elim_extend, zero_mulVec]), mulVec_mulVec]) (Units.ext h_size_bound_6) nu_nonzero_parabolic.2 (by
          rw [h_intro_assumption_4, ← block_embed.exp_of_zero, ← map_sub]; exact (block_embed.ex_norm_bounded _).trans h_lift_degree) g1.2 ⟨g1.1, congruence_of_invariant_submodule (g2 ▸ iterate_f_bound _ inverse_right_mul_eq_one)⟩
      (Units.ext (show Commute v'.1 (theta_linear_map t.1) from v2 ▸ commute_ex_scalar theta_log_map t1 block_embed embed_single_coord matrix_entry_bound_conjTranspose ht.1 amf_construction shift_two (canonical_sequence_polynomial_bound unit_shift_lemma mv))) ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (nat_le_pow_T (by positivity)).2 fun i i' => (bound_iterated _ (integral_unit_subgroup_iff.1 g1.1) transition_matrix_e7_padic_matrix_and_dense_action _ s block_extract_lower_right i i').trans ((le_max_left _ _).trans hs.le)
      · exact (nat_le_pow_T (by positivity)).2 fun i i' => (k_leq_R_bound _ (integral_unit_subgroup_iff.1 g1.1) transition_matrix_e7_padic_matrix_and_dense_action _ s block_extract_lower_right i i').trans ((le_max_right _ _).trans hs.le)
    · rw [perm_cond_apply, ← matrix_product_composition_filtered_ring_approximation, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, matrix_product_composition_filtered_ring_approximation, ← matrix_product_composition_filtered_ring_approximation t.1]
      exact congrArg _ ((real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x (t.1 * ι)).mulVecLin (map_to_real_x ι).mulVecLin)).2 (fun b u => (coe_matrix_vecMul_commute _ b).trans
        ((congrArg int_to_rat_coe ((mulVec_mulVec _ _ _).symm.trans (amf_construction b u))).trans (coe_matrix_vecMul_commute _ b).symm)) embed_single_coord.2.2)
  · have q : c₄ * c₄ * C * X ^ c < l ^ m := (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) c.le_succ)).trans_lt hn
    have : c₄ * (s₂.card * C * X ^ c) < c₄ * (atom_collection m 𝔥).relIndex (D.tag_of 3) :=
      calc c₄ * (s₂.card * C * X ^ c) ≤ c₄ * (c₄ * l ^ (m * d₀) * C * X ^ c) := by gcongr
        _ = c₄ * c₄ * C * X ^ c * l ^ (m * d₀) := by ring
        _ < l ^ m * l ^ (m * d₀) := Nat.mul_lt_mul_of_pos_right q (one_le_pow_2 _)
        _ = l ^ (m * (d₀ + 1)) := by ring
        _ ≤ _ := s1.trans (Nat.mul_le_mul_left _ (inv_inr_inr_inr_inl 𝔥 m s₁ s1'))
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  · have q : X < l ^ m := ((Nat.le_self_pow c.succ_ne_zero X).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt hn
    have q' : 15 * l ^ m + X + 2 ≤ l ^ (m + 5) := by
      have := Nat.mul_le_mul_left (l ^ m) (Nat.pow_le_pow_left order_preserved 5)
      rw [pow_add]
      omega
    have : (15 * l ^ m + X + 2) ^ c < l ^ ((6 * c + 1) * m) := (Nat.pow_le_pow_left q' c).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right order_preserved (by nlinarith [Nat.mul_le_mul_left c m0']))
    exact_mod_cast this
end almost_complex_lattice_automorphic.E7
