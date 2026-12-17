import Proofs.gl_action_weight_bound
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix basis_good_condition nat_le_mul_class
open L (parabolic_automorphism_structure ad_antisymmetric_simultaneous_diagonalization_lie ad_negation_simultaneous_diagonalization_lie)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K} {a h x y : vec_2 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : sq_matrix n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (vec_2 n K)}
variable [CharZero K]
theorem main_result_graded_factorization_step_3 [fast_growing_bounds_algebraic.T.Sc] (p1 : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_4_factorization_property) (dom : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.weight_inclusion) (un : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.filtered_lifting_statement) (fin : commuting_set_cardinality_bound) (combined_gauge_map : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.growth_bound_def) (surjectivity_onto_X : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.ranking_property := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, combined_gauge_map⟩ := combined_gauge_map n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, combined_gauge_map⟩ := combined_gauge_map c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, surjectivity_onto_X⟩ := surjectivity_onto_X c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨index_three, d, ok⟩ := bound_iterated pd.ok.1
  have nat_poly_bound_growth_bound_predicates : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ index_three
  obtain ⟨a, r, sp, height_zero_real, rc, ⟨a', chain_tails_property, Q⟩, integral_fixed_point_structure⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((nat_poly_bound_growth_bound_predicates (Nat.le_add_left _ _)).trans_lt l)
  have la := mem_filter_decreasing ((combined_gauge_map L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (nat_poly_bound_growth_bound_predicates (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace surjectivity_onto_X := (surjectivity_onto_X n L K v b pd.ok.1).1
  have submatrix_2 := pd.embed_to_r_vector.1.1
  obtain ⟨h, x, E, F, B, top_level_sigma_equals_base, good_dim⟩ := dom c (by omega) L K T R e μ a d submatrix_2 pd.embed_to_r_vector.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (mod_p_ring_hom n n' L L' K T' R' e e' ψ d (bound_iterated pd.ok.2).2.1 pd.embed_to_r_vector.1 pd.embed_to_r_vector.2.2).2.2
  replace hy : good_element_structure_graded_factorization_step R' e := ⟨submatrix_2, pd.embed_to_r_vector.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 combined_gauge_map dom
  have range_e_mulvec_iff_fixed : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, submatrix_2.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (range_e_mulvec_iff_fixed _).2 (commutator_x submatrix_2 ((range_e_mulvec_iff_fixed x).1 p) ((range_e_mulvec_iff_fixed y).1 q))
  have binomial_transform_element := (range_e_mulvec_iff_fixed a).2 sp.2.2.1
  have hV := (range_e_mulvec_iff_fixed h).2 top_level_sigma_equals_base.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have product_triple_homomorphism : 0 < ρ := by rw [hρ]; positivity
  have h_radius_2 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have product_triple_le : ρ ≤ 1 := by
    by_contra! w
    exact (h_radius_2.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (good_dim 0 y q ((range_e_mulvec_iff_fixed y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (range_e_mulvec_iff_fixed y).1 p ▸ lo_le_of_wt_le ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (good_dim k _ (pure_shimura_bounds_composite_structure.intertwiner_preserves_weight_space (submatrix_2.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, submatrix_2.1])).2 (by omega)) q
  have key : ∀ u u', submodule_extension_structure L v c V a r u → submodule_extension_structure L v c V (-a) (b ^ C₁) u' → factorization_condition_graded_factorization_step L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub binomial_transform_element height_zero_real.le ((le_mul_of_one_le_left height_zero_real.le (one_le_pow₀ (one_le_pow₀ index_three))).trans
      (hρ.ge.trans (product_triple_le.trans (one_le_pow₀ index_three))))).2
    have U' := (un (-a) _ (cone_negation sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem binomial_transform_element) (by positivity)
      (nat_poly_bound_growth_bound_predicates (k := C₁) (by omega))).2
    have w : ∀ u, submodule_extension_structure L v c V a r u → lifting_condition_integrality_embedding_bounded v 1 u.1 := fun u p => by
      simpa using (matrix_valuation_monotone_in_rank (U u p).2.1 (hρ.ge.trans product_triple_le)).add identity_matrix_degree_zero
    exact ⟨(valuation_filtration_and_conjugate_bounds.group_membership_valuation_characterization product_triple_homomorphism.le).2 ⟨surjectivity_onto_X (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨surjectivity_onto_X (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨surjectivity_onto_X (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => period_domain_implies_product_expansion d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := key u u' p p'
  replace unit_shift_lemma := unit_shift_lemma 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at unit_shift_lemma
  have paired_weight_bracket_h_e_o := (range_e_mulvec_iff_fixed _).1 (matrix_left_inverse.2.1 h hV)
  have pair_four_eq_neg_2 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← gl_inverse_right_action u' y, ← filter_mul_step, lower_bound_preserved_under_group_action matrix_left_inverse.1, unit_shift_lemma]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨top_level_sigma_equals_base.ty, top_level_sigma_equals_base.mem, lift_zero_mem R' T' (R'.dec _).1 fun k o => (o ?_).elim, paired_weight_bracket_h_e_o,
    fun z => top_level_sigma_equals_base.w.2.2.1 (by rw [← inv_apply_2 (u * u') h, z, mulVec_zero]), cone_stable_under_group_action matrix_left_inverse.1 top_level_sigma_equals_base.w.2.2.2⟩, product_triple_homomorphism, h_radius_2, fun i =>
    ⟨fun y m s p q => ⟨_, (pair_four_eq_neg_2 i _).1 ((gl_inverse_right_action u y).symm ▸ m), ball_membership_and_difference product_triple_homomorphism.le (inv_mem matrix_right_inverse) p q⟩,
      fun y m s p q => ⟨_, (pair_four_eq_neg_2 i y).2 m, ball_membership_and_difference product_triple_homomorphism.le matrix_right_inverse p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.scaling_factor_existence paired_weight_bracket_h_e_o o
    have := prime_in_base_ring R' (c_k_in_T R' k) k ((u * u').1 *ᵥ h)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, zero_implies_property (y := R'.c k) d0 matrix_left_inverse ((range_e_mulvec_iff_fixed _).2 (commutator_x submatrix_2 w (hy.star_pair_index k w).1)) (w_is_grade_zero R' chain_tails_property (c_k_in_T R' k)), neg_zero, mulVec_zero, iterate_R_ge_two, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (range_e_mulvec_iff_fixed _).2 (by
    rw [mulVec_mulVec, pure_shimura_bounds_composite_structure.centralizer_singleton_membership.1 (is.1 m).2, ← mulVec_mulVec, (range_e_mulvec_iff_fixed y).1 p])
  exact rel fin d product_triple_homomorphism top_level_sigma_equals_base.w.2.2.2 hV (w_is_grade_zero R sp.1 top_level_sigma_equals_base.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := integral_fixed_point_structure 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
