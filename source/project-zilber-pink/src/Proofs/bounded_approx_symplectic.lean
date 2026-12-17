import Proofs.integrality_association_transfer
import Proofs.torsion_lift_propagation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Matrix almost_complex_lattice_automorphic.smoothness_elimination_density.K almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open W (integrality_conditions_main over_morphism_component_properties embedding_data_automorphic_transfer_framework denominators_bounded_by derivation_as_end)
variable {D : data_bundle_almost_complex_lattice_automorphic} {t α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {B B' N M k k' : ℕ} {f g : vec_2 D.n ℝ → ℂ}
def triplet_structure (t : sq_matrix D.n ℚ) (B : ℕ) (y : vec_2 D.n ℝ) : Prop := ∃ l, matrix_determinant_diophantine_approximation.morphism_data_spectral_diophantine_framework D B t l ∧ integrality_conditions_main l y = y ∧ W.multiplicative_submultiplicative D B y
def presentation_data_closed_sub_lattice_presentation (M k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := D.symplectic_change_of_basis M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem triplet_structure.mono (h : triplet_structure t B y) (l : B ≤ B') : triplet_structure t B' y := h.imp fun _ u => ⟨l_component_monotone u.1 l, u.2.1, approximation_level_monotone u.2.2 l⟩
theorem triplet_structure.lift_zero_mem (h : triplet_structure t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem triplet_structure.map_submodule_by_linear (gp : matrix_determinant_diophantine_approximation.gl_n_over_l) (a : D.matroid_isomorphism D α) (m : over_morphism_component_properties α ∈ W.height_growth_structure D) (d : denominators_bounded_by N α) (d' : denominators_bounded_by N α⁻¹) (h : triplet_structure t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : triplet_structure t B' (integrality_conditions_main α y) := by
  obtain ⟨u, ⟨β, ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (mul_inv_cancel_2 a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨unit_mul_closed a bound_iterated, (congrArg (· ∈ W.height_growth_structure D) (L.rat_det_mul α β)).mpr (((gp D).2.2.1 _ m).2.2 _ k_leq_R_bound),
    denominator_bound_monotone (den_cocycle_identity d card_le_two_pow_T) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← matrix_product_composition_filtered_ring_approximation, mul_assoc, i, mul_one, matrix_product_composition_filtered_ring_approximation, e'], approximation_level_monotone (scaled_by_alpha_centralizer_extension_3 a d d' s) l'⟩
theorem presentation_data_closed_sub_lattice_presentation.mul (commutator_x : smoothness_elimination_density.m_def_5) (h : presentation_data_closed_sub_lattice_presentation M k f) (h' : presentation_data_closed_sub_lattice_presentation M k' g) : presentation_data_closed_sub_lattice_presentation M (k + k') fun y => f y * g y := ⟨bounded_fn_mul h.1 h'.1, by_contra fun n =>
  (minimal_primes_degree_bound commutator_x h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem predicate_subtractive (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M k g) : D.symplectic_change_of_basis M k fun y => f y - g y :=
  ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem schwarz_lemma_bound_monotonicity {w r : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (E : embedding_data_automorphic_transfer_framework D M w z B) (l : B ≤ B') : embedding_data_automorphic_transfer_framework D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.theta_specialization, E.sep, E.derivative_injectivity, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.coannihilator_map_to_series, E.uniform_bound_product_norm, E.hypothesis_assembly_result⟩
theorem coprime_denominator_is_trivial (h : neighborhood_structure B α) : denominators_bounded_by B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality B _ (dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem val_eval_in_subring {F : ℕ → ℕ} (g : fast_growing_structure F) (b : growth_param_conditions B) : ∃ s : Sc, (∀ j, s.tower_10_pow_100 j = F^[j] B) ∧ (∀ j, F (s.tower_10_pow_100 j) = s.tower_10_pow_100 (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.tower_10_pow_100 j) ≤ s.tower_10_pow_100 (i + j) := ⟨sc_from_growth g b, fun _ => rfl, fun j => ((sc_from_growth g b).bounded_succ_instance j).symm, fun i j _ h =>
  (infl_bound_via_A g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem opaque_lie_decomposition_result : final_conclusion_implication_approximation_hypotheses_valuation_definitions := fun commutator_x gp iso eval2_U_j_scaling eval_at_o matrix_vanishing_hypotheses_result group_action_jet_smoothness limit_continuity_hypotheses_hold result_at_20 F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → matrix_determinant_diophantine_approximation.filtration_pair D (D.tag_of M) b := fun p d i => ⟨(compatible_structure_canonical_family p d).1, (compatible_structure_canonical_family p d).2.1, (compatible_structure_canonical_family p d).2.2.trans i⟩
  have e2_matrix_product : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.symplectic_change_of_basis M k f → presentation_data_closed_sub_lattice_presentation M k' V →
      (∀ y, triplet_structure t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i ceil_t_pow a v h =>
    (minimal_primes_degree_bound commutator_x a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ ceil_t_pow _ (lv p d i) (equivariant_function_characterization_filtered_ring_approximation.2 (bounded_fn_mul a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, twist_unit⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, h_lift_cond, -⟩ := val_eval_in_subring g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.tower_10_pow_100 j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := twist_unit (F (s₀.tower_10_pow_100 3)) ((b₀ _).trans_eq (h_lift_cond 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, schwarz_lemma_bound_monotonicity E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, trace_zero_sl2_subalgebra, property_B_monotone_in_R⟩ := val_eval_in_subring g (le_trans Q.sd.1 (le_trans hB hB'))
  have at_5 : ∀ j, s₀.tower_10_pow_100 j ≤ s.tower_10_pow_100 j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.tower_10_pow_100 j := fun j => (b₀ j).trans (at_5 j)
  have bool_flag_fin4 : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := result_at_20 D B' y ⟨le_trans Q.sd.1 bool_flag_fin4, ⟨Q.sd.2.1.1.trans bool_flag_fin4, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 bool_flag_fin4)⟩,
    fun i => denominator_monotone (Q.sd.2.2 i) bool_flag_fin4⟩ cm
  have : sc_reaches_class s (A 20 B') 3 := ⟨(infl_bound_via_A g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, ring_int_embedding, hs⟩ := group_action_jet_smoothness D α _ N.1.1 (coprime_denominator_is_trivial a1) (coprime_denominator_is_trivial a2)
  have mv : ∀ {x}, triplet_structure t (F (s.tower_10_pow_100 17)) x → triplet_structure t (s.tower_10_pow_100 21) x ∧ triplet_structure t (s.tower_10_pow_100 21) (integrality_conditions_main α x) := fun h => by
    rw [trace_zero_sl2_subalgebra] at h
    exact ⟨h.mono s.up, h.map_submodule_by_linear gp N.1.1 N.2.1 (coprime_denominator_is_trivial a1) (coprime_denominator_is_trivial a2) (count_in_set s _ _) (count_in_set s _ _)⟩
  have : sc_reaches_class s q 5 := ⟨ql.trans (count_in_set s _ _)⟩
  have n₀ : sc_reaches_class s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : sc_reaches_class s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : sc_reaches_class s D.n 0 := ⟨n₀.le.trans (at_5 0)⟩
  have : sc_reaches_class s (derivation_as_end D) 0 := ⟨le_dim.trans (count_in_set s _ _)⟩
  have : sc_reaches_class s M 0 := ⟨m₀.le.trans (at_5 0)⟩
  have L₁ : OpSubgroupStructure (M * q) (s.tower_10_pow_100 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, count_in_set s _ _⟩
  obtain ⟨w₁, em₁, h_z_result⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, term_brhugl, h_factorization_6, k₁, n₁, p₁⟩ := h_z_result (s.tower_10_pow_100 21) s.up
  obtain ⟨r', z', u', v', h_independence_3, derivation_expansion, k', n', p'⟩ := twist_unit (s.tower_10_pow_100 21) (b 21)
  have E₁ := em₁ _ _ term_brhugl h_factorization_6
  have E' := em _ _ h_independence_3 derivation_expansion
  replace n : presentation_data_closed_sub_lattice_presentation M u v := ⟨equivariant_function_characterization_filtered_ring_approximation.1 n.1, n.2⟩
  replace n' : presentation_data_closed_sub_lattice_presentation M u' v' := ⟨equivariant_function_characterization_filtered_ring_approximation.1 n'.1, n'.2⟩
  replace n₁ : presentation_data_closed_sub_lattice_presentation (M * q) u₁ v₁ := ⟨equivariant_function_characterization_filtered_ring_approximation.1 n₁.1, n₁.2⟩
  replace p : ∀ x, triplet_structure t (F (s₀.tower_10_pow_100 3)) x → v x ≠ 0 → contraction_like_map (s.tower_10_pow_100 22) (z x) := fun x ⟨l, c⟩ h =>
    integrality_preserved_under_ring_extension (p l x c.1 c.2.1 c.2.2 h) (by rw [h_lift_cond, h_lift_cond]; exact (at_5 _).trans s.up)
  replace p' : ∀ x, triplet_structure t (s.tower_10_pow_100 21) x → v' x ≠ 0 → contraction_like_map (s.tower_10_pow_100 22) (z' x) := fun x ⟨l, c⟩ h => integrality_preserved_under_ring_extension (p' l x c.1 c.2.1 c.2.2 h) (trace_zero_sl2_subalgebra 21).le
  replace p₁ : ∀ x, triplet_structure t (s.tower_10_pow_100 21) x → v₁ x ≠ 0 → contraction_like_map (s.tower_10_pow_100 22) (z₁ x) := fun x ⟨l, c⟩ h => integrality_preserved_under_ring_extension (p₁ l x c.1 c.2.1 c.2.2 h) (trace_zero_sl2_subalgebra 21).le
  clear em em₁ twist_unit h_z_result Z term_brhugl h_factorization_6 li
  have f₀ : ∀ {x}, x ≤ F B → sc_reaches_class s₀ x 1 ∧ sc_reaches_class s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (at_5 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : sc_reaches_class s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (trace_zero_sl2_subalgebra 6).le⟩
  have : sc_reaches_class s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (trace_zero_sl2_subalgebra 6).le⟩
  have : sc_reaches_class s u₁ 7 := ⟨k₁.trans (trace_zero_sl2_subalgebra 6).le⟩
  have embed_single_coord : ∀ x ∈ D.X, integrality_conditions_main α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have smul_zero_is_zero : ∀ x ∈ D.X, valid_params_probabilistic_independence_bounds (z' (integrality_conditions_main α x)) (j x ^ w • z' (integrality_conditions_main α x)) := fun x hx => ⟨_, pow_ne_zero _ (ring_int_embedding x hx), rfl⟩
  obtain ⟨combine_tori, fx⟩ := limit_continuity_hypotheses_hold D M w r' z' (fun x => j x ^ w • z' (integrality_conditions_main α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.theta_specialization i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (condition_divisibility E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (embed_single_coord x hx)) (by positivity)⟩ smul_zero_is_zero
  obtain ⟨nz, ind, -⟩ := eval_at_o D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) combine_tori
  have V : presentation_data_closed_sub_lattice_presentation (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (integrality_conditions_main α x))) :=
    n₁.mul commutator_x (presentation_data_closed_sub_lattice_presentation.mul commutator_x ⟨bound_monotone_in_modulus n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : integrality_conditions_main α⁻¹ x ∈ D.X := (inv_unit_closed N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (ring_int_embedding _ c)) (by
        rw [← matrix_product_composition_filtered_ring_approximation, mul_inv_cancel_2 N.1.1, show integrality_conditions_main 1 x = x from (congrArg (· *ᵥ x) almost_complex_lattice_automorphic.L.coe_matrix_one).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have col_dot_symm := matrix_vanishing_hypotheses_result D (D.tag_of (M * q)) _ _ _ (s.tower_10_pow_100 9) (s.tower_10_pow_100 14) (s.tower_10_pow_100 23) {x | triplet_structure t (F (s.tower_10_pow_100 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (integrality_conditions_main α x))) ≠ 0}
    (fun _ h => h.1.lift_zero_mem) (s.f_preserves_bound _) (count_in_set s _ _) s.up (count_in_set s _ _) (fun i => equivariant_function_characterization_filtered_ring_approximation.2 (combine_tori.1 i))
    (fun k n f c d => (Q.dim (s.tower_10_pow_100 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (count_in_set s _ _)) c d).trans_eq (by rw [trace_zero_sl2_subalgebra])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      integrality_preserved_under_ring_extension (integrality_of_triple_operation (s.f_preserves_bound 22) (nz x h.1.lift_zero_mem) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (subst_preserves_relation (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (smul_zero_is_zero x h.1.lift_zero_mem))) (property_B_monotone_in_R 1 22 1 (by omega)))
    fun i hi f c h => have : sc_reaches_class s i 14 := ⟨hi⟩
      e2_matrix_product (s.tower_10_pow_100 17) (b 17) L₁.1 L₁.2.1 (count_in_set s _ _) (count_in_set s _ _) (equivariant_function_characterization_filtered_ring_approximation.1 c) V h
  have ay : contraction_like_map (s.tower_10_pow_100 26) (z' y) := integrality_preserved_under_ring_extension (integrality_from_local_association_condition (s.f_preserves_bound 24) (count_in_set s _ _) (count_in_set s _ _) iso (P.approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm (property_B_monotone_in_R 1 23 1 (by omega))) (zeta_one_nonzero E₁ hy) (zeta_one_nonzero E' hy)
    fun c₁ c q_bracket_bound q => ⟨pointwise_association_implies_global hy (association_respects_triple_operation q_bracket_bound q (scaled_y0 (embed_to_r_vector (smul_zero_is_zero y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c q_bracket_bound q⟩) (property_B_monotone_in_R 2 24 16 (by omega))
  clear col_dot_symm fx combine_tori V nz ind
  choose L₀ hL using fun i => derivation_expansion.2 _ (E.theta_specialization i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := existence_of_nonzero_matrix_with_symmetry (S := {x | triplet_structure t (F (s₀.tower_10_pow_100 3)) x ∧ v x * v' x ≠ 0}) (s.f_preserves_bound 22) (count_in_set s _ _) (count_in_set s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [h_lift_cond]; exact (at_5 _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => zeta_one_nonzero E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.lift_zero_mem
  have amf_construction : ∀ i, D.symplectic_change_of_basis M w fun x => (T *ᵥ z' x) i := fun i => bounded_fn_sum Finset.univ fun l _ => bounded_fn_smul (T i l) (E'.theta_specialization l)
  obtain ⟨τ, hτ⟩ := eval2_U_j_scaling D _ _ w r (fun x => T *ᵥ z' x) z (compatible_structure_canonical_family L.1 L.2.1) (fun i => ⟨equivariant_function_characterization_filtered_ring_approximation.2 (amf_construction i), equivariant_function_characterization_filtered_ring_approximation.2 (E.theta_specialization i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => descent_approximation_framework.cone_pullback_descent.bounded_ratio_by_degree_k (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (e2_matrix_product (s₀.tower_10_pow_100 3) (b₀ 3) L.1 L.2.1 (count_in_set s₀ _ _) (count_in_set s₀ _ _) (predicate_subtractive (bounded_fn_mul (amf_construction i) (E.theta_specialization l)) (bounded_fn_mul (amf_construction l) (E.theta_specialization i))) (n.mul commutator_x n')
        (fun x h => sub_eq_zero.2 (sum_bounded_by_next_growth x h i l)) x hx)
  have pa : valid_params_probabilistic_independence_bounds (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 h_independence_3 (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact integrality_preserved_under_ring_extension (subst_preserves_relation (integrality_of_matrix_vector_product (s.f_preserves_bound 26) (count_in_set s _ _) (fun i => denominator_monotone (t2 i) ((property_B_monotone_in_R 1 22 4 (by omega)).trans s.up)) ay (sum_of_coefficients pa (zeta_one_nonzero E hy))) (embed_to_r_vector pa))
    (((property_B_monotone_in_R 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
