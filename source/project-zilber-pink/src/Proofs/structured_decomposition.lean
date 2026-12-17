import Proofs.direct_sum_decomposition
import Proofs.padic_bound_composition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Function
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V group_action_preserves_subset)
open gl_scaling_invariance (base_three_property_automorphism_valuation_transfer ring_hom_agreement_on_vanishing_elements nat_poly_bound_growth_bound_predicates filter_mul_step A_factorial_bound)
variable {F : ℕ → ℕ}

theorem opaque_decomposition_existence (g : fast_growing_structure F) (dec : orthogonal_decomposition_approximation_hypotheses_valuation_definitions F) {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (sd : bounded_integral_element_bounded_integrality D R) : ∃ (m : ℕ) (E : Fin m → data_bundle_almost_complex_lattice_automorphic) (π : _) (ι : _), direct_sum_decomposition D E π ι ∧
    ∀ j, bounded_integral_element_bounded_integrality (E j) (A 2 (F R)) ∧ neighborhood_structure (F R) (π j) ∧ neighborhood_structure (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 using a
  have s := contracted_sum_monotone_in_ring sd (eval_le_constant_bound g R)
  refine ⟨m, fun j => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (ad_mul_vec_swap_right (ackermann_bound_by_A j) zero_mem_V), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(ackermann_bound_by_A j).1, fun y u =>
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X _).ge (ad_mul_vec_swap_right (ackermann_bound_by_A j) u)⟩, iterate_ack_four_le_ack_six, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (descent_approximation_framework.filtered_ring_approximation.matrix_product_composition_filtered_ring_approximation _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨gl_scaling_invariance.tower_one_lower_bound s.1, (contracted_sum_monotone_in_ring (a1 j) (bound_A_monotone 2 _)).2.1,
        root_bound_transfer s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, a_le_t_minus_invR_times_J_with_Q j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((beta_characterization_via_ring_hom (E j)).2.2.2.2 _ (ad_mul_vec_swap_right (ackermann_bound_by_A j) zero_mem_V)).2.2.1 _ zero_mem_V
  rw [k, show map_to_real_x (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {E : Fin m → data_bundle_almost_complex_lattice_automorphic} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (proj_second_component : domain_regular_axiom) (g : fast_growing_structure F) (c : direct_sum_decomposition D E π ι) (sd : bounded_integral_element_bounded_integrality D B)
  (h : ∀ j, good_bound_structure_approximation_hypotheses_valuation_definitions F (E j) (F (F B)) ∧ neighborhood_structure (F B) (π j) ∧ neighborhood_structure (F B) (ι j) ∧ (E j).n ≤ F B)
theorem vector_bound_transfer_level2_to_level3 {R} {x : ∀ j, vec_2 (E j).n ℝ} (b : growth_param_conditions R) (l : m ≤ R) (h : ∀ j, coordinate_integrality ℝ (A 2 R) (map_to_real_x (ι j) *ᵥ x j)) :
    coordinate_integrality ℝ (A 3 R) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x) := fun i => by
  have := p_adic_bound_sum (f := fun j => (map_to_real_x (ι j) *ᵥ x j) i.1) (gl_scaling_invariance.tower_one_lower_bound (j := 2) b) (base_three_property_automorphism_valuation_transfer ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [tower_additivity, ← Finset.sum_apply] at this
section
include cn proj_second_component g c sd h
theorem interpolation_on_finset {Γ} (l : filtration_pair D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), filtration_pair (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ derivation_as_end (E j) ∧ (∀ t, s t ∈ integral_dependence_pred (E j) Γ' k) ∧ ∀ f ∈ integral_dependence_pred D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j t))) ∈ integral_dependence_pred (E j) Γ' k ∧ f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x) = ∑ t ∈ T, f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (update x j t)) * s t (x j) := by
  have b := (contracted_sum_monotone_in_ring sd (eval_le_constant_bound g B)).1
  obtain ⟨Γ', l', t⟩ := c.fiber_set_bounded_dependence_structure (fun j => coprime_denominator_is_trivial (h j).2.1) (fun j => coprime_denominator_is_trivial (h j).2.2.1) cn proj_second_component (Nat.factorial_pos _) l j
  have d := A_factorial_bound b (j := 0) le_rfl
  replace l' := subgroup_index_bound_monotone_in_ring l' (toF g (filter_mul_step b (base_three_property_automorphism_valuation_transfer (eval_le_constant_bound g B)) (nat_poly_bound_growth_bound_predicates b (filter_mul_step b (ring_hom_agreement_on_vanishing_elements b (by omega)) (filter_mul_step b d d))
    (nat_poly_bound_growth_bound_predicates b (base_three_property_automorphism_valuation_transfer (h j).2.2.2) (ring_hom_agreement_on_vanishing_elements b (by omega))))))
  obtain ⟨T, s, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := teichm_ller_lift (integral_dependence_pred (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => swap_flag.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, sum_bounded_by_next_growth, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using opaque_implication_3 _ (t k f p x q) _ (q j)⟩⟩
theorem dimension_bound_via_structure {Γ k n} {f : _ → Fin n → ℂ} (l : filtration_pair D Γ B) (p : ∀ i, poly_degree_bound_structure D Γ 1 k (f · i)) (q : alternating_bilinear_trace_nondegenerate D f) :
    n ≤ iterate_99 F B * (k + 1) ^ derivation_as_end D := by
  choose Γ' T s _ t1 t2 _ opaque_implication_3 using interpolation_on_finset cn proj_second_component g c sd h l k
  have b := contracted_sum_monotone_in_ring sd ((eval_le_constant_bound g B).trans ((eval_le_constant_bound g _).trans (eval_le_constant_bound g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ integral_dependence_pred D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (swap_flag.1 (p i))
      have := vanishing_set_decay_bound t1 (f := fun x => (∑ i, a i • (f · i)) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x)) (fun j x u v => (opaque_implication_3 j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => ad_mul_vec_swap_right (c.h j) y.2
      simpa [show approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι (fun j => map_to_real_x (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (tower_bound_triple_composition g (nat_poly_bound_growth_bound_predicates b.1 (j := 0) le_rfl (c.m_leq_D_n.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.sum_complexity_leq_D)
theorem vanishing_on_domain_from_vanishing_on_grid {Γ k f} (a : k ≤ B) (l : filtration_pair D Γ B) (p : poly_degree_bound_structure D Γ 1 k f) (q : ∀ y, main_structure_valuation_subgroup_factorization D (iterate_99 F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ opaque_implication_3 using interpolation_on_finset cn proj_second_component g c sd h l k
  have e := (eval_le_constant_bound g (F B)).trans (eval_le_constant_bound g _)
  have b := contracted_sum_monotone_in_ring sd ((eval_le_constant_bound g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine vanishing_set_decay_bound (X := fun j => (E j).X) (T := fun j => {t | main_structure_valuation_subgroup_factorization (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.of_componentwise fun j => (u j).1, coordinate_integrality_monotone_in_ring (vector_bound_transfer_level2_to_level3 b.1 (c.m_leq_D_n.trans b.2.1.1) fun j =>
      root_bound_transfer b.1 ((h j).2.2.2.trans e) (degree_bound_structure_monotone_in_ring (h j).2.2.1 e) (u j).2) (tower_bound_triple_composition g (j := 3) le_rfl)⟩) _ fun j => ad_mul_vec_swap_right (c.h j) hy
  simpa only [update_eq_self] using (h j).1.bounded_vanishing_extends _ le_rfl _ k (a.trans ((eval_le_constant_bound g B).trans (eval_le_constant_bound g _))) _ (t0 j)
    (swap_flag.2 (opaque_implication_3 j f (swap_flag.1 p) x u).1) v _ (u j)
theorem existence_of_structured_decomposition_structured_decomposition_partition (embed_to_r_vector : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_matrix_properties) (fg : descent_approximation_framework.commuting_set_cardinality_bound) (sr : ∀ j, eventually_has_approximation_data F (E j) (F (F B))) {M} (lv : OpSubgroupStructure M B) :
    ∃ Γ ≤ D.tag_of M, ∃ k r u, approximation_data_approximation_hypotheses_valuation_definitions_2 (r := r) (iterate_99 F) D B Γ k u := by
  have b := (contracted_sum_monotone_in_ring sd (eval_le_constant_bound g B)).1
  have hd := fun j => coprime_denominator_is_trivial (h j).2.1
  have hd' := fun j => coprime_denominator_is_trivial (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := A_factorial_bound b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have triangular_action_conditions := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := filter_mul_step b d1 d1
  have height_bound_implications : M * (d * d) ≤ A 3 (F B) := filter_mul_step b (base_three_property_automorphism_valuation_transfer (lv.2.2.trans (eval_le_constant_bound g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos triangular_action_conditions (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (filter_mul_step b height_bound_implications (gl_scaling_invariance.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have g_inverse_lipschitz := (eval_le_constant_bound g B).trans ((eval_le_constant_bound g _).trans (eval_le_constant_bound g _))
  have card_le_two_pow_T := contracted_sum_monotone_in_ring sd g_inverse_lipschitz
  have ad_J_is_idempotent_cubed : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.m_leq_D_n.trans card_le_two_pow_T.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).theta_specialization.2.1
  have galois_division_valuation : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := nat_poly_bound_growth_bound_predicates card_le_two_pow_T.1 (j := 0) le_rfl ad_J_is_idempotent_cubed
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans galois_division_valuation
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).theta_specialization.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => nonvanishing_under_condition_structured_decomposition_partition embed_to_r_vector (s j).theta_specialization.2 (ad_mul_vec_swap_right (c.h j) hy)
  have fintype_index := fun j => property_R_monotone_with_params (S := structure_equiv_lift (π j)) (K := D.tag_of (M * (d * d))) (fun γ t => (c.bounded_of_succ hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨set_antitone_in_M lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : filtration_pair D (D.tag_of (M * (d * d)) ⊓ ⨅ j, polynomial_nat_bounded_by_power (structure_equiv_lift (π j)) (D.tag_of (M * (d * d))) (Γ j)) (iterate_99 F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (nat_poly_bound_growth_bound_predicates b height_bound_implications (nat_poly_bound_growth_bound_predicates b (j := 2) (base_three_property_automorphism_valuation_transfer (sd.2.1.1.trans (eval_le_constant_bound g B))) (ring_hom_agreement_on_vanishing_elements b (by omega))))
    refine subgroup_index_bound_monotone_in_ring (bounded_rel_index_implies_property (Y := A 1 (F (F (F B)))) inf_le_left ?_ triangular_action_conditions (lv.2.1.mul_right _))
      (tower_bound_triple_composition g (j := 2) (filter_mul_step card_le_two_pow_T.1 le_rfl (base_three_property_automorphism_valuation_transfer (t.trans (eval_le_constant_bound g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (fintype_index j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (fintype_index j).2.trans (s j).sz.1.2.2).trans galois_division_valuation)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      nat_poly_bound_growth_bound_predicates card_le_two_pow_T.1 (base_three_property_automorphism_valuation_transfer (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (nat_poly_bound_growth_bound_predicates card_le_two_pow_T.1 le_rfl (base_three_property_automorphism_valuation_transfer ad_J_is_idempotent_cubed))
  refine ⟨_, inf_le_left.trans (set_antitone_in_M (dvd_mul_right _ _)), K, _, fun y => mk_indexed_function a (fun j => u j (map_to_real_x (π j) *ᵥ y)) ∘ e,
    ⟨v1, tower_bound_triple_composition g (j := 4) (gl_scaling_invariance.ad card_le_two_pow_T.1 (gl_scaling_invariance.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => swap_flag.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have sum_bounded_by_next_growth := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨preservation (c.h j) p.1, coordinate_integrality_monotone_in_ring (root_bound_transfer (b.trans t1)
      (sd.2.1.1.trans (t.trans (eval_le_constant_bound g _))) (degree_bound_structure_monotone_in_ring (h j).2.1 t1) (coordinate_integrality_monotone_in_ring p.2 (eval_le_constant_bound g _))) (toF g (j := 2) le_rfl)⟩
    have b' : growth_param_conditions (F (F (F B'))) := card_le_two_pow_T.1.trans sum_bounded_by_next_growth
    refine ⟨fun v => product_nonzero_if_factors_nonzero n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← scalar_factor_pulls_out_of_product (w := fun j i => z j * u j (map_to_real_x (π j) *ᵥ y) i) fun _ _ => rfl]
    exact elem_pred_monotone (p_adic_bound_product (gl_scaling_invariance.tower_one_lower_bound (j := 1) (gl_scaling_invariance.tower_one_lower_bound (j := 1) b')) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (ad_J_is_idempotent_cubed.trans sum_bounded_by_next_growth))) fun j => p_adic_bound_product (gl_scaling_invariance.tower_one_lower_bound (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (ackermann_monotone_in_level 1 sum_bounded_by_next_growth))) fun _ => elem_pred_monotone (w j _) (bound_A_monotone 1 _)) (tower_bound_triple_composition g (j := 3) (by rw [tower_additivity, tower_additivity]))
  · exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).prod_mem (t := Finset.univ) fun j _ => (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).prod_mem (t := Finset.univ) fun t _ =>
      function_space_pullback (c.h j) (c.b j) (swap_flag.1 ((s j).theta_specialization.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, mk_indexed_function, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => mem_projection_iff.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.norm_gamma_product_formula t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact scalar_factor_pulls_out_of_product (fun j i => (congrArg (u j · i) (commutant_preserves_eigenspace (t2 j) y).symm).trans
      ((swap_flag.1 ((s j).theta_specialization.1 i)).2 _ (t1 j) _ (ad_mul_vec_swap_right (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ sum_bounded_by_next_growth opaque_implication_3 using interpolation_on_finset cn proj_second_component g c sd h (Γ := D.tag_of 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => bounded_ratio_by_degree_k ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).theta_specialization.2.1 (s i).theta_specialization.1 (s i).theta_specialization.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact swap_flag.2 (sum_bounded_by_next_growth i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (scaled_product_sum t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => ad_mul_vec_swap_right (c.h i) hy)).trans ?_⟩
    · rw [(opaque_implication_3 i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact norm_lower_bound_product (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (ad_mul_vec_swap_right (c.h j) hy) _ (ad_mul_vec_swap_right (c.h j) hy')
    (pairwise_product_proportional_iff a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => mem_projection_iff.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition ι) (funext t2))).trans (c.eval_gamma_decomposition (la v) w hy).symm⟩
end
include cn proj_second_component g in
theorem prod_card_bound (embed_to_r_vector : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_matrix_properties) (fg : descent_approximation_framework.commuting_set_cardinality_bound) : direct_sum_construction F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := opaque_decomposition_existence g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (degree_bound_structure_monotone_in_ring (h j).2.1 (g.mono b))
    (And.intro (degree_bound_structure_monotone_in_ring (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => dimension_bound_via_structure cn proj_second_component g c (contracted_sum_monotone_in_ring sd b) (k B b), fun B b _ _ a _ => vanishing_on_domain_from_vanishing_on_grid cn proj_second_component g c (contracted_sum_monotone_in_ring sd b) (k B b) a,
    fun B b M v => bounded_group_generation_monotone_in_radius ((red D B (contracted_sum_monotone_in_ring sd b)).2.2 M v.1 v.2.2) (iterate_monotone_in_steps g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => existence_of_structured_decomposition_structured_decomposition_partition cn proj_second_component g c (contracted_sum_monotone_in_ring sd b) (k B b) embed_to_r_vector fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
