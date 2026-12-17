import Proofs.diophantine_join_analytic_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.uniform_exponent_bound
import Proofs.lie_algebra_bounded_decomposition_2
import Proofs.diophantine_approx_bound_4
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.polynomial_analytic_approximation
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.L automorphic_transfer_framework.augmented_filter_structure Matrix
open almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure (vec_concat matrix_sum_linear_map pair_height_add action_pair_decompose mem_special_subset_iff_pair sumElimReindex_surjective block_diag_add_function_class_preservation_and_block_diagonal_maps block_diag_int_cast product_domain_iff)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mono lift_equiv)
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 bounded_integral_element_bounded_integrality)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E transfer_structure_transfer_structure_and_integral_closure E' E₂ : data_bundle_almost_complex_lattice_automorphic} {e' : Fin transfer_structure_transfer_structure_and_integral_closure.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : nat_le_mul_class E.n} {t : vec_2 E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem mk_indexed_function (U V : nat_le_mul_class E.n) : transfer_structure_congruence.commutator_set E U V = p_adic_norm_formula E U V := Submodule.ext fun a => by
  simp only [transfer_structure_congruence.commutator_set, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]
theorem integrality_transfer_through_injective_map (h : transfer_structure_congruence.is_product_embedding e') (q : transfer_structure_congruence.is_product_embedding e₂) (s : E.Sub U) {W : nat_le_mul_class E.n} (s' : E.Sub W) (l : W ≤ p_adic_norm_formula E U U) {X : ℕ} (o : 1 ≤ X) (h1 : transfer_structure_congruence.bounded_rational_submodule U X)
    (h2 : transfer_structure_congruence.bounded_rational_submodule W X) : ∃ G, E₂.Sub G ∧ transfer_structure_congruence.bounded_rational_submodule G X ∧ ∀ a c b, vec_concat e₂ a (vec_concat e' c b) ∈ real_span_lie G ↔ b ∈ real_span_lie W ∧ a - b ∈ real_span_lie U := by
  let G := make_tuple ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, vec_concat e₂ a (vec_concat e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (transfer_structure_congruence.probability_x e₂ a (transfer_structure_congruence.probability_x e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      transfer_structure_congruence.probability_x e₂ a (transfer_structure_congruence.probability_x e' c b) ∘ (e₂ ∘ .inl) - (transfer_structure_congruence.probability_x e₂ a (transfer_structure_congruence.probability_x e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [projection_recovery, cross_projection_vanishes, cross_projection_vanishes]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (sumElimReindex_surjective e₂ a) (sumElimReindex_surjective e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (sumElimReindex_surjective e' a') (sumElimReindex_surjective e' b')
    rw [m] at u v
    rw [transfer_structure_congruence.subspace_data_structure.product_adjoint_mul_compat q, transfer_structure_congruence.subspace_data_structure.product_adjoint_mul_compat h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [ad_antisymmetric_simultaneous_diagonalization_lie b']
    simp only [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e₂ z
    obtain ⟨c, b, rfl⟩ := sumElimReindex_surjective e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = cast_vec_int_to_rat a ∧ ∀ i, |a i| ≤ X}).comap (matrix_sum_linear_map ℚ e₂ ∘ₗ LinearMap.id.prodMap (matrix_sum_linear_map ℚ e'))
    have k : ∀ (a : vec_2 E.n ℤ) (c : vec_2 transfer_structure_transfer_structure_and_integral_closure.n ℤ) (b : vec_2 E.n ℤ), cast_vec_int_to_rat b ∈ W → cast_vec_int_to_rat a - cast_vec_int_to_rat b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (cast_vec_int_to_rat a, cast_vec_int_to_rat c, cast_vec_int_to_rat b) ∈ V :=
      fun a c b matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span => Submodule.subset_span ⟨(m _ _ _).2 ⟨matrix_right_inverse, matrix_left_inverse⟩, vec_concat e₂ a (vec_concat e' c b), by rw [block_diag_int_cast, block_diag_int_cast]; rfl,
        N.pred_sum_equiv_iff (P := (|·| ≤ (X : ℤ))) unit_shift_lemma (N.pred_sum_equiv_iff (P := (|·| ≤ (X : ℤ))) pair_four_eq_neg_2 K_difference_in_span)⟩
    have z0 : ∀ n, cast_vec_int_to_rat (0 : vec_2 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have matrix_right_inverse : (a - b, 0, 0) ∈ V := lift_equiv (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have matrix_left_inverse : (b, 0, b) ∈ V := lift_equiv (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have unit_shift_lemma : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show cast_vec_int_to_rat (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [cast_vec_int_to_rat, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem matrix_right_inverse matrix_left_inverse) unit_shift_lemma
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [toR_mem_span_toR, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ vec_concat e₂ a (vec_concat e' c b) = vec_concat e₂ (φ ∘ a) (φ ∘ vec_concat e' c b) from coprod_map_comp φ, show φ ∘ vec_concat e' c b = vec_concat e' (φ ∘ c) (φ ∘ b) from coprod_map_comp φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def structure_morphism_data (U : nat_le_mul_class E.n) (t : vec_2 E.n ℤ) (a b : vec_2 E.n ℝ) : Prop := E.compatible_tau_lie U a ∧ b ∈ E.shifted_set U a ∧ transfer_structure_congruence.root_data_structure E U t b
theorem inverse_map_roundtrip {n : ℕ} (γ : gl_int n) (y : vec_2 n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
theorem monotone_in_rank_bound (s : bounded_integral_element_bounded_integrality E R) {R' : ℕ} (l : R ≤ R') : bounded_integral_element_bounded_integrality E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem approx_star (g : fast_growing_structure F) (_ : growth_param_conditions R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (ackermann_level_ordering l _)).trans (g.le _)).trans (iterate_F_succ_bound g le_rfl)
theorem subspace_rank_closure (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality E R) {j : ℕ} (l : 4 ≤ j) {U : nat_le_mul_class E.n} (h : transfer_structure_congruence.bounded_rational_submodule U (F^[j] R)) :
    (∀ y, E.compatible_tau_lie U y → ∃ N ≤ F^[j + 1] R, E.valuation_divisibility_property_bounded_integer_matrix_constructions U N) ∧ ∀ V, transfer_structure_congruence.bounded_rational_submodule V (F^[j] R) → transfer_structure_congruence.bounded_rational_submodule (U ⊓ V) (F^[j + 1] R) ∧ transfer_structure_congruence.bounded_rational_submodule (p_adic_norm_formula E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := submatrix_2 E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : growth_param_conditions (F^[j] R) := le_trans s.1 (iterate_F_monotone_diophantine_approximation_bounds_8 g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := approx_star g s.1 (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (fast_growing_bounds_algebraic.gl_scaling_invariance.ad (j := 0) b le_rfl (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)))
    (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (((c1.trans (ackermann_level_ordering (by decide) R)).trans (A_9i_le_iterated_F g 4 R)).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, mk_indexed_function U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : full_theorem_hypotheses)
include x
theorem structure_morphism_data.map_submodule_by_linear {γ : gl_int E.n} (g : γ ∈ E.tag_of 3) {a b} (h : structure_morphism_data U t a b) : structure_morphism_data (U.map (int_vec_to_rat γ).mulVecLin) (γ.1 *ᵥ t) (multiplicative_action_instance γ a) (multiplicative_action_instance γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank g h.1).1, (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank g h.1).2.1.le ⟨b, h.2.1, rfl⟩, transfer_structure_congruence.bounded_approximation_properties.group_action_preserves_relation_bounded_approximation_properties_3 g h.2.2⟩
theorem membership_map_invariant {γ : gl_int E.n} (g : γ ∈ E.tag_of 3) {a} (h : E.good_sequence_properties U a) : E.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ a) :=
  have n := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank (((x.lv E 3).1 γ).1 g).1 (strong_implies_weak_condition h)).1
  ⟨n.1, n.2.1, bounded_lattice_approximation.span_membership_under_map h.2.2⟩
theorem truncated_composition_in_kernel (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (g : fast_growing_structure F) (h : transfer_structure_congruence.is_product_embedding e') (q : transfer_structure_congruence.is_product_embedding e₂) (s : bounded_integral_element_bounded_integrality E R) (u : E.Sub U) (m : cast_vec_int_to_rat t ∈ U) (h1 : transfer_structure_congruence.bounded_rational_submodule U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, transfer_structure_congruence.bounded_rational_submodule G (F^[8] R) ∧ ∀ a c b, E₂.good_sequence_properties G (vec_concat e₂ a (vec_concat e' c b)) ↔ c ∈ transfer_structure_transfer_structure_and_integral_closure.X ∧ structure_morphism_data U t a b := by
  have index_three : ∀ X, transfer_structure_congruence.bounded_rational_submodule (⊥ : nat_le_mul_class E.n) X := fun _ => show (⊥ : nat_le_mul_class E.n) ≤ _ from bot_le
  have s1 := ((subspace_rank_closure submatrix_2 g s le_rfl (U := Submodule.span ℚ {cast_vec_int_to_rat t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (index_three _)).2
  have s2 := ((subspace_rank_closure submatrix_2 g s (j := 5) (by decide) (mono h1 (iterate_F_monotone_diophantine_approximation_bounds_8 g (by decide) R))).2 _ s1).1
  have cancellation_mod_three := ((subspace_rank_closure submatrix_2 g s (j := 6) (by decide) s2).2 _ (index_three _)).2
  have existence_bound_nat_param := ((subspace_rank_closure submatrix_2 g s (j := 7) (by decide) (mono ((subspace_rank_closure submatrix_2 g s le_rfl h1).2 _ h1).2 (iterate_F_monotone_diophantine_approximation_bounds_8 g (by decide) R))).2 _ cancellation_mod_three).1
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := integrality_transfer_through_injective_map h q u (W := _ ⊓ _) (fun a p b r => ⟨stabilizer_is_sub_automorphic_transfer_framework le_rfl a p.1 b r.1, stabilizer_is_sub_automorphic_transfer_framework bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (iterate_F_monotone_diophantine_approximation_bounds_8 g (Nat.zero_le 8) R))) (mono h1 (iterate_F_monotone_diophantine_approximation_bounds_8 g (by decide) R)) existence_bound_nat_param
  have hC : ∀ a, a ∈ U ⊓ p_adic_norm_formula E (Submodule.span ℚ {cast_vec_int_to_rat t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ cast_vec_int_to_rat t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := eta2_over_eta3_cubed a c b
  rw [real_span_inf, Submodule.mem_inf, stabilizer_real_span_membership, stabilizer_real_span_membership, orbit_closure_of_bot] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ => ⟨(product_domain_iff q _ _).2 ⟨p2.1, (product_domain_iff h _ _).2 ⟨p1, two_pow_le_ack_three.1⟩⟩, g1, this.2
    ⟨⟨((x.galois_gl_finite_fiber_3 E U a p2).1 b two_pow_le_ack_three).1.2.2, fun a v => pow_four_le_two_pow.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem two_pow_le_ack_three.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (product_domain_iff q _ _).1 p1
  obtain ⟨r2, minimum_exponential_sum_implies_zero_derivative⟩ := (product_domain_iff h _ _).1 r2
  obtain ⟨⟨fin24_to_fin4_integer_table, etale_lifting_2⟩, invariant_poly_extension⟩ := this.1 p2
  exact ⟨r2, ((x.galois_gl_finite_fiber_3 E U b ⟨minimum_exponential_sum_implies_zero_derivative, u, fin24_to_fin4_integer_table⟩).1 a ⟨r1, invariant_poly_extension⟩).1, ⟨minimum_exponential_sum_implies_zero_derivative, by simpa using neg_mem invariant_poly_extension⟩, m, fun a v w => etale_lifting_2 a ((hC a).2 ⟨v, w⟩)⟩
theorem nondegenerate_implies_pure (t1 : transfer_structure_congruence.analytic_diophantine_approximation) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (g : fast_growing_structure F) (re : fast_growing_bounds_algebraic.self_referential_property F) (pt : fast_growing_bounds_algebraic.bounded_approximation_properties_2.bounded_vector_congruence_condition F) (h : transfer_structure_congruence.is_product_embedding e') (q : transfer_structure_congruence.is_product_embedding e₂) (s : bounded_integral_element_bounded_integrality E R)
    (s₂ : bounded_integral_element_bounded_integrality E₂ R) {y c₀} (n : E.compatible_tau_lie U y) (c0 : c₀ ∈ transfer_structure_transfer_structure_and_integral_closure.X) {N : ℕ} (l : N ≤ R) (d : E.valuation_divisibility_property_bounded_integer_matrix_constructions U N) : ∃ t G, (∀ y, E.compatible_tau_lie U y → ∃ y', structure_morphism_data U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.valuation_divisibility_property_bounded_integer_matrix_constructions G n) ∧ ∀ a c b, E₂.good_sequence_properties G (vec_concat e₂ a (vec_concat e' c b)) ↔ c ∈ transfer_structure_transfer_structure_and_integral_closure.X ∧ structure_morphism_data U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have property_N := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank property_N n).1
  obtain ⟨v, boolean_component_weight⟩ := ((x.le_H_plus_one_times_pi E _ _ n').2.1 N).1 (bounded_lattice_approximation.map_preserves_dependence property_N d)
  obtain ⟨t₀, t2, sum_bounded_by_next_growth⟩ := pt E R _ s le_rfl
  have b : ∀ j, growth_param_conditions (F^[j] R) := fun j => le_trans s.1 (iterate_F_monotone_diophantine_approximation_bounds_8 g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := approx_star g s.1 (j := 2) (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (b 2) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) (b 2)
    (l.trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (Nat.zero_le 2) R)) (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (monotone_in_rank_bound s (F_strictly_exceeds_identity g R).le)).2.1 _ _ N v r n' boolean_component_weight i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := approx_star g s.1 (j := 3) (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (b 3) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (s.2.1.1.trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (Nat.zero_le 3) R)))
    (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (j := 0) (b 3) le_rfl (iterate_F_monotone_diophantine_approximation_bounds_8 g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := truncated_composition_in_kernel x submatrix_2 g h q s n'.2.1 (boolean_component_weight.2 t₀).1 (transfer_structure_congruence.bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 boolean_component_weight n' fun i => Submodule.subset_span ⟨(boolean_component_weight.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (iterate_F_monotone_diophantine_approximation_bounds_8 g (by decide) R))⟩) fun i => (transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (mem_special_subset_iff_pair q x.lv dvd_rfl _).2 ⟨_, hγ, _, (mem_special_subset_iff_pair h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, multiplicative_action_instance (pair_height_add e₂ γ (pair_height_add e' 1 γ)) (vec_concat e₂ a (vec_concat e' c b)) = vec_concat e₂ (multiplicative_action_instance γ a) (vec_concat e' c (multiplicative_action_instance γ b)) := fun a c b => by
    rw [action_pair_decompose, action_pair_decompose, bounded_lattice_approximation.gl_rep_one]
  have make_tuple : ∀ a b, structure_morphism_data _ (v *ᵥ t₀) (multiplicative_action_instance γ a) b → structure_morphism_data U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (multiplicative_action_instance γ⁻¹ b) := fun a b w => by
    have := structure_morphism_data.map_submodule_by_linear x (U := U.map (int_vec_to_rat γ).mulVecLin) (inv_mem hγ) w
    rwa [map_mulVecLin_inv_mulVecLin_eq_id, inverse_map_roundtrip] at this
  have ex : ∀ y, E.compatible_tau_lie U y → ∃ y', structure_morphism_data _ (v *ᵥ t₀) (multiplicative_action_instance γ y) y' := fun y n =>
    have n' := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank property_N n).1
    (t1 E t₀ _ _ N v sum_bounded_by_next_growth n' boolean_component_weight).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (subspace_rank_closure submatrix_2 g s₂ (by decide) g1).1 _ (strong_implies_weak_condition ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, make_tuple y y' w⟩, ⟨N', d1, bounded_lattice_approximation.map_preserves_dependence (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := membership_map_invariant x (inv_mem (inv_mem p)) w
    rw [map_mulVecLin_inv_mulVecLin_eq_id, inv_inv, e1, g2] at this
    exact ⟨this.1, inverse_map_roundtrip γ b ▸ make_tuple a _ this.2⟩
  · have := structure_morphism_data.map_submodule_by_linear x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := membership_map_invariant x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, inverse_map_roundtrip] at this

theorem property_holds_subspace_bilinear_forms_and_iterate_bounds (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (t1 : transfer_structure_congruence.analytic_diophantine_approximation) (sl : good_triples_height.lie_subalgebra_decomposition_existence) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (S : zeta_measure_structure) (g : fast_growing_structure F) (re : fast_growing_bounds_algebraic.self_referential_property F) (pt : fast_growing_bounds_algebraic.bounded_approximation_properties_2.bounded_vector_congruence_condition F) :
    extension_decomposition_property (iterate_99 F) S := by
  intro g₀ M lv b _ R amf_construction E' E₂ e' h e₂ q _ s₂ l z n u ⟨integer_matrix_one, N, total_scale, power_p_minus_one_in_closure⟩
  obtain ⟨𝔮, 𝔟, h_lie_subalgebra, theta_series_sub, 𝒟, γ, a1, a2, a3, s, proper_subgroup_existence, hγ, hs⟩ := sl g₀ M lv b.r R amf_construction.1.1 b.𝔲 l.1 z.1 n.1 u integer_matrix_one
  obtain ⟨t, G, p1, ⟨N', p2, two_pow_le_ack_three⟩, pow_four_le_two_pow⟩ := nondegenerate_implies_pure x t1 submatrix_2 g re pt h q amf_construction.2.2.2.1 s₂ n.2 ((b.B.prod_card_bound.2.1 _ _).1 n.2.1).1 total_scale power_p_minus_one_in_closure
  obtain ⟨𝔥, h_decomposition_10, h_intro_96⟩ := theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_decomposition_existence a.l.complex_conjugation_axioms_2 𝔮 𝔟 h_lie_subalgebra a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs h_lie_subalgebra (.inr (.inr rfl))
  have e1 : approximation_growth_bounds.E 20 R ≤ F^[1] R := iterate_bound_step_diophantine_approximation_bounds_8 g (m := 0) s₂.1 le_rfl
  have bound_iterated : growth_param_conditions (F^[1] R) := le_trans s₂.1 (F_strictly_exceeds_identity g R).le
  have e2 := fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (j := 0) bound_iterated e1 e1
  have g_inverse_lipschitz := (approx_star g s₂.1 (fast_growing_bounds_algebraic.gl_scaling_invariance.ad bound_iterated e2 e2)).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (n := 99) (by decide) R)
  replace e1 := e1.trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (n := 99) (by decide) R)
  have nb : ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → theta_series_lie_algebra.compatible_tau_lie 𝔟 T := fun T k =>
    (((a.l.orbit_stabilizer_axioms_2 g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.point_stabilizer_le_submodule a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, h_lie_subalgebra, theta_series_sub, 𝒟, t, a1, a2, a3, ⟨⟨proper_subgroup_existence.1.1.trans e1, proper_subgroup_existence.1.2.trans e1⟩, proper_subgroup_existence.2.1.trans e1, fun i => (proper_subgroup_existence.2.2.1 i).trans e1,
    le_trans proper_subgroup_existence.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨theta_series_lie_algebra.counting_function_monotone_in_k ⟨γ, hγ, theta_series_lie_algebra.axiom_dimension_formula.bounded_span_generates_lie c1 s1⟩ e1, N, total_scale.trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (Nat.zero_le 99) R), power_p_minus_one_in_closure⟩, 𝔥, G,
    theta_series_lie_algebra.axiom_dimension_formula.lie_decomposition_bounded_property a.l hγ a1.2.1 s.le.1 s.le.2.2.1 h_decomposition_10 e1 g_inverse_lipschitz (theta_series_lie_algebra.axiom_dimension_formula.bounded_span_generates_lie c1 s1) (theta_series_lie_algebra.axiom_dimension_formula.bounded_span_generates_lie c2 s2),
    ⟨N', p2.trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (by decide) R), two_pow_le_ack_three⟩, h_intro_96, fun w w' => ⟨fun ⟨matrix_right_inverse, matrix_left_inverse⟩ => ?_, fun ⟨k, r⟩ => ⟨(h_intro_96 _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (pow_four_le_two_pow _ _ _).2 ⟨((h.2.1 _ _).1 (maps_into_E_X (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := (h_intro_96 _).1 matrix_right_inverse
  obtain ⟨rfl, rfl⟩ := block_diag_injective_block_matrix_bilinear e
  obtain ⟨-, bounded_isotropic_set_cardinality, ackermann_7_realization⟩ := (pow_four_le_two_pow _ _ _).1 matrix_left_inverse
  exact ⟨unit_shift_lemma, ⟨nb _ unit_shift_lemma, bounded_isotropic_set_cardinality⟩, K_difference_in_span, pair_four_eq_neg_2, ackermann_7_realization⟩
end diophantine_approximation_bounds_7.polynomial_analytic_approximation
