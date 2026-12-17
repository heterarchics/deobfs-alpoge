import Proofs.smooth_fiber_existence
import Proofs.quadratic_form_bounds_4
import Proofs.ackermann_growth_bound_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.C
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.D diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
open almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups (good_config_implies_basis)
open matrix_quadratic_form_bounds (fin_g_coproduct)
open fast_growing_bounds_algebraic (pure_shimura_bounds_composite_structure bounded_integral_element_bounded_integrality divisibility_structure fast_growing_structure iterate_99)
open approximation_growth_bounds (E Le)
open good_triples_height.S (filter_mul_step proj_omega_action)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness
variable {F : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {R R' : ℕ}

theorem sd_bounded_by_dim (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem covering_existence {P c y} (s : pure_shimura_bounds_composite_structure R P) (h : D.approximable_by_witness P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : divisibility_structure D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, shrinking_constant_preserves_property a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem master_result_conclusion (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (G : fast_growing_structure F) : valuation_bound_prop F := by
  have up : ∀ {R k y}, approximation_growth_bounds.growth_param_conditions R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (approximation_growth_bounds.approximate_function b (l.mono o)).trans (iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .rational_num_bound
  have shift_two : ∀ {R}, Le 0 R 2 := .rational_num_bound
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 existence_bound_nat_param t => ?_⟩
  · have pair_relation_def : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (good_triples_height.S.ad (A s.2.1.1) (A s'.2.1.1)).Le_antitone (by simp)
    have nu := up s.1 (filter_mul_step (good_triples_height.S.ad (proj_omega_action ce shift_two) n1) (A le_rfl)) (by norm_num)
    refine covering_existence a (P := ⟨transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e P.1 P'.1, transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e P⁻¹.1 P'⁻¹.1, by rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, P.mul_inv, P'.mul_inv, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_one],
      by rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, P.inv_mul, P'.inv_mul, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_one]⟩) (integer_poly_predicate_monotone (fun i j => ⟨block_matrix_entry_bound_definable_cardinality_bounds e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        block_matrix_entry_bound_definable_cardinality_bounds e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (F_strictly_exceeds_identity G R).le)
      (direct_sum_quadratic_bound a.G.f.sl2_det_approx p (one_div_pos.2 pair_relation_def) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
    have pair_relation_def : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := matrix_quadratic_form_bounds.transform_inverse_bound_unconditional g (1 / R) (one_div_pos.2 pair_relation_def) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, q_bracket_bound, pm_identity⟩ := galois_representation_quadratic_bound a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) := (filter_mul_step (good_triples_height.S.ad (A hg) (A hg)) (good_triples_height.S.ad (A hg) (A hg))).Le_antitone (by simp)
    have nu := up s2.1 (filter_mul_step (filter_mul_step (good_triples_height.S.ad (filter_mul_step shift_two (A hg)) shift_two) (good_triples_height.S.ad (proj_omega_action cg shift_two) n1)) (proj_omega_action (Le.le_of_le_R (j := 0) le_rfl) shift_two)) (by norm_num)
    refine covering_existence a (integer_poly_predicate_monotone (sign_eq_of_iff_le_zero (x := R) P fun k i => ?_) (up s2.1 (good_triples_height.S.ad (filter_mul_step (A s2.2.1.1).le_factorial
      (proj_omega_action (good_triples_height.S.ad (A le_rfl) n1) (A s2.2.1.1))) (good_triples_height.S.ad (A le_rfl) n1)) (by norm_num))) (pm_identity _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := q_bracket_bound k i
      obtain ⟨Q, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := existence_bound_nat_param i p q
      rw [transfer_structure_congruence.def_family_of_subgroups.eval_single_eq_coeff] at k_times_Co_le
      have := (bounded_complex_number_property_holds_root_norm_and_integrality R (algebraMap ℚ ℂ (b i p q)) ⟨Q, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ k_times_Co_le).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem dot_product_equals_matrix_vector : main_conjunction_implication F := by
  rintro ms le_H_plus_one_times_pi G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, reduction_coordinate_height_dichotomy⟩
  have pair_relation_def : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (F_strictly_exceeds_identity G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 pair_relation_def) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((le_H_plus_one_times_pi _ _ _ (almost_complex_lattice_automorphic.L.strong_implies_weak_condition h3.2)).2.1 N').1 reduction_coordinate_height_dichotomy
  have w_of_EE_identity := (red B.E _ (sd_bounded_by_dim cancellation_mod_three (f1.trans (F_strictly_exceeds_identity G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.prod_card_bound (sd_bounded_by_dim s2 f1) (sd_bounded_by_dim s1 f1)
    (r2 g _ _ _ R _ B.pi_single_one_degree_bound (by omega) s2 existence_bound_nat_param h1.2.1) (covering_existence a (integer_poly_predicate_monotone u f1) v (one_div_pos.2 pair_relation_def) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (almost_complex_lattice_automorphic.L.strong_implies_weak_condition h3.2) hw
  have e1 : 3 ^ e ≤ iterate_99 F R := (approximation_growth_bounds.approximate_function s1.1 ((proj_omega_action (Le.rational_num_bound (j := 0)) (Le.le_of_le_R (j := 0) he)).mono (by norm_num))).trans
    ((iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) s1.1 le_rfl).trans (iterate_F_monotone_diophantine_approximation_bounds_8 G (by norm_num) R))
  have e2 : F (F (F R)) ≤ iterate_99 F R := iterate_F_monotone_diophantine_approximation_bounds_8 G (m := 3) (by norm_num) R
  have g_inverse_lipschitz : 2 ≤ iterate_99 F R := le_trans (le_trans (by norm_num) s1.1) (iterate_F_monotone_diophantine_approximation_bounds_8 G (m := 0) (by norm_num) R)
  have eventually_property_c_at_top := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize iterate_99 F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 eventually_property_c_at_top
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (bound_iterated _ _ _).1) fun x => k _ _ 2 ((w_of_EE_identity _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 g_inverse_lipschitz,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans k_leq_R_bound.symm,
    ⟨L, fun k i j => y _ (bound_iterated k i j).2, card_le_two_pow_T⟩, N', hw⟩
end diophantine_approximation_bounds_7.C
