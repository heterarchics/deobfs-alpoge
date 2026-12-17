import Proofs.dual_submodule_transfer
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_finite_fiber_structure
open Matrix almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic

theorem p_adic_norm_formula (le_H_plus_one_times_pi : F.gram_matrix_determinant) {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} (hn : D.compatible_tau_lie U y) {w : vec_2 D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.exists_commute U := by
  obtain ⟨N, p, k⟩ := (le_H_plus_one_times_pi D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := exists_common_denominator_for_two_vectors w w
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := k A
  rw [← nat_scalar_mem_iff_mem q, ← nat_scalar_mem_iff_mem p, ← e, ← add_sub_cancel (cast_vec_int_to_rat b) (_ • _)]
  refine Submodule.add_mem_sup bound_iterated (L.mem_iff_ad_zero.2 fun s a => bounded_lattice_approximation.lie_module_property hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ bound_iterated)
  rw [L.ad_skew_orthogonality, k_leq_R_bound _ (hn.2.1 s a t c), neg_zero]

theorem linear_bound_coefficient (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) : functor_preserves_fn := by
  intro D T σ x' x u U U' B m ht hg hx' exists_subalgebra_with_measure_equality ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ sum_x_coords (U ⊔ D.exists_commute U), ad D.L local_data_structure_p_adic_valuation_galois_2 (ad_mul_vec_swap_right u *ᵥ semiconj_map a) *ᵥ y ∈ sum_x_coords U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.ad_linear_expansion w.i, ad_coe_int_to_rat, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.tag_of 3, multiplicative_action_instance β x ∈ D.shifted_set U x ∧ (0 < N → congruent_mod_n N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (bounded_lattice_approximation.gl_rep_one x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := exists_subalgebra_with_measure_equality N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => relation_M_transitive (approx_cong_mul (relation_M_symmetric r) congruent_mod_N_refl) (s N p)⟩
    choose β bound_iterated k_leq_R_bound card_le_two_pow_T using this
    have e := adjoint_map_commutes card_le_two_pow_T
    rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, rat_matrix_det_one, mul_sub, mul_one, sub_mul, int_vec_to_rat, e,
      mul_assoc, w.i, mul_one, ← one_in_subgroup, ← approx_to_adic_matrix_sub]
    refine (sum_x_coords U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← limit_of_constant_seq, ← limit_of_pointwise_mul_eq_mul_limit]
    refine limit_of_gen_in_span fun N => ?_
    obtain ⟨s, s1, z, integer_matrix_one, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (bound_iterated N) ht (hg.2 _ (bound_iterated N) (k_leq_R_bound N))
    rw [show cast_vec_int_to_rat (((β N).1 - 1) *ᵥ a) = int_vec_to_rat (β N) *ᵥ cast_vec_int_to_rat a - cast_vec_int_to_rat a by
      rw [sub_mulVec, one_mulVec, int_vec_to_rat, ← embedding_mul_vec]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z integer_matrix_one,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine equiv_of_gen_map w.c (((field_descent_valuation_3 D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((sum_x_coords U).comap (ad_mul_vec_swap_right u).mulVecLin).restrictScalars ℚ).comap semiconj_map))
  rintro _ ⟨a, k, b, l, rfl⟩
  show ad_mul_vec_swap_right u *ᵥ semiconj_map _ ∈ sum_x_coords U
  rw [← rat_matrix_mul_vec_embedding, ← ad_coe_int_to_rat, w.h.commutator_x]
  refine key a k _ fun φ => p_adic_norm_formula le_H_plus_one_times_pi ht.1 fun s c => ?_
  rw [← linear_map_commutes_with_matrix, ← ad_coe_int_to_rat, L.ad_antisymmetric_simultaneous_diagonalization_lie]
  exact neg_mem (key b l _ (dual_submodule_rational_iff.2 (Submodule.mem_sup_left c))) φ

end almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_finite_fiber_structure
