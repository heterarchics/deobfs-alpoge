import Proofs.bounded_monic_evaluation
import Proofs.matrix_rational_approximation_bounds
import Proofs.diophantine_approx_bounds_2
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.M.factorization_of_derivative
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Filter fast_growing_bounds_algebraic.K

theorem sequence_property_transfer_transcendence_vanishing_closure {F : ℕ → ℕ} (G : fast_growing_structure F) : prime_divisibility (iterate_99 F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, f_preserves_bound, al, _⟩ hr rR ⟨height_zero_real, hm, β, _, _, e, bounded_of_succ⟩ t i j
  have b := sd.1
  have := bounded_equivalence_extension.sc_from_ack_two holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two b
  have : diophantine_approx_class (sc_from_ack_two b) D 0 := ⟨sd⟩
  have : algebraic_element ℝ (sc_from_ack_two b) c 0 := ⟨al⟩
  have : algebraic_element ℝ (sc_from_ack_two b) (D.real_quadratic_operator c) 12 := ⟨cons_bit (sc_from_ack_two b) 12⟩
  have : sc_reaches_class (sc_from_ack_two b) r 0 := ⟨rR⟩
  have fx : map_to_real_x δ *ᵥ c = c := (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x δ).mulVecLin .id)).2
    (fun a k => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (t.2.1 a k))) f_preserves_bound.1.2.2
  have q := Z.submodule_join_and_sequence.orthogonal_group_invariance (L := D.L) (hom_equivariance_of_ad hm) ((rat_det_mul δ β).symm.trans ((congrArg map_to_real_x e).trans coe_matrix_one)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, transpose_relation D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(transpose_relation D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (M_nonsingular D.mem).isUnit, one_mulVec]⟩
  have k := (holds_free_lattice_evaluation.zero_t _ ((sc_from_ack_two b).f_preserves_bound 40)).1 (fun s => ∀ u : vec_2 D.n ℝ, u ⬝ᵥ D.real_quadratic_operator c *ᵥ u = D.real_quadratic_operator c j j → |u i| ≤ s) (predicate_approximation_truncation (sc_from_ack_two b) 40)
    ((eventually_ge_atTop (D.real_quadratic_operator c j j * (v ⬝ᵥ neg_j_times_tau D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.submodule_join_and_sequence.cauchy_schwarz_bilinear_bounded_matrix_rational_approximation (connectedComponentIn_subset _ _ f_preserves_bound.1.1) u v
      rw [boolean_component_weight, dotProduct_single_one, show u ⬝ᵥ neg_j_times_tau D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((sc_from_ack_two b).tower_10_pow_100 41 : ℕ) := k.trans_eq (congrArg _ ((sc_from_ack_two b).bounded_succ_instance 40).symm)
  replace k : |δ i j| ≤ ((sc_from_ack_two b).tower_10_pow_100 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (bounded_of_succ i j).1
  have l : (sc_from_ack_two b).tower_10_pow_100 42 ≤ iterate_99 F R := infl_bound_via_A G (j := 42) (n := 99) (by decide) R
  refine Z.submodule_join_and_sequence.rational_root_bound (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 height_zero_real) (Nat.cast_le.2 ((count_in_set (sc_from_ack_two b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((count_in_set (sc_from_ack_two b) (r * (sc_from_ack_two b).tower_10_pow_100 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((sc_from_ack_two b).tower_10_pow_100 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end fast_growing_bounds_algebraic.M.factorization_of_derivative
