import Proofs.adic_unit_group_membership
import Proofs.bounded_field_degree_2
import Proofs.eigenvalue_scaling_galois_bound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation ad_embed_eq_mapMatrix centralizer_elements_commute_under_action)
open IsUltrametricDist
variable {n : ℕ} {L : structure_alt_jac n}
theorem norm_bound_implies_unitary_membership (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property) (hk : (transpose_relation L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : sq_matrix n F} (a : is_good_transform L g) {r : ℝ} (height_zero_real : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using height_zero_real
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b bound_iterated k_leq_R_bound => by
    obtain ⟨l, l1, choice_q_H_pi_bound⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 bound_iterated)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div k_leq_R_bound.orderOf_pos.ne' choice_q_H_pi_bound] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := ideal_map_preservation n L F hk g a
  refine mul_mem (torsion_free_membership_criterion matrix_block_embedding hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (exp_ad_in_unipotent_group e1)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, intertwining_matrix_power ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at matrix_left_inverse
  generalize ad L F e ^ k *ᵥ v = w at matrix_right_inverse matrix_left_inverse c'
  have t := matrix_intertwines_exp (A := (0 : sq_matrix 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, matrix_left_inverse, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 matrix_right_inverse
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) height_zero_real)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩
theorem unitary_subgroup_le_G (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) : U H.L ℂ ≤ algebraic_group_decomposition.G H ⊤ ⊤ := fun _ =>
  unipotent_group_induction (P := (· ∈ algebraic_group_decomposition.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, triangular_action_conditions, h, -⟩ := trace_norm_lt_one_implies_x_small n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds]; exact a.smul _
    have := (h _ (exp_ad_is_unipotent b)).1
    rwa [← exp_scalar_nilpotent b, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')] at this)
    fun _ _ _ _ => mul_mem
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
