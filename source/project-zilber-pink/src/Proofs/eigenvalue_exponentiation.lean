import Proofs.nilpotent_exp_unipotent
import Proofs.bounded_field_degree_2
import Proofs.finite_order_eigenvalue_props
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.unipotent_submonoid_and_eigenvector_separation
open Matrix Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
open IsNilpotent (exp)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {A X Y : sq_matrix n K} {x e h t : vec_2 n K} {a : K}
variable {s : Finset ℤ} {O : Finset (vec_2 n K)} {χ ψ : vec_2 n K → ℤ}
theorem eigenvalue_exponentiation_property_instance : eigenvalue_exponentiation_property := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (transpose_relation L K).det ≠ 0 := by
    rw [show transpose_relation L K = (Rat.castHom K).mapMatrix (transpose_relation L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : integral_matrix L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [integral_matrix, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → integral_matrix L s t := by
    rintro _ ⟨w, w_of_EE_identity, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := unipotent_element_properties w_of_EE_identity
    rw [integral_matrix, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← property_B_monotone_in_R (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (vec_2 n K) | h ∈ O ∧ (∀ t ∈ O, p_adic_condition L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [p_adic_condition, ad_self_zero], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (positive_definite_preserved_by t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, one_le_I_one⟩) (bound u i one_le_two_pow_nat positive_definite_preserved_by)
  have D : ∀ (j : ℤ) χ x, p_adic_condition L O χ x → ∀ t ∈ O, A_factorial_bound L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).A_factorial_bound (v t m) _
  have submatrix_2 : ∀ χ x, p_adic_condition L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, matrix_right_inverse, matrix_left_inverse, r2⟩ := identity_2 u i one_le_two_pow_nat v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := unipotent_element_properties r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, one_le_two_pow_nat t m t' m', matrix_right_inverse t' m']
        simp
      have := max_bound_bounded_arithmetic_instances_3_2 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem one_le_I_one, by
        simp only [p_adic_condition, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at one_le_two_pow_nat ⊢
        exact ⟨⟨ad_self_zero _, c⟩, fun t' m' => ⟨by rw [ad_antisymmetric_simultaneous_diagonalization_lie, c t' m', neg_zero], one_le_two_pow_nat t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(positive_definite_preserved_by t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, positive_definite_preserved_by⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), ad_zero_simultaneous_diagonalization_lie, zero_mulVec] at matrix_left_inverse
    exact smul_ne_zero two_ne_zero x0 matrix_left_inverse.symm
  have aut : parabolic_automorphism_structure L (A_factorial_bound L s (fun i => z ^ (q * i)) h) := matrix_image i one_le_two_pow_nat (LinearMap.eqLocus (left_mul_end _ (ad_linear_map_simultaneous_diagonalization_lie L K)) (right_mul_end _ (action_end _ (ad_linear_map_simultaneous_diagonalization_lie L K))))
    fun χ x v => eigenvector_separation i one_le_two_pow_nat fun ψ y v' => by
      rw [left_mul_apply_lie_exp_nilpotent_decomposition, right_mul_apply_lie_exp_nilpotent_decomposition, action_apply, ← ad_eq_linear_map, ← ad_eq_linear_map, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.commutator_x v') h one_le_I_one, D _ _ _ v h one_le_I_one,
        D _ _ _ v' h one_le_I_one, ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := height_prod_le (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, w_of_EE_identity, rfl⟩ := positive_definite_preserved_by t m
    obtain ⟨a, ⟨w', w_of_WEx_identity, j⟩, c⟩ := unipotent_element_properties w_of_EE_identity
    refine ⟨_, mul_mem (c _ (A_factorial_bound L s (fun i => z ^ (-q * i)) h) aut (eigenvector_separation i one_le_two_pow_nat fun χ x v => ?_)) w_of_WEx_identity, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h one_le_I_one, mulVec_smul, D _ _ _ v h one_le_I_one, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * A_factorial_bound L s _ h = A_factorial_bound L s _ (w *ᵥ h) * w from property_B_monotone_in_R (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h one_le_I_one, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = A_factorial_bound L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from eigenvector_separation i one_le_two_pow_nat fun χ x v => ?_, hq]
  · exact hs.A_factorial_bound e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h one_le_I_one, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, submatrix_2 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.unipotent_submonoid_and_eigenvector_separation
