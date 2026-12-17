import Proofs.submodule_projection_properties
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
import Proofs.eigenvalue_vector_height
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open NormedSpace (exp)
open W (irreducibility_and_nonzero symplectic_structure over_morphism_component_properties integrality_conditions_main denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open matrix_quadratic_form_bounds (matrix_over toR int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J)
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : vec_2 D.n ℝ} {l l' : sq_matrix D.n ℚ} {g : ℕ}
variable (s : algebra_homomorphism_data D l' H φ z)
include s
omit s
theorem opaque_theorem_hypothesis_g_conclusion (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (scalar_mul_preserves_valuation : bounded_integer_orthogonality_property) (coefficient_true_branch : hypothesis_c_matrix_determinant_diophantine_approximation) : hypothesis_g := fun q' n g q => by
  obtain ⟨c₁, coefficient_true_branch⟩ := coefficient_true_branch n
  obtain ⟨c₂, matrix_entry_bound_conjTranspose⟩ := U.eigenvalue_vector_existence w scalar_mul_preserves_valuation n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B bounded_of_succ s d C l' H φ z f i _ dl S ⟨o, approx_zero_diophantine_approximation_main_3, one_le_I_one, h_diff_2⟩ k => ?_⟩
  have h := homomorphism_from_structured_data S k
  have fx : ∀ y ∈ H.X, map_to_real_x φ *ᵥ y + z ∈ symplectic_structure D (over_morphism_component_properties l') := fun y m => S.g_S_bound.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := subring_membership_via_conjugation S f, subring_membership_via_conjugation S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have mu_prime_at_base : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have A_succ2_E1 : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using bounded_of_succ))
  generalize ∏ i, e i = E at hR mu_prime_at_base A_succ2_E1
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have nat_poly_bound_growth_bound_predicates : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have bound_iterated : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := C.exists_commute
  obtain ⟨y, one_le_y_x, y2, -⟩ := coefficient_true_branch D B bounded_of_succ s d B l' _ i dl (fx _ zero_mem_V)
  obtain ⟨v, a, a1, a2⟩ := matrix_entry_bound_conjTranspose D B bounded_of_succ s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone C.inv.2.2.1 le_add_self, (f one_le_y_x).2⟩, i, transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone dl le_add_self, one_le_y_x.2⟩) (transfer_data_structure_weight_decomposition_proximity.monotone_T_centralizer_extension_2 y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : vec_2 D.n ℝ →ₗ[ℝ] matrix_over g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds A = (E : ℝ) • ρ (int_to_real_matrix_map (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, int_matrix_to_real_matrix_quadratic_form_bounds, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, over_morphism_component_properties l *ᵥ u = u → over_morphism_component_properties l' *ᵥ u = u → int_matrix_to_real_matrix_quadratic_form_bounds (A j) * ρ u = ρ u * int_matrix_to_real_matrix_quadratic_form_bounds (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show threshold_count D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have gamma_in_level3_implies : ∀ M N : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds M * int_matrix_to_real_matrix_quadratic_form_bounds N = int_matrix_to_real_matrix_quadratic_form_bounds N * int_matrix_to_real_matrix_quadratic_form_bounds M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have complex_norm_bound : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => gamma_in_level3_implies _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((total_scale M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, evaluation_norm_bound D (map_to_real_x φ *ᵥ y + z) (map_to_real_x φ *ᵥ v) = q' * evaluation_norm_bound H y v := fun y v => by
    rw [evaluation_norm_bound, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (map_to_real_x φ)ᵀ * D.real_quadratic_operator (map_to_real_x φ *ᵥ y + z) * map_to_real_x φ = _ from h.neg_j_times_tau y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, nat_poly_bound_growth_bound_predicates (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, mu_prime_at_base, A_succ2_E1.trans (nat_poly_bound_growth_bound_predicates (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (scaling_factor_positive_cone_pullback_descent S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) integer_matrix_one)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, bracket_mul_vec_commute_phi⟩).2 fun j => alpha_x_zero_iff_orthogonal S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(power_p_minus_one_in_closure _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast mu_prime_at_base.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (h_diff_2 i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [linear_map_composition_identity_cone_pullback_descent, ← intertwine_mat_vec (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 mu_prime_at_base.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(total_scale M m).1.trans (Nat.cast_le.2 (bound_iterated.trans (nat_poly_bound_growth_bound_predicates (by omega)))), (total_scale M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(total_scale M m).2.2.1 N t, complex_norm_bound M m j], fun x _ => linear_map_composition_identity_cone_pullback_descent r x ▸ (total_scale M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := integer_matrix_trace_identity (A := A j) (by
      rw [A1, anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => linear_map_composition_identity_cone_pullback_descent r x ▸ cm j _ (f1 x) (l_fixes_vector_c x)⟩
    · have t := ((C.main_result_step_one y (f one_le_y_x) _ (a1 j).1.1.2).2 ((a2 y ⟨(f one_le_y_x).2, one_le_y_x.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left A_succ2_E1 2) (Nat.mul_le_mul bound_iterated
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (nat_poly_bound_growth_bound_predicates (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(complex_norm_bound N t j).symm, gamma_in_level3_implies _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [linear_map_composition_identity_cone_pullback_descent]
    exact (power_p_minus_one_in_closure _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [linear_map_composition_identity_cone_pullback_descent, mulVecLin_apply, (C.main_result_step_one _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, intertwine_mat_vec (h.intertwining_ad_shifted y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [linear_map_composition_identity_cone_pullback_descent]
    refine ((C.main_result_step_one _ (f (fx y m.1)) _ (f1 _)).2 (by rw [intertwine_mat_vec (h.intertwining_ad_shifted y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension m.1 u)
    exact_mod_cast (Nat.mul_le_mul bound_iterated (transfer_data_structure_weight_decomposition_proximity.power_ge_self _ B)).trans ((pow_add _ _ _).ge.trans (nat_poly_bound_growth_bound_predicates (by omega)))
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
