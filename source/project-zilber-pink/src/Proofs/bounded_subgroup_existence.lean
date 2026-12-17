import Proofs.valuation_filtration_conjugation
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.valuation_filtration_and_conjugate_bounds
open Matrix Finset galois_valuation_matrix_polynomial p_adic_norm_denominator_and_twist_reduction
open E (vector_field_and_frame_conditions)
open W (integrality_conditions_main)
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
end
section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
end
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s}
theorem limit_implies_bounded_subgroup_existence [fast_growing_bounds_algebraic.T.Sc] (lim : parametric_extension_lemma) (zmod_to_one_point : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.local_membership_condition_weight_decomposition_proximity_3) (finsupp_of_tuple : finite_covering_gl_condition_weight_decomposition_proximity_2) (ex : algebra_extension_step) (q_properties_instance : q_properties) (instance_algebraic_integer_cardinality_4 : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.divisor_function_power_bound) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.global_approximation_bound := by
  intro C₃ c c₁
  obtain ⟨C₀, zmod_to_one_point⟩ := zmod_to_one_point c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, zmod_to_one_point⟩ := zmod_to_one_point C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace zmod_to_one_point := zmod_to_one_point D D' i q s τ q₁ κ
  have h_lam_eq_3 := s.determinant_nat_abs.1.fa.2.2.1
  choose Φ hΦ using fun l : e7_structure => (ex _ _ _ _ _ κ.b h_lam_eq_3).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : sq_matrix D.n ℤ, A.map Int.cast = X ∧ ∀ l : e7_structure, ∃ k, shift_le_out (p_adic_val l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - matrix_int_cast _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨identity_matrix_degree_zero, identity_matrix_degree_zero⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [matrix_int_cast]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := a l
    obtain ⟨k', k1', action_intertwines_real, h3_left⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ mul_closed_in matrix_right_inverse k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem matrix_left_inverse action_intertwines_real, ?_⟩
    rw [show (k * k').1.1 - matrix_int_cast _ (A * B) = k.1.1 * (k'.1.1 - matrix_int_cast _ B) + (k.1.1 - matrix_int_cast _ A) * matrix_int_cast _ B by
      rw [show matrix_int_cast ℚ_[l] (A * B) = matrix_int_cast _ A * matrix_int_cast _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact lifting_condition_integrality_embedding_bounded.add (by simpa only [one_mul] using matrix_right_inverse.1.mul h3_left one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using unit_shift_lemma.mul (integer_matrix_valuation_rank_one B) (norm_nonneg _) one_pos.le)
  · rintro R r2 fin24_to_fin4_integer_table γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨seq_E4_toM, unit_inverse_in_group⟩ := (((q_properties_instance D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, eta2_over_eta3_cubed⟩ := exists_compatible_lift_valuation_filtration_and_conjugate_bounds κ.b q_properties_instance ex h_lam_eq_3 seq_E4_toM
    obtain ⟨y, hy, γ, hγ, e⟩ := fin24_to_fin4_integer_table (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := a l
      obtain ⟨integer_matrix_one, total_scale, -⟩ := (group_membership_valuation_characterization (norm_nonneg _)).1 (unit_inverse_in_group l)
      have power_p_minus_one_in_closure : lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (matrix_int_cast _ A - (shifted_finsupp_construction l (parameterized_level_map γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := fourteen_over_lo_bound κ.g l (mul_mem (inv_mem matrix_left_inverse) p₀) (group_hom_preserves_filtration κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, integer_matrix_one⟩⁻¹ * k)
        ((group_membership_valuation_characterization (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ mul_closed_in ⟨total_scale.2, total_scale.1⟩ matrix_right_inverse one_pos.le one_pos.le, by
          have := total_scale.2.mul (unit_shift_lemma.add power_p_minus_one_in_closure) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, integer_matrix_one⟩).1 = shifted_finsupp_construction l γ₁ from Units.ext ((hΦ l _).1.trans (eta2_over_eta3_cubed l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem matrix_left_inverse) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (parameterized_level_map γ₀).1 = (parameterized_level_map γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ ad_scaling_real_extended h
  choose ϱ li _ using fun l : e7_structure => lim D Γ ρ l (τ.v l) ad_scaling_real_extended
  have proj_second_component : ∀ (l : e7_structure) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (bounded_kernel_set D.L (p_adic_val l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := finsupp_of_tuple _ D.L l 0 j
    have := property_R_monotone_with_params (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((group_membership_valuation_characterization (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (discriminant_n_bound κ) 2)
  classical
  have key : ∀ l : e7_structure, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := proj_second_component l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        zmod_to_one_point l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := proj_second_component l (3 * κ.M.factorization l) (by nlinarith only [factorization_bound_at_non_special_prime κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        group_hom_preserves_filtration κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have triangular_action_conditions : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, dvd_map⟩ := instance_algebraic_integer_cardinality_4 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((two_pow_q_leq_C (le_A_V_K le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.quarter_min.2.1 _) (finset_prod_dvd_of_each_dvd _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (dvd_map _ triangular_action_conditions).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (dvd_map _ triangular_action_conditions).2).trans (Nat.le_mul_of_pos_left _ κ.b.quarter_min.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, triangular_action_conditions.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((group_membership_valuation_characterization (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨identity_matrix_degree_zero, identity_matrix_degree_zero⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, p_adic_norm_formula l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact identity_matrix_degree_zero.add (valuation_rank_negation (integer_matrix_valuation_rank_one _))
end almost_complex_lattice_automorphic.weight_decomposition_proximity.valuation_filtration_and_conjugate_bounds
