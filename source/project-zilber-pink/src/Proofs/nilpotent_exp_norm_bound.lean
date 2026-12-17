import Proofs.spectral_projection_decomposition

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Finset IsUltrametricDist
open IsNilpotent (exp)
open lie_adjugation_intertwining (abs_val_le_pow is_symplectic_form top_divides_y0 unitary_condition)
open A (ball_norm_equivalence matrix_vector_norm_submultiplicative contraction_matrix_vector_bound ad_L_norm_bound norm_sub_le_max norm_add_le_of_norm_le mem_ad_stabilizer_iff adjoin_kernel_preservation projection_fixes_V projection_maps_into_V projection_adjoint_identity ramsey_countable_set_all)
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {a x : vec_2 n ℚ_[l]} {g N N' : sq_matrix n ℚ_[l]} {t : ℚ_[l]}

theorem power_difference_bound_unit_norm_integrality (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact norm_add_le_of_norm_le ((coordinate_cell a _).trans i) (fiber_norm_scaling (pow_mem (S := ramsey_countable_set_all n l) b j) _)
theorem nilpotent_power_vanishes_unit_norm_integrality (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem ex_eq_ad_exp (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (nilpotent_power_vanishes_unit_norm_integrality (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem ex_norm_bounded (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → sq_matrix n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have height_zero_real := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, p_adic_norm_of_coprime_nat fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem trace_norm_lt_one_implies_x_small (d : ‖(transpose_relation L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(transpose_relation L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← ring_hom_map_identity_matrix (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (nat_le_pow_T zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := contraction_matrix_vector_bound a (transpose_relation L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), ad_trace_bilinear_form]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem trace_norm_bound_from_power (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := hensel_lemma_holds ((nat_le_pow_T zero_le_one).1 h) ((matrix_norm_lt_iff_entries_lt one_pos).1 h')

theorem conjugation_separation_existence (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (is : nilpotent_element_existence_valuation_integrality_spectral) : conjugation_separation := by
  rintro n L l _ ⟨J, left_kernel_of_one_minus_eps⟩ ln d a π V g s t pj le_add_dup bilinear_form_g_invariance global_lift_condition fx real_span_lie t_is_divisible_by_p
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have partition_block_mapped : n < l := by omega
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition, prime_bound_3⟩ := proj one_point_to_k left_kernel_of_one_minus_eps t bilinear_form_g_invariance (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have kappa_injective : ∀ x : vec_2 n ℚ_[l], (∀ y, y ⬝ᵥ transpose_relation L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (M_nonsingular left_kernel_of_one_minus_eps) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := ad_H_is_diagonalizable π (ext_of_mulVec_single fun i => sub_eq_zero.1 (kappa_injective _ fun y => by
    have e := fun x => projection_fixes_V pj (mem_ad_stabilizer_iff.1 le_add_dup _ (projection_maps_into_V pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← projection_adjoint_identity pj, ← projection_adjoint_identity pj, sub_eq_zero, ← neg_inj, ← ad_skew_orthogonality, ← ad_skew_orthogonality,
      ← projection_adjoint_identity pj, e]))
  have q : good_pair_structure_good_pair_approximation L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(ball_norm_equivalence zero_le_one).2 ((coordinate_cell p1 _).trans ((ball_norm_equivalence zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, two_pow_le_ack_three, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact projection_maps_into_V pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [projection_fixes_V pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, pow_four_le_two_pow x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, y0_in_domain_X, one_le_y_x⟩ := is n L l ⟨J, left_kernel_of_one_minus_eps⟩ partition_block_mapped d _ _ q (by_contra fun e => t_is_divisible_by_p fun x m => by
    have m' := projection_maps_into_V q x
    rw [← mulVec_mulVec, projection_fixes_V pj m] at m'
    refine ⟨_, ⟨m'.1, kappa_injective (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ prime_bound_3 x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (ad_H_is_diagonalizable _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← projection_fixes_V q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨mem_ad_stabilizer_iff.1 le_add_dup _ m'.1, f⟩, ← projection_adjoint_identity q, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, ← ad_skew_orthogonality,
      A.mem_proj_second_iff.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (projection_maps_into_V q y)), zero_dotProduct])
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 y0_in_domain_X
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [ad_smul_linear_bilinear_symplectic_bounds]; exact one_le_y_x.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 y0_in_domain_X)
  have n1 := (ad_L_norm_bound (L := L) Z).trans power_p_minus_one_in_closure.le
  have inv_apply_2 : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (total_scale.smul t).exp_neg_mul_exp_self
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [ex_eq_ad_exp total_scale]; exact (ex_norm_bounded partition_block_mapped e fun k => pow_mem (S := ramsey_countable_set_all n l) n1 k).trans_eq (mul_one _)
  have drop_prefix_x : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) integer_matrix_one.1, by
      have b := extract_witness_from_existential_bounded_field_degree_framework _ ((norm_neg _).trans_le (drop_prefix_x c))
      rw [ad_smul_linear_bilinear_symplectic_bounds]
      refine ⟨total_scale.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (inv_apply_2 _)]
      refine ⟨(ball_norm_equivalence (by positivity)).2 (extract_witness_from_existential_bounded_field_degree_framework _ (drop_prefix_x c)), (ball_norm_equivalence (by positivity)).2 b, (ball_norm_equivalence zero_le_one).2 ?_, fun k' => k ((ball_norm_equivalence zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, ex_eq_ad_exp total_scale, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (bilinear_form_g_invariance.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, inv_apply_2]
      refine (fiber_norm_scaling ((ball_norm_equivalence zero_le_one).1 bilinear_form_g_invariance.2.1) _).trans (norm_add_le_of_norm_le (ramsey_countable_set_all n l).one_mem ((norm_mul_le_of_le b (ex_norm_bounded partition_block_mapped (drop_prefix_x c) fun k =>
        (power_difference_bound_unit_norm_integrality ((ad_L_norm_bound _).trans ((contraction_matrix_vector_bound ((ball_norm_equivalence zero_le_one).1 bilinear_form_g_invariance.2.1) _).trans power_p_minus_one_in_closure.le)) n1 k).trans (le_trans ?_ hecke_Hv_satisfies_condition))).trans_eq ?_))
      · have := matrix_vector_norm_submultiplicative ((g - 1) * P) Z
        rw [power_p_minus_one_in_closure, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from integer_matrix_one.2, sub_mulVec, one_mulVec] at this
        rw [← ad_subtractive_simultaneous_diagonalization_lie]
        exact (ad_L_norm_bound _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact y0_in_domain_X (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 global_lift_condition.1.1), ← mul_assoc, ad_subtractive_simultaneous_diagonalization_lie, sub_mul, ← global_lift_condition.1.2]
    refine (fiber_norm_scaling ((ball_norm_equivalence zero_le_one).1 global_lift_condition.2.2) _).trans_lt ((matrix_norm_lt_iff_entries_lt one_pos).2 fun i j => ?_)
    have := bilinear_form_coefficient_bound (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (nat_le_pow_T zero_le_one).1 (e c) i j using 2
        simp only [ex_eq_ad_exp total_scale, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ height_zero_real).1 this).trans_lt height_one_real
  obtain ⟨x₀, ⟨-, x1⟩, c0_prime_bound⟩ := real_span_lie Z trivial
  rw [pow_zero, one_mul] at c0_prime_bound
  replace c0_prime_bound := c0_prime_bound.trans_lt (trace_norm_lt_one_implies_x_small d fun y e => trace_norm_bound_from_power ((coordinate_cell ((ad_L_norm_bound y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (coordinate_cell ((ad_L_norm_bound y).trans e) _).trans_lt e1))
  have n0_times_c0_cubed_bound : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (ad_L_norm_bound _).trans (sub_sub_cancel Z x₀ ▸ norm_sub_le_max power_p_minus_one_in_closure.le c0_prime_bound.le)
  have delta_le_v0_times_two_pow_T := power_difference_bound_unit_norm_integrality n1 n0_times_c0_cubed_bound (n + 1 + 1)
  rw [nilpotent_power_vanishes_unit_norm_integrality total_scale, zero_sub, norm_neg, ← ad_subtractive_simultaneous_diagonalization_lie] at delta_le_v0_times_two_pow_T
  obtain ⟨E, Q, q_bracket_bound, pm_identity, -, ev_negation_identity, -⟩ := spectral_projection_decomposition t
  have n_is_positive_choice_cardinality_bounds := trace_norm_lt_one_implies_x_small (x := x₀) d fun y e => by
    have one_le_y_x := (ad_L_norm_bound (L := L) _).trans ((contraction_matrix_vector_bound q_bracket_bound y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← ad_antisymmetry_lie_algebra_adjoint_properties, adjoin_kernel_preservation (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, pm_identity, zero_mulVec]), ad_zero_simultaneous_diagonalization_lie])
    rw [← ad_trace_bilinear_form, ← one_mulVec y, ← ev_negation_identity, add_mulVec, add_dotProduct, ← mulVec_mulVec, ad_skew_orthogonality, A.mem_proj_second_iff.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, ad_trace_bilinear_form]
    refine trace_norm_bound_from_power ((coordinate_cell one_le_y_x _).trans n0_times_c0_cubed_bound) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (coordinate_cell (pow_mem (S := ramsey_countable_set_all _ l) one_le_y_x _) _).trans_lt ((delta_le_v0_times_two_pow_T.trans (ad_L_norm_bound _)).trans_lt c0_prime_bound)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt c0_prime_bound n_is_positive_choice_cardinality_bounds)).ne (by rw [sub_add_cancel, power_p_minus_one_in_closure])
end almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
