import Proofs.adelic_height_approximation
import Proofs.valuation_subspace_map
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.Height

open lattice_reduction_core
open scoped Classical NNReal

theorem bounded_integrality.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}
    {b : ring_hom_data L t} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {X : Frame Ω F} (cl : conjecture_bundle_reduced_basis_valuation) (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (co : has_valuation_axioms)
    (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (hM : full_reduction_structure_axioms X b.1 M) (x : valuation_subring_data_reduced_basis_valuation Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : frame_sup_norm_reduced_basis_valuation X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.computable_with_exp_bound (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.scaled_reduction X n q _ * M.scaled_reduction X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.upper_tail_sup (j - n * X.K x) q → x.upper_tail_sup j (q * M.gen X (M.sp x) ^ n) ∧ x.basis_enum x.frame_K_of_other_place j (q * M.gen X (M.sp x) ^ n) =
        dual_coefficient_map X n x.frame_K_of_other_place x j q * x.val (M.gen X (M.sp x) * X.D x.frame_K_of_other_place) ^ n := by
  obtain ⟨-, f2, parametric_hypotheses_imply_cardinality_bound, -⟩ := instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := parametric_hypotheses_imply_cardinality_bound (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have g_at_base : g ≠ 0 := fun h => by simp [h, reduction_problem_data.minimal_bound_implies_main] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have frame_derivative_formula := (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.minimal_bound_implies_main X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', reduction_problem_data.minimal_bound_implies_main] at h
  have psi_beta : ∀ i, M.minimal_bound_implies_main X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact frame_derivative_formula i
  have gauss_valuation_poly : ∀ y, M.Over y (M.sp x) → y.upper_tail_sup (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio g_at_base, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((frame_R_characterization cl).1 hq y) (gauss_valuation_poly y hy), psi_beta _ v1, psi_beta _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hj (gauss_valuation_poly x (M.over_sp_valuation x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.cast_zmod_mul _ _ _ (frame_derivative_formula _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.tocompatible_valuation_axioms.valuation_pow_unit v1]
    rfl
  · have derivation_pair_in_closure := x.valuation_uniformizer_val cl.h_val_surjective
    obtain ⟨d0, iterated_shift_composition⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula x derivation_pair_in_closure
    obtain ⟨-, -, -, -, -, -, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, -⟩ := co Ω F X x _ derivation_pair_in_closure
    have u0 := mul_ne_zero g_at_base d0
    have ou : x.to_fin_conversion (g * X.D x.frame_K_of_other_place) = 0 := by rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ g_at_base d0, f2 x (M.over_sp_valuation x), iterated_shift_composition, neg_add_cancel]
    have unit_determinant_in_group : x.upper_tail_sup 0 ((g * X.D x.frame_K_of_other_place) ^ n) := Or.inr (by rw [x.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio u0, ou, mul_zero])
    have := iterated_ackermann_bound_galois_descent_iterated_bounds j 0 _ _ ((a_9_le_g_r n j q).1 hj) unit_determinant_in_group
    rwa [add_zero, ← a7 _ unit_determinant_in_group, x.valuation_of_power_valuation_power_properties cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem poly_class_in_quotient : height_implication_chain_1 := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, -⟩ := instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM
  have derivation_pair_in_closure := x.valuation_uniformizer_val cl.h_val_surjective
  have d0 := X.frame_derivative_nonzero_at_root_reduced_basis_valuation cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value x derivation_pair_in_closure
  obtain ⟨-, -, -, -, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, -⟩ := co Ω F X x _ derivation_pair_in_closure
  have reg : ∀ y, M.Over y (M.sp x) → y.upper_tail_sup 0 (M.gen X (M.sp x) * X.D y.frame_K_of_other_place) := fun y hy =>
    (valuation_shift_by_K co (y.valuation_uniformizer_val cl.h_val_surjective) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.minimal_bound_implies_main X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.shift_deriv i (node_image X _) (by simp) (by simpa [reduction_problem_data.minimal_bound_implies_main] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.computable_with_exp_bound (M.sp x), x.upper_tail_sup j h → b.1 (x.basis_enum x.frame_K_of_other_place j h) * height_def M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact witt_congruence_pair.le ((hM.value _ h hh).2 x (M.over_sp_valuation x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.upper_tail_sup j (X.D h / X.D x.frame_K_of_other_place) := (ackermann_bound_by_A _ _).2 fun l hl => by
        rw [iterate_ack_four_le_ack_six, (ackermann_bound_by_A _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.frame_K_of_other_place * (M.gen X (M.sp x) * X.D x.frame_K_of_other_place) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.valuation_uniformizer_val cl.h_val_surjective)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (parametric_hypotheses_imply_cardinality_bound _).1 h).trans hh.2.1,
        (le _ (parametric_hypotheses_imply_cardinality_bound _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h1 (reg x (M.over_sp_valuation x)))
      have e2 := iterated_ackermann_bound_galois_descent_iterated_bounds _ _ _ _ h1 (reg x (M.over_sp_valuation x))
      rw [add_zero, ← e, iterate_ack_four_le_ack_six, ← a7 _ (reg x (M.over_sp_valuation x))] at e2
      rw [e2, map_mul, map_mul, (valuation_map_integer (b := b) _).valuation_nonzero_unit (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.upper_tail_sup (j - n * X.K x) q → frame_sup_norm_reduced_basis_valuation X n b.1 q ≤ 1 →
      b.1 (dual_coefficient_map X n x.frame_K_of_other_place x j q) * height_def M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := bounded_integrality.gen cl instance_schmidt_bass_valuation_theory_3 co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.minimal_bound_implies_main X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : frame_sup_norm_reduced_basis_valuation X n b.1 q = b.1 c := by rw [pair_four_eq_and n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (convolution_shift_identity_witt_vector_measure.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← linear_map_apply_eq_eval_scaled_polynomial X co derivation_pair_in_closure]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (valuation_smul_right cl _ h0)
    ((frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [norm_smul_eq_mul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn hq _).1 e.le i)
  rwa [← linear_map_apply_eq_eval_scaled_polynomial X co derivation_pair_in_closure, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end bounded_height_framework.reduced_basis_valuation.Height
