import Proofs.big_o_matrix_congruence
import Proofs.integer_adjugate_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem diag_self {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem sum_deriv_f_eval {T : ℕ → sq_matrix n ℚ_[l]} {X} (h : ∀ j, abs_val_le_pow (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => diag_self fun j => h j a b
theorem cauchy_matrix_sequence_has_limit {T : ℕ → sq_matrix n ℚ_[l]} (h : ∀ i j, i ≤ j → abs_val_le_pow (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, abs_val_le_pow (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem existence_of_l_adic_element_result : existence_of_l_adic_element := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ two_pow_le_ack_three mk span_of_algebra_map_image l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, OpSubgroupStructure p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 two_pow_le_ack_three.ne).mul_left (co.pow_left j)⟩
  have coordinate_cell : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (padic_norm_monotone_under_divisibility (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : sq_matrix D.n ℤ →+* sq_matrix D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', OpSubgroupStructure p M → OpSubgroupStructure p M' → M ∣ M' → lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (zmod_matrix_equiv_iff a.1).1 ((span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => valuation_rank_monotone (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (coordinate_cell i)
  obtain ⟨W, hW⟩ := cauchy_matrix_sequence_has_limit c1
  obtain ⟨W', hW'⟩ := cauchy_matrix_sequence_has_limit (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (valuation_rank_negation (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := sum_deriv_f_eval hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := sum_deriv_f_eval fun j => valuation_rank_monotone (v := p_adic_val l) ((R.lim σ γ mk l).2 _ (lv j).1) (coordinate_cell j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (sum_deriv_f_eval hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : sq_matrix D.n ℚ_[l]} {A}, abs_val_le_pow (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → abs_val_le_pow 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ lifting_condition_integrality_embedding_bounded.add (v := p_adic_val l) h (bi A)
  have q := fun j => group_G_membership.1 (Q_D_maps_to_G_over_Qp ((mem_set_iff_norm_and_coprime three_pos dvd_rfl).1 ⟨_, (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → sq_matrix D.n ℚ_[l]} {X} (z : vec_2 D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (derivation_extension_composed (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (sum_deriv_f_eval fun j => ?_)), fun z h => weight_decomposition_proximity.structure_good_function.span_rational_lattice_le_submodule (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : OpSubgroupStructure p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [normalized_eval_congruence m.1, Padic.norm_p, inv_pow]
    have := (lifting_condition_integrality_embedding_bounded.add (v := p_adic_val l) (s ▸ hW _) (valuation_rank_monotone (cg _ _ u u' (dvd_mul_right _ _)) ((coordinate_cell _).trans_eq s))).add
      (valuation_rank_negation (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := span_of_algebra_map_image.frob.2.2.2.2.2.2.2 _ (lv j)
    have := valuation_rank_negation (valuation_rank_monotone (coprime_norm_bound ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (coordinate_cell j))
    rw [map_subst_commutes, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => diag_self fun j => le_trans (le_of_eq ?_) ((weight_decomposition_proximity.structure_good_function.Q_to_B (span_of_algebra_map_image.fix _ (lv j) z h s)).trans (coordinate_cell j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, weight_decomposition_proximity.structure_good_function.evaluate_over_D]
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
