import Proofs.path_valuation_finite_dim
import Proofs.lie_algebra_transfer_bounds
import Proofs.opaque_bound_implication
import Proofs.block_matrix_quadratic_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.L automorphic_transfer_framework.D
open almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups (threshold_count good_config_implies_basis main_structure_graded_algebra_evaluation_complex lie_algebra_basis_structure)
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR p_adic_condition)
open fast_growing_bounds_algebraic (pure_shimura_bounds_composite_structure)
open approximation_growth_bounds (E Le)
open good_triples_height.S (ad filter_mul_step proj_omega_action)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

theorem matrix_quadratic_form_transfer (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → p_adic_condition c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → p_adic_condition (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have matrix_right_inverse : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 w_of_WEx_identity
  refine ⟨matrix_bilinear_form_injective fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, w_of_EE_identity, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ W_cubed_zero a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (W_Ex_zero_if_EE_eigen (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le matrix_right_inverse) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem direct_sum_quadratic_bound (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : transfer_structure_congruence.is_product_embedding e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : gl_int E.n) y y', η.1 = transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e P.1 P'.1 → D.approximable_by_witness P c y → D'.approximable_by_witness P' c y' → 
      E.approximable_by_witness η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (transfer_structure_congruence.probability_x e y y') := by
  have k := matrix_quadratic_form_transfer (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, transfer_structure_congruence.probability_x e χ χ', k e _ _ _ e.surjective
    ((funext coprod_map_apply_eq_sum_elim : transfer_structure_congruence.probability_x e χ χ' ∘ e = _).symm ▸ ((cancellation_mod_three _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := coprod_map_surjective e u
  obtain ⟨v, v', rfl⟩ := coprod_map_surjective e v
  have t : ∀ (A : sq_matrix D.n ℝ) B, (transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, block_matrix_apply]
  rw [(funext coprod_map_apply_eq_sum_elim : transfer_structure_congruence.probability_x e u u' ∘ e = _), (funext coprod_map_apply_eq_sum_elim : transfer_structure_congruence.probability_x e v v' ∘ e = _), fromBlocks_mulVec, bilinear_deriv_lift, q,
    transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.pair_map_commutes _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, bilinear_deriv_lift, bilinear_form_antisymmetry_bounded_lattice_approximation, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties,
    transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, t]
  ring
theorem galois_representation_quadratic_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π} (h : main_structure_graded_algebra_evaluation_complex D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : gl_int D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ symm_implies g,
      p_adic_condition c₁ (matrix_quadratic_form_bounds.neg_j_times_tau τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.approximable_by_witness P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (fin_g_coproduct g × fin_g_coproduct g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := matrix_quadratic_form_transfer (Fin D.n) (fin_g_coproduct g × fin_g_coproduct g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := surjective_pairing_factorization h.tolie_algebra_basis_structure
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, threshold_count, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.sl2_det_approx _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.complexification_tensor_lift g).1 τ t).1)
  have j' : ∀ X : matrix_over g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [bilinear_deriv_lift, bilinear_form_antisymmetry_bounded_lattice_approximation, ad_trace_scaling h.tolie_algebra_basis_structure, ad_trace_scaling h.tolie_algebra_basis_structure, h.commutator_x, h.commutator_x, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from proj_second_component (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, transpose_equals_J_conjugate (h.coord_is_special _), J_transpose, matrix_quadratic_form_bounds.neg_j_times_tau, h.cast_to_complex τ t]
  rw [h.cast_to_complex τ t] at j
  generalize threshold_count ℝ b (π τ) = Y at *
  generalize threshold_count ℝ b (_ *ᵥ u) = A
  generalize threshold_count ℝ b (_ *ᵥ v) = B
  have matrix_right_inverse := congrArg (fun X => (A * (X * B)).trace) j
  have matrix_left_inverse := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at matrix_right_inverse matrix_left_inverse ⊢
  linear_combination (-(g : ℝ) - 1) * (matrix_right_inverse + matrix_left_inverse)

theorem sign_eq_of_iff_le_zero {n x : ℕ} (P : gl_int n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : pure_shimura_bounds_composite_structure (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem integer_poly_predicate_monotone {n x y : ℕ} {P : gl_int n} (h : pure_shimura_bounds_composite_structure x P) (l : x ≤ y) : pure_shimura_bounds_composite_structure y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem block_matrix_entry_bound_definable_cardinality_bounds {D D' E : data_bundle_almost_complex_lattice_automorphic} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : sq_matrix D.n ℤ} {B : sq_matrix D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_apply]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem master_result_conclusion (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) : valuation_bound_prop := by
  rintro g r ⟨D, transfer_structure_transfer_structure_and_integral_closure, E', _, π, e, s, p⟩ R hg ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  dsimp only at *
  have hR : approximation_growth_bounds.growth_param_conditions R := s1.1
  have pair_relation_def : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := matrix_quadratic_form_bounds.transform_inverse_bound_unconditional g (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g) (by unfold matrix_quadratic_form_bounds.N.truncated_composition_in_kernel; positivity) (E 1 R) (hR.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (good_triples_height.S.eight_times_le_E1 hR hg))
  rw [approximation_growth_bounds.E_add_cancel] at c1
  obtain ⟨P₁, q_bracket_bound, pm_identity⟩ := galois_representation_quadratic_bound a h c0
  have t := (fin_n_vector g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 3 l)
  have n1 : Le 0 (E 3 R) 1 := .rational_num_bound
  have shift_two : Le 0 (E 3 R) 2 := .rational_num_bound
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => approximation_growth_bounds.up (approximation_growth_bounds.approximate_function hR (l.mono o))
  have g1 : pure_shimura_bounds_composite_structure (E 9 R) P₁ := integer_poly_predicate_monotone (sign_eq_of_iff_le_zero (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := q_bracket_bound k i
    obtain ⟨Q, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := existence_bound_nat_param i p q
    rw [transfer_structure_congruence.def_family_of_subgroups.eval_single_eq_coeff] at k_times_Co_le
    have := (bounded_complex_number_property_holds_root_norm_and_integrality R (algebraMap ℚ ℂ (b i p q)) ⟨Q, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ k_times_Co_le).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (filter_mul_step (A s2.2.1.1).le_factorial (proj_omega_action (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := integer_poly_predicate_monotone u (approximation_growth_bounds.E_geq_R_monotone_lower_bound 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) := (filter_mul_step (ad (A hg) (A hg)) (ad (A hg) (A hg))).Le_antitone (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin transfer_structure_transfer_structure_and_integral_closure.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).Le_antitone (by simp)
  have nu := up (filter_mul_step (filter_mul_step (proj_omega_action (Le.le_of_le_R (j := 0) le_rfl) shift_two) (filter_mul_step (ad (filter_mul_step shift_two (A hg)) shift_two) (ad (proj_omega_action cg shift_two) n1))) (ad (proj_omega_action ce shift_two) n1)) (by norm_num)
  have m_divisible_by_three := approximation_growth_bounds.E_geq_R_monotone_lower_bound 3 R
  have k := fun c c0 => direct_sum_quadratic_bound a.G.f.sl2_det_approx p (c := c) c0 P₁ P ⟨transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e P₁.1 P.1, transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e P₁⁻¹.1 P⁻¹.1,
    by rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, P₁.mul_inv, P.mul_inv, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_one], by rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, P₁.inv_mul, P.inv_mul, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_one]⟩ (π (theta_series_lie_algebra.delta_i x.1)) x.2 rfl
  replace pm_identity := pm_identity _ t.1 (k₁ _ t).1
  have galois_gl_finite_fiber_3 := approximation_growth_bounds.E_geq_R_monotone_lower_bound 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (fin_g_coproduct g × fin_g_coproduct g) = y at *
  generalize Fintype.card (Fin transfer_structure_transfer_structure_and_integral_closure.n ⊕ Fin D.n) = z at *
  have Q_nonneg_diagonal : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have bad_prime_condition : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨block_matrix_entry_bound_definable_cardinality_bounds e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, block_matrix_entry_bound_definable_cardinality_bounds e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    shrinking_constant_preserves_property a (by positivity) ?_ (k _ c2 (shrinking_constant_preserves_property a c2 ?_ pm_identity) (shrinking_constant_preserves_property a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast m_divisible_by_three.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
