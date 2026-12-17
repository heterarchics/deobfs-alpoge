module
public import Proofs.matrix_almost_commutes
public import Proofs.elliptic_modular_j_invariant

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace modular_forms_core.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : mat2_zmod_p p}

theorem is_special_mul (a : almost_commutes_with_matrix φ A) (b : almost_commutes_with_matrix φ B) : almost_commutes_with_matrix φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem is_special_inv (n : φ ≠ 0) (d : IsUnit A.det) (a : almost_commutes_with_matrix φ A) : almost_commutes_with_matrix φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem is_special_neg (a : almost_commutes_with_matrix φ A) : almost_commutes_with_matrix φ (-A) := a.imp fun c h => by simp [h]
theorem is_special_scalar_eigenvalue (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : almost_commutes_with_matrix φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, matrix_eq_iff_entrywise_eq, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem sum_inverse_sqrt_bound (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
  suffices h : ∀ s : Finset ℕ, 0 ∉ s → ∑ m ∈ s, 1 / √m ≤ 2 * √s.card by
    rw [← sum_erase s (a := 0) (by simp)]
    refine (h _ (by simp)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    gcongr; exact erase_subset _ _
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    intro z
    have n : a ∉ s := fun c => (h a c).false
    have c : (insert a s).card ≤ a := (card_le_card fun x hx => mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => z (e ▸ hx),
      (mem_insert.1 hx).elim le_of_eq fun e => (h x e).le⟩).trans (by simp)
    have := ih fun e => z (mem_insert_of_mem e)
    rw [card_insert_of_notMem n] at c ⊢
    rw [sum_insert n]
    have r : 0 < √(s.card + 1 : ℕ) := by positivity
    have k : 1 / √a ≤ 1 / √(s.card + 1 : ℕ) := by gcongr
    refine (add_le_add (k.trans ((div_le_iff₀ r).2 ?_)) this).trans_eq (sub_add_cancel _ _)
    have e1 : √(s.card + 1 : ℕ) ^ 2 = s.card + 1 := by rw [sq_sqrt (by positivity)]; simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card), sq_nonneg (√(s.card + 1 : ℕ) - √s.card)]

def multiplicative_submultiplicative (φ M : mat2_zmod_p p) (b : Bool) (X : int_matrix_2x2) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ almost_commutes_with_matrix φ (M⁻¹ * subgroup_map p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * subgroup_map p X = c • φ

theorem norm_phi_properties (φ : mat2_zmod_p p) : 1 ≤ determinant_weight φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = determinant_weight φ ^ 2 ∧
    (p : ℝ) = determinant_weight φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = determinant_weight φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [determinant_weight, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem main_counting_bound_elliptic_curve_valuation_approximation {M : mat2_zmod_p p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ is_orthogonal_family U A → almost_commutes_with_matrix φ A)
    (h2 : φ.det = 0 → ∀ A, is_orthogonal_family U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : no_nontrivial_self_pairs τ) : ∃ (b : Bool) (m : ℕ),
    wt_sum (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (map_scalar_mult M 1 U) τ τ' ≤ 24 + 12 * determinant_weight φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, primitive X ∧ perm_preserves_agreement_sets X τ τ' ∧ multiplicative_submultiplicative φ M b X m) := by
  by_cases ex : ∃ X, perm_preserves_agreement_sets X τ τ'
  swap
  · exact ⟨true, 0, (count_zero_when_no_relation (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.exists_relation_with ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := eventually_bounded_by_upper (i := if φ.det = 0 then 3 else 2) (U := map_scalar_mult M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := norm_phi_properties φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : subgroup_map p X = M * (M⁻¹ * subgroup_map p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * subgroup_map p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, reduction_mod_N_preserves_det, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [pm_identity, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [mem_image_iff_preimage_mem (U := U) hM.ne_zero (show (1 : mat2_zmod_p p).det ≠ 0 by simp),
    double_coset_invariant (U := U) hM.ne_zero (show (1 : mat2_zmod_p p).det ≠ 0 by simp)] at k
  generalize wt_sum _ _ (map_scalar_mult M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < determinant_weight φ := by linarith
  have a1 : 6 / (√n / determinant_weight φ) = 6 * determinant_weight φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * determinant_weight φ / p) = 6 * determinant_weight φ * (1 / √n) := fun z => by rw [ev_negation_identity, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * determinant_weight φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * determinant_weight φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [ev_negation_identity]; exact pow_le_pow_right₀ q_bracket_bound (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ is_orthogonal_family U (M⁻¹ * subgroup_map p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at ev_negation_identity
      have a_le_t_minus_invR_times_J_with_Q : 6 / (√(p * m : ℕ) * determinant_weight φ / p) = 6 * determinant_weight φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), ev_negation_identity, show determinant_weight φ ^ 4 = (determinant_weight φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have ackermann_bound_by_A : 0 ≤ 6 * determinant_weight φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, a_le_t_minus_invR_times_J_with_Q] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * determinant_weight φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [ev_negation_identity]; exact pow_le_pow_right₀ q_bracket_bound (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : almost_commutes_with_matrix φ (M⁻¹ * subgroup_map p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have iterate_ack_four_le_ack_six : is_orthogonal_family U (M⁻¹ * subgroup_map p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (iterate_ack_four_le_ack_six y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem as_sup {X : int_matrix_2x2} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : sup_value p X = m := by
  rw [sup_value, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem uniqueness_of_reduction (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : no_nontrivial_self_pairs τ) (ce : squarefree_det_condition p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio s) (e' : σ' (modular_j_invariant_ratio τ) = modular_j_invariant_ratio s') {M M' : mat2_zmod_p p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : int_matrix_2x2} {b m} (pr : primitive X) (h_annihilator : primitive X') (h : perm_preserves_agreement_sets X τ s) (h' : perm_preserves_agreement_sets X' τ s') (a : multiplicative_submultiplicative φ M b X m)
    (a' : multiplicative_submultiplicative φ M' b X' m) : modular_j_invariant_ratio s = modular_j_invariant_ratio s' ∧ (s = s' → almost_commutes_with_matrix φ (M⁻¹ * M')) := by
  have cm := relation_trans_composition h' (relation_adjugate_swap h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, simple_weierstrass_curve, d, d'⟩ : ∃ (W : int_matrix_2x2) (k : ℕ), perm_preserves_agreement_sets W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : mat2_zmod_p p} {X}, IsUnit M.det → multiplicative_submultiplicative φ M false X m → subgroup_map p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [matrix_eq_iff_entrywise_eq, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (subgroup_map p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, period_matrix_col0, -, between_points_inequality⟩ := D.scaled_difference (l := p) cm (by rw [cast_zmod_mul, reduction_mod_N_preserves_adjugate]; exact D.T_r_determine_point n (z hM' a') (z hM a))
      refine ⟨W, 1, period_matrix_col0, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← between_points_inequality, det_mul, D.adjugate_det_eq_det_elliptic_equivalence_adjugate, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.adjugate_det_eq_det_elliptic_equivalence_adjugate, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, derivation_pair_in_closure, total_scale⟩ := D.exists_relation_with hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le total_scale.1.le
    have eqn_to_divisor := D.det_divisibility_under_equivalence (D.preservation_of_property_under_equivalence c h) derivation_pair_in_closure total_scale hW
    rw [hz, simple_weierstrass_curve] at eqn_to_divisor
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.adjugate_preserves pr) h_annihilator derivation_pair_in_closure
      (relation_adjugate_swap h) h' total_scale).2
    rw [as_sup (D.adjugate_det_eq_det_elliptic_equivalence_adjugate.trans d) a.1, as_sup d' a.1, as_sup (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast eqn_to_divisor))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.j_invariant_cubed_formula total_scale (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : subgroup_map p X' = subgroup_map p X ∨ subgroup_map p X' = -subgroup_map p X := (D.weighted_by_measure c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, eval_mv_poly_map⟩ := a'
      have eval_mv_poly_map : subgroup_map p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← eval_mv_poly_map, mul_nonsing_inv_cancel_left _ _ hM']
      have residual_vector : y ≠ 0 := fun z => D.implies_mod_l_nonzero h_annihilator (by rw [eval_mv_poly_map, z, zero_smul])
      have generator_difference : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * subgroup_map p X') := by rw [eval_mv_poly_map, Matrix.mul_smul, inv_smul_smul₀ residual_vector, Matrix.mul_assoc]
      rcases sg with z | z
      · exact is_special_scalar_eigenvalue t generator_difference (by rw [this, z, ex, smul_smul])
      · exact is_special_scalar_eigenvalue t generator_difference (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (subgroup_map p X').det := by
        rw [reduction_mod_N_preserves_det, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := is_special_mul (show almost_commutes_with_matrix φ (M⁻¹ * subgroup_map p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact is_special_neg a.2.2)
        (is_special_inv n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem matrix_sign_uniqueness (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) {σ : ℂ ≃+* ℂ} {P P' Q Q' : dual_pair_separation} {M M' : mat2_zmod_p p} (c : no_nontrivial_self_pairs P.τ)
    (a : uniform_shift_bound_section_bundle_quotient σ P P' p M) (b : uniform_shift_bound_section_bundle_quotient σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, C0prime_lower_bound, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.identity_equivalence _) (D.sigma_tau_consistency a) (D.sigma_tau_consistency b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.weighted_by_measure (D.transport_under_sigma hC c (D.sigma_tau_consistency a)) (D.squarefree_det_implies (by simp)) (D.identity_equivalence _) (e' ▸ x1) C0prime_lower_bound with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [subgroup_map] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show subgroup_map p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [subgroup_map, eq_comm, or_comm] using x

end
end modular_forms_core.I
