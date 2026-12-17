module
public import Proofs.det_valuation_elliptic_curves

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace modular_forms_core.H

theorem non_square_mod_prime_existence {n : ℕ} (h : Squarefree n) (n1 : n ≠ 1) (B : ℕ) : ∃ q > B, q.Prime ∧ ¬IsSquare ((n : ℤ) : ZMod q) := by
  obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd n1
  have co := Nat.coprime_of_squarefree_mul h
  have m0 : m ≠ 0 := right_ne_zero_of_mul h.ne_zero
  have := Fact.mk hl
  obtain ⟨k, r, drop_first_var_aeval, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : ∃ k r : ℕ, k ≠ 0 ∧ r.Coprime k ∧ r ≡ 1 [MOD 4 * m] ∧
      ∀ q, q % 4 = 1 → q ≡ r [MOD k] → jacobiSym l q = -1 := by
    by_cases e : l = 2
    · subst e
      obtain ⟨s, rfl⟩ := co.odd_of_left
      refine ⟨8, 1 + 4 * (2 * s + 1), by norm_num, Nat.Coprime.pow_right 3 (Nat.coprime_two_right.2 (by grind)),
        by simp [Nat.ModEq], fun q a b => ?_⟩
      rw [jacobiSym.mod_right' 2 (by grind), show q % (4 * 2) = 5 by unfold Nat.ModEq at b; omega]
      norm_num
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨r, r1, r2⟩ := Nat.chineseRemainder (n := l) (m := 4 * m)
      ((Nat.Coprime.pow_right 2 ((Nat.coprime_primes hl Nat.prime_two).2 e)).mul_right co) a.val 1
    have valuation_subalgebra_aeval : (r : ZMod l) = a := ((ZMod.natCast_eq_natCast_iff _ _ _).2 r1).trans (ZMod.natCast_zmod_val a)
    refine ⟨l, r, hl.ne_zero, (hl.coprime_iff_not_dvd.2 fun d => ha ?_).symm, r2, fun q a b => ?_⟩
    · rw [← valuation_subalgebra_aeval, (ZMod.natCast_eq_zero_iff _ _).2 d]; exact .zero
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hl.odd_of_ne_two e) a,
        ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 b, valuation_subalgebra_aeval]
      exact ha
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := Nat.forall_exists_prime_gt_and_modEq B (q := k * (4 * m)) (a := r) (by positivity)
    (ceiling_quotient_formula.mul_right (Nat.coprime_of_mul_modEq_one 1 (by simpa using degree_formula_local_embedding_approximation)))
  have a := (ev_negation_identity.of_mul_left k).trans degree_formula_local_embedding_approximation
  have b : q % 4 = 1 := a.of_mul_right m
  refine ⟨q, q_bracket_bound, pm_identity, ZMod.nonsquare_of_jacobiSym_eq_neg_one ?_⟩
  rw [Nat.cast_mul, jacobiSym.mul_left, unit_shift_lemma q b (ev_negation_identity.of_mul_right _), jacobiSym.mod_right' m (by grind), a,
    Nat.mod_eq_of_lt (by omega), jacobiSym.one_right, mul_one]

variable {p : ℕ} [Fact p.Prime] {φ A B : mat2_zmod_p p} {P Q : dual_pair_separation} {X : int_matrix_2x2}

theorem almost_commutes_with_matrix.mul (a : almost_commutes_with_matrix φ A) (b : almost_commutes_with_matrix φ B) : almost_commutes_with_matrix φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [mul_assoc, b, mul_smul_comm, ← mul_assoc, a, smul_mul_assoc, smul_smul, mul_assoc]⟩

theorem almost_commutes_with_matrix.adjugate_2 (n : φ ≠ 0) (d : A.det ≠ 0) (a : almost_commutes_with_matrix φ A) : almost_commutes_with_matrix φ A.adjugate := by
  obtain ⟨c, a⟩ := a
  have := congrArg (A.adjugate * · * A.adjugate) a
  simp only [← mul_assoc, adjugate_mul, mul_smul_comm, smul_mul_assoc, one_mul] at this
  rw [mul_assoc _ A, mul_adjugate, mul_smul_one, smul_comm, smul_right_inj d] at this
  refine ⟨c⁻¹, (eq_inv_smul_iff₀ fun z => n ?_).2 this.symm⟩
  rwa [z, zero_smul, ((isUnit_iff_isUnit_det A).2 d.isUnit).mul_right_eq_zero] at a

theorem almost_commutes_with_matrix.approx_scalar_family {k : ZMod p} (h : k ≠ 0) (a : almost_commutes_with_matrix φ (k • A)) : almost_commutes_with_matrix φ A :=
  a.imp fun c e => smul_right_injective _ h (by simpa [smul_comm k c] using e)

def def_det_divisibility_condition (φ A : mat2_zmod_p p) (D : ℤ) : Prop :=
  ¬(p : ℤ) ∣ D ∧ almost_commutes_with_matrix φ A ∨ φ.det = 0 ∧ (p : ℤ) ∣ D ∧ ¬(p : ℤ) ^ 2 ∣ D ∧ ∃ c : ZMod p, A = c • φ

theorem def_det_divisibility_condition.det (t : def_det_divisibility_condition φ A X.det) (h : 0 < X.det) : X.det = (if (p : ℤ) ∣ X.det then p else 1) * sup_value p X := by
  have hp := (Fact.out : p.Prime)
  have e := det_factorization_decomposition p h
  generalize X.det.natAbs.factorization p = a at e
  have n : ¬(p : ℤ) ∣ sup_value p X := mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.2 h.ne'))
  generalize sup_value p X = m at e n
  rw [e] at t ⊢
  obtain _ | _ | a := a
  · simp [n]
  · simp
  · have : (p : ℤ) ^ 2 ∣ (p ^ (a + 1 + 1) * m : ℕ) := ⟨p ^ a * m, by push_cast; ring⟩
    exact (t.elim (·.1 ((dvd_pow_self _ two_ne_zero).trans this)) (·.2.2.1 this)).elim

theorem conditional_bound_six_over_sqrt_t {t a : ℝ} (a0 : 0 < a) (h : 1 ≤ t * a ^ 2) (c : Prop) : (if c then 6 / √t else 0) ≤ 6 * a := by
  split_ifs
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ a0 (le_sqrt_of_sq_le ?_)) (by norm_num)
    rwa [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  · positivity

theorem shifted_value {r : ℝ} (h : 1 ≤ r) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ r ∧ r ≤ 2 * n :=
  ⟨⌊r⌋₊, (Nat.one_le_floor_iff _).2 h, Nat.floor_le (by linarith), by
    have : (1 : ℝ) ≤ ⌊r⌋₊ := Nat.one_le_cast.2 ((Nat.one_le_floor_iff _).2 h)
    linarith [Nat.lt_floor_add_one r]⟩

def tensor_coupling_relation (τ τ' : ℍ) (S : Set (mat2_zmod_p p)) (ε : ℝ) : Prop := ∃ (i y n : ℕ) (T : Finset (Sub p)), 1 ≤ n ∧ n ^ 4 ≤ y ∧
  y ≤ p ^ (4 - i) ∧ T.card ≤ 577 ∧ (∀ U ∈ T, local_data_structure_local_embedding_approximation_2 i U ∧ 1 + wt_sum i y U τ τ' ≤ n * ε) ∧ ∀ M ∈ S, ∃ U ∈ T, M ∈ U

theorem tensor_coupling_relation.mono {τ τ' : ℍ} {S S' : Set (mat2_zmod_p p)} {ε ε' : ℝ} (h : tensor_coupling_relation τ τ' S ε) (s : S' ⊆ S) (e : ε ≤ ε') :
    tensor_coupling_relation τ τ' S' ε' :=
  let ⟨i, y, n, T, a, b, c, d, f, g⟩ := h
  ⟨i, y, n, T, a, b, c, d, fun U u => ⟨(f U u).1, (f U u).2.trans (by gcongr)⟩, fun M m => g M (s m)⟩

def good_sequence_properties (φ B : mat2_zmod_p p) (X : int_matrix_2x2) (τ τ' : ℍ) : Set (mat2_zmod_p p) :=
  {M | M.det ≠ 0 ∧ almost_commutes_with_matrix φ (B⁻¹ * M) ∧ (perm_preserves_agreement_sets X τ τ' → ¬(p : ℤ) ∣ X.det →
    (subgroup_map p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, subgroup_map p X.adjugate * M ≠ k • 1)}

theorem shifted_pair (hp : 37 ≤ p) (n0 : φ ≠ 0) (t0 : φ.trace = 0) {τ τ' : ℍ} (cm : no_nontrivial_self_pairs τ) (d : B.det ≠ 0)
    (h : (∀ Y, ¬perm_preserves_agreement_sets Y τ τ') ∨ primitive X ∧ perm_preserves_agreement_sets X τ τ') :
    tensor_coupling_relation τ τ' (good_sequence_properties φ B X τ τ')
      (50 / determinant_weight φ + if perm_preserves_agreement_sets X τ τ' ∧ def_det_divisibility_condition φ (B⁻¹ * subgroup_map p X) X.det then
        50 / p ^ (1 / 12 : ℝ) * (sup_value p X : ℝ) ^ (-1 / 4 : ℝ) else 0) := by
  obtain ⟨W, V, a, b, c, f, k⟩ := la hp n0 t0 ((X.det : ZMod p) ^ 12)
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have d1 : (1 : mat2_zmod_p p).det ≠ 0 := by simp
  have on : ∀ A : mat2_zmod_p p, A = B * (B⁻¹ * A) * 1 := fun A => by
    rw [mul_one, mul_nonsing_inv_cancel_left _ _ d.isUnit]
  have inverse_determinant_scalar : ∀ A : mat2_zmod_p p, A.det ≠ 0 → (B⁻¹ * A).det ≠ 0 := fun A h => by simp [h, d]
  obtain ⟨r, hr, r1⟩ : ∃ r : ℝ, (p : ℝ) = r ^ 12 ∧ 1 ≤ r :=
    ⟨_, (rpow_inv_natCast_pow (by linarith) (by norm_num)).symm, one_le_rpow p1 (by positivity)⟩
  have valuation_subalgebra_mul_closed : ∀ (k : ℕ) (s : ℝ), 12 * s = k → (p : ℝ) ^ s = r ^ k := fun k s e => by
    rw [hr, ← rpow_natCast, ← rpow_mul (by linarith), ← rpow_natCast, ← e]; norm_num
  obtain ⟨i, κ, hi, hκ, integrable_fderiv_smul, pair_to_vector_embedding⟩ : ∃ i κ : ℕ, (if φ.det = 0 then 3 else 2) = i ∧ determinant_weight φ = r ^ (3 * κ) ∧ 4 - i = κ ∧
      (κ = 1 ∧ φ.det = 0 ∨ κ = 2 ∧ φ.det ≠ 0) := by
    unfold determinant_weight
    split_ifs with z
    exacts [⟨_, 1, rfl, valuation_subalgebra_mul_closed _ _ (by norm_num), rfl, .inl ⟨rfl, z⟩⟩, ⟨_, 2, rfl, valuation_subalgebra_mul_closed _ _ (by norm_num), rfl, .inr ⟨rfl, z⟩⟩]
  rw [hi] at c
  rw [hκ, valuation_subalgebra_mul_closed 1 _ (by norm_num), pow_one]
  have option_indexed_sequence : ∀ (y n : ℕ) (ε : ℝ), 1 ≤ n → n ^ 4 ≤ y → y ≤ p ^ κ → (∀ U ∈ W, 1 + wt_sum i y (map_scalar_mult B 1 U) τ τ' ≤ n * ε) →
      tensor_coupling_relation τ τ' {M | M.det ≠ 0 ∧ almost_commutes_with_matrix φ (B⁻¹ * M)} ε := fun y n ε a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
    ⟨i, y, n, W.image (map_scalar_mult B 1), a1, a2, integrable_fderiv_smul ▸ a3, Finset.card_image_le.trans (by omega),
      Finset.forall_mem_image.2 fun U u => ⟨change_of_basis_preserves_property d d1 (c U u).1, a_le_t_minus_invR_times_J_with_Q U u⟩, fun M m =>
        (k _ (inverse_determinant_scalar _ m.1) m.2).1.elim fun U u => ⟨_, Finset.mem_image_of_mem _ u.1, on M ▸ (mem_image_iff_preimage_mem d d1).2 u.2⟩⟩
  obtain ⟨n, n1, shift_two, degree_triple⟩ := shifted_value (one_le_pow₀ r1 (n := 3 * κ))
  have gen : ∀ t : ℝ, 0 ≤ t → (∀ U ∈ W, wt_sum i (p ^ κ) (map_scalar_mult B 1 U) τ τ' ≤ 24 + 12 * (r ^ (3 * κ) * t)) →
      tensor_coupling_relation τ τ' {M | M.det ≠ 0 ∧ almost_commutes_with_matrix φ (B⁻¹ * M)} (50 / r ^ (3 * κ) + 24 * t) := fun t t1 m =>
    option_indexed_sequence _ n _ n1 (by
      have := pow_le_pow_left₀ (by positivity) shift_two 4
      rw [← pow_mul, show 3 * κ * 4 = 12 * κ by ring, pow_mul, ← hr] at this
      exact_mod_cast this) le_rfl fun U u => by
      have : 25 ≤ n * (50 / r ^ (3 * κ)) := by rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
      linarith [m U u, mul_le_mul_of_nonneg_right degree_triple t1]
  rcases h with h | ⟨pr, h⟩
  · exact (gen 0 le_rfl fun U u => by simp [count_zero_when_no_relation h]).mono (fun M m => ⟨m.1, m.2.1⟩) (by simp [h X])
  have D1 : (1 : ℝ) ≤ X.det := by exact_mod_cast h.1
  have cross_term_matrix : √((p ^ κ : ℕ) : ℝ) = r ^ (6 * κ) := by
    rw [Nat.cast_pow, hr, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; ring
  have convolution_shift_identity_witt_vector_measure := fun U : Sub p => eventually_bounded_by_upper (i := i) (y := p ^ κ) (U := map_scalar_mult B 1 U) cm pr h (Nat.one_le_pow _ _ (by omega)) (integrable_fderiv_smul ▸ le_rfl)
  rw [cross_term_matrix] at convolution_shift_identity_witt_vector_measure
  simp only [integrable_fderiv_smul, Nat.cast_pow, div_self (show (p : ℝ) ^ κ ≠ 0 by positivity), one_mul] at convolution_shift_identity_witt_vector_measure
  rw [on (subgroup_map p X), hr] at convolution_shift_identity_witt_vector_measure
  simp only [mem_image_iff_preimage_mem d d1, double_coset_invariant d d1] at convolution_shift_identity_witt_vector_measure
  replace convolution_shift_identity_witt_vector_measure : ∀ U : Sub p, wt_sum i (p ^ κ) (map_scalar_mult B 1 U) τ τ' ≤ 12 + (if B⁻¹ * subgroup_map p X ∈ U then 6 / √(X.det / r ^ (6 * κ))
      else 0) + if is_orthogonal_family U (B⁻¹ * subgroup_map p X) then 6 / √(X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) else 0 :=
    fun U => by convert convolution_shift_identity_witt_vector_measure U
  have x_divides_polynomial_minus_constant_term : ¬(p : ℤ) ∣ X.det → (subgroup_map p X).det ≠ 0 := fun z => reduction_mod_N_preserves_det p X ▸ mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z
  have integral_closure_level_bounds : (p : ℤ) ∣ X.det → r ^ 12 ≤ X.det := fun z => by rw [← hr]; exact_mod_cast Int.le_of_dvd h.1 z
  have rk : r ^ (6 * κ) ≤ r ^ 12 := pow_le_pow_right₀ r1 (by omega)
  by_cases ty : def_det_divisibility_condition φ (B⁻¹ * subgroup_map p X) X.det
  swap
  · refine (gen 0 le_rfl fun U u => (convolution_shift_identity_witt_vector_measure U).trans ?_).mono (fun M m => ⟨m.1, m.2.1⟩) (by simp [ty])
    by_cases z : (p : ℤ) ∣ X.det
    · have := conditional_bound_six_over_sqrt_t (t := X.det / r ^ (6 * κ)) one_pos (by
        rw [one_pow, mul_one, le_div_iff₀ (by positivity)]; linarith [integral_closure_level_bounds z]) (B⁻¹ * subgroup_map p X ∈ U)
      by_cases perm_cond_apply : is_orthogonal_family U (B⁻¹ * subgroup_map p X)
      · have := conditional_bound_six_over_sqrt_t (t := X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) one_pos (by
          rw [one_pow, mul_one, le_div_iff₀ (by positivity), one_mul]
          rcases pair_to_vector_embedding with ⟨-, e⟩ | ⟨rfl, -⟩
          · have : (p : ℝ) ^ 2 ≤ X.det := by
              exact_mod_cast Int.le_of_dvd h.1 (by_contra fun w => ty (.inr ⟨e, z, w, (c U u).2.2 e _ perm_cond_apply⟩))
            exact (hr ▸ this).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1))
          · exact sq (r ^ 12) ▸ mul_le_mul_of_nonneg_right (integral_closure_level_bounds z) (by positivity)) (is_orthogonal_family U (B⁻¹ * subgroup_map p X))
        linarith
      · rw [if_neg perm_cond_apply]; linarith
    · have := not_or.1 fun w => ty (.inl ⟨z, (c U u).2.1 _ (inverse_determinant_scalar _ (x_divides_polynomial_minus_constant_term z)) w⟩)
      rw [if_neg this.1, if_neg this.2]; norm_num
  rw [if_pos ⟨h, ty⟩]
  have valuation_ratio_condition_valuation_dependent_determinant := congrArg (Int.cast (R := ℝ)) (ty.det h.1)
  have g_at_base : (0 : ℝ) < sup_value p X := Nat.cast_pos.2 (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 h.1.ne'))
  obtain ⟨s, hs, s0, s1⟩ : ∃ s : ℝ, (sup_value p X : ℝ) ^ (-1 / 4 : ℝ) = s ∧ 0 < s ∧ sup_value p X * s ^ 4 = 1 := ⟨_, rfl, by positivity, by
    rw [← rpow_natCast, ← rpow_mul g_at_base.le]; norm_num [rpow_neg_one, g_at_base.ne']⟩
  rw [hs]
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_ite, Nat.cast_one, hr] at valuation_ratio_condition_valuation_dependent_determinant
  generalize (sup_value p X : ℝ) = m at valuation_ratio_condition_valuation_dependent_determinant g_at_base s1
  have poly_f : 0 < r := by linarith
  rcases le_total (r * s) 1 with l | l
  · refine (gen (s ^ 2) (by positivity) fun U u => (convolution_shift_identity_witt_vector_measure U).trans ?_).mono (fun M m => ⟨m.1, m.2.1⟩) (by
      rw [add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ poly_f]; nlinarith)
    have a0 : 0 < r ^ (3 * κ) * s ^ 2 := by positivity
    have := conditional_bound_six_over_sqrt_t (t := X.det / r ^ (6 * κ)) a0 (by
      rw [show X.det / r ^ (6 * κ) * (r ^ (3 * κ) * s ^ 2) ^ 2 = X.det * s ^ 4 by field_simp; ring, valuation_ratio_condition_valuation_dependent_determinant, mul_assoc, s1]
      split_ifs <;> simp [one_le_pow₀ r1]) (B⁻¹ * subgroup_map p X ∈ U)
    by_cases perm_cond_apply : is_orthogonal_family U (B⁻¹ * subgroup_map p X)
    · have := conditional_bound_six_over_sqrt_t (t := X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) a0 (by
        rcases pair_to_vector_embedding with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rw [valuation_ratio_condition_valuation_dependent_determinant, if_pos (by_contra fun z => inverse_determinant_scalar _ (x_divides_polynomial_minus_constant_term z) (((c U u).2.2 e _ perm_cond_apply).elim fun t w => by simp [w, e])), ← s1]
          exact le_of_eq (by field_simp; ring)
        · rw [valuation_ratio_condition_valuation_dependent_determinant, if_neg (ty.resolve_right fun w => e w.1).1, one_mul, ← s1]
          exact le_of_eq (by field_simp; ring)) (is_orthogonal_family U (B⁻¹ * subgroup_map p X))
      linarith
    · rw [if_neg perm_cond_apply]; linarith
  obtain ⟨n, n1, shift_two, degree_triple⟩ := shifted_value (one_le_pow₀ r1 (n := 2))
  have square_cubic_bound : (n : ℝ) ^ 4 ≤ r ^ 8 := (pow_le_pow_left₀ (by positivity) shift_two 4).trans_eq (by ring)
  have triple_product_cubic_bound : n ^ 4 ≤ p := by exact_mod_cast (square_cubic_bound.trans (pow_le_pow_right₀ r1 (by norm_num))).trans_eq hr.symm
  have h_nonzero_cond : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have snoc_extend : √((n ^ 4 : ℕ) : ℝ) = n ^ 2 := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; push_cast; ring
  have fin : (25 : ℝ) ≤ n * (50 / r ^ (3 * κ) + 50 / r * s) := by
    have : 25 ≤ n * (50 / r * s) := by
      rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ poly_f]
      nlinarith [mul_le_mul_of_nonneg_right degree_triple s0.le]
    exact this.trans (by gcongr; exact le_add_of_nonneg_left (by positivity))
  have product_bound_cubic_analytic_iteration_bounds : (n : ℝ) ^ 6 ≤ r ^ 12 := (pow_le_pow_left₀ (by positivity) shift_two 6).trans_eq (by ring)
  have perm_cond_apply : ∀ (j : ℕ) (c : Prop), r ^ 12 * (p : ℝ) ^ 2 ≤ X.det * (p ^ j) ^ 2 →
      ((n ^ 4 : ℕ) : ℝ) / p ^ j * (if c then 6 / √(X.det * n ^ 2 / p ^ 2) else 0) ≤ 6 := fun j c w =>
    (mul_le_mul_of_nonneg_left (conditional_bound_six_over_sqrt_t (a := p ^ j / n ^ 4) (by positivity) (by
      rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
      calc (p : ℝ) ^ 2 * (n ^ 4) ^ 2 = n ^ 6 * p ^ 2 * n ^ 2 := by ring
        _ ≤ (X.det : ℝ) * (p ^ j) ^ 2 * n ^ 2 := by gcongr ?_ * _; exact le_trans (by gcongr) w
        _ = _ := by ring) c) (by positivity)).trans_eq (by push_cast; field_simp)
  rcases ty with ⟨z, nm⟩ | ⟨e, z, -⟩
  · have x := x_divides_polynomial_minus_constant_term z
    refine ⟨2, n ^ 4, n, V.image (map_scalar_mult (subgroup_map p X) 1), n1, le_rfl, triple_product_cubic_bound.trans (Nat.le_self_pow (by omega) p),
      Finset.card_image_le.trans b, Finset.forall_mem_image.2 fun U u => ⟨change_of_basis_preserves_property x d1 (f U u).1, ?_⟩, fun M m => ?_⟩
    · have := eventually_bounded_by_upper (i := 2) (y := n ^ 4) (U := map_scalar_mult (subgroup_map p X) 1 U) cm pr h (Nat.one_le_pow _ _ n1)
        (triple_product_cubic_bound.trans (Nat.le_self_pow (by omega) p))
      rw [if_neg fun w => (f U u).2 ((mem_image_iff_preimage_mem x d1).1 (by rwa [mul_one, mul_one])), snoc_extend] at this
      linarith [perm_cond_apply (4 - 2) (is_orthogonal_family (map_scalar_mult (subgroup_map p X) 1 U) (subgroup_map p X)) (by
        rw [← hr]; exact le_trans (by rw [← pow_succ', ← pow_mul]; exact pow_le_pow_right₀ p1 (by norm_num))
          (le_mul_of_one_le_left (by positivity) D1))]
    · obtain ⟨U, u, w⟩ := (k _ (by simp [reduction_mod_N_preserves_adjugate, det_adjugate, x, m.1]) (almost_commutes_with_matrix.approx_scalar_family (k := (B⁻¹).det) (by simp [d]) (by
        have := (nm.adjugate_2 n0 (inverse_determinant_scalar _ x)).mul m.2.1
        rwa [adjugate_mul_distrib, mul_assoc, ← mul_assoc _ B⁻¹, adjugate_mul, smul_one_mul, mul_smul_comm,
          ← reduction_mod_N_preserves_adjugate] at this))).2 (m.2.2 h z).1 (m.2.2 h z).2
      refine ⟨_, Finset.mem_image_of_mem _ u, (Submodule.smul_mem_iff _ x).1 ?_⟩
      have := (mem_image_iff_preimage_mem x d1).2 w
      rwa [mul_one, ← mul_assoc, reduction_mod_N_preserves_adjugate, mul_adjugate, smul_one_mul] at this
  · obtain rfl : κ = 1 := (pair_to_vector_embedding.resolve_right (·.2 e)).1
    refine (option_indexed_sequence _ n _ n1 le_rfl (by rwa [pow_one]) fun U u => ?_).mono (fun M m => ⟨m.1, m.2.1⟩) le_rfl
    have := eventually_bounded_by_upper (i := i) (y := n ^ 4) (U := map_scalar_mult B 1 U) cm pr h (Nat.one_le_pow _ _ n1) (by rwa [integrable_fderiv_smul, pow_one])
    rw [snoc_extend, integrable_fderiv_smul] at this
    linarith [perm_cond_apply 1 (is_orthogonal_family (map_scalar_mult B 1 U) (subgroup_map p X)) (by rw [pow_one]; gcongr; exact integral_closure_level_bounds z),
      conditional_bound_six_over_sqrt_t (t := X.det / n ^ 2) one_pos (by
        rw [one_pow, mul_one, one_le_div (by positivity)]
        exact (pow_le_pow_right₀ h_nonzero_cond (by norm_num)).trans (product_bound_cubic_analytic_iteration_bounds.trans (integral_closure_level_bounds z))) (subgroup_map p X ∈ map_scalar_mult B 1 U)]

end modular_forms_core.H
