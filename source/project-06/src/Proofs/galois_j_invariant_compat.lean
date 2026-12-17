module
public import Proofs.valuation_dichotomy_roots
public import Proofs.modular_polynomial_auxiliary
public import Proofs.quadratic_relation_sl2z
public import Proofs.eisenstein_j_invariant
public import Proofs.height_valuation_bounds

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace modular_forms_core.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : int_matrix_2x2} {p : ℕ}

theorem exists_point_with_tau (τ : ℍ) : ∃ P : dual_pair_separation, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (discriminant_j_invariant τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem j_invariant_equals_c4_cubed (P : dual_pair_separation) : modular_j_invariant_ratio P.τ = P.c₄ ^ 3 := by
  rw [← j_invariant_two_definitions_agree, j_invariant_ratio, dual_pair_separation.c₄, div_pow, ← pow_mul, P.abbrev_polynomial_in_X]

theorem integral_point_preserved (c : no_nontrivial_self_pairs τ) (h : perm_preserves_agreement_sets X τ τ') : no_nontrivial_self_pairs τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.relation_trans_composition (H.relation_adjugate_swap h) (H.relation_trans_composition hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : int_matrix_2x2) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem matrix_relation_and_det (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    perm_preserves_agreement_sets (congruence_matrix_family p B) τ (farey_transform p B τ) ∧ (congruence_matrix_family p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [congruence_matrix_family] using hp.pos, ?_⟩, by simp [congruence_matrix_family]⟩
    rw [farey_transform, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [congruence_matrix_family]
  | some k =>
    refine ⟨⟨by simpa [congruence_matrix_family] using hp.pos, ?_⟩, by simp [congruence_matrix_family]⟩
    rw [farey_transform, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [congruence_matrix_family]
    field_simp

theorem j_invariant_match_under_relation (hp : p.Prime) (h : perm_preserves_agreement_sets X τ τ') (d : X.det = p) : ∃ B, modular_j_invariant_ratio (farey_transform p B τ) = modular_j_invariant_ratio τ' := by
  obtain ⟨γ, x, hx, e⟩ := modular_forms_q_expansion.sl2_action_realizes_mobius X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : modular_j_invariant_ratio (modular_forms_q_expansion.triple_to_upper_half_plane x τ) = modular_j_invariant_ratio τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.modular_form_sl2_invariance _ _).symm
  have := product_over_transformations hp (fun t ↦ modular_j_invariant_ratio t - modular_j_invariant_ratio τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem j_invariant_unique_mod_relation (hp : p.Prime) (h : perm_preserves_agreement_sets X τ τ') (d : X.det = p) (h' : perm_preserves_agreement_sets X' τ τ'') (d' : X'.det = p)
    {M : mat2_zmod_p p} (e : subgroup_map p X' = M * subgroup_map p X) : modular_j_invariant_ratio τ'' = modular_j_invariant_ratio τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : subgroup_map p (X' * X.adjugate) = 0 := by
    rw [H.cast_zmod_mul, H.reduction_mod_N_preserves_adjugate, e, mul_assoc, mul_adjugate, H.reduction_mod_N_preserves_det, d]
    simp
  have derivation_pair_in_closure (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using derivation_pair_in_closure
  have total_scale : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have power_p_minus_one_in_closure : (Matrix.of g).det = 1 := by
    have := congrArg det total_scale
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.relation_trans_composition h' (H.relation_adjugate_swap h)
  rw [total_scale, H.relation_scalar_invariant p0] at c
  rw [H.target_unique c (H.sl2z_action_maps_tau ⟨_, power_p_minus_one_in_closure⟩ τ')]
  exact ModularForm.modular_form_sl2_invariance _ _

def group_action_on_matroid (τ : ℍ) (σ : RingAut ℂ) (M : mat2_zmod_p p) : Prop := ∀ X τ', perm_preserves_agreement_sets X τ τ' → X.det = p →
  ∃ X' τ'' M', perm_preserves_agreement_sets X' τ τ'' ∧ X'.det = p ∧ σ (modular_j_invariant_ratio τ') = modular_j_invariant_ratio τ'' ∧ subgroup_map p X' * M = M' * subgroup_map p X

theorem galois_compatibility_power {σ : RingAut ℂ} {M : mat2_zmod_p p} (h : group_action_on_matroid τ σ M) (n : ℕ) : group_action_on_matroid τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨matrix_modular_reduction_p_adic, t1, gram_determinant_properties, a1, exponential_size_bound, c1, d1⟩ := h X τ' a b
    obtain ⟨valuation_dependent_determinant, t2, M2, a2, product_le_exponential, c2, d2⟩ := ih matrix_modular_reduction_p_adic t1 a1 exponential_size_bound
    refine ⟨valuation_dependent_determinant, t2, M2 * gram_determinant_properties, a2, product_le_exponential, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem galois_compatibility_from_conjugation [Fact p.Prime] (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) {σ : RingAut ℂ} {P P' : dual_pair_separation} {M : mat2_zmod_p p} (c : no_nontrivial_self_pairs P.τ)
    (e : P'.τ = P.τ) (r : uniform_shift_bound_section_bundle_quotient σ P P' p M) : group_action_on_matroid P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := exists_point_with_tau τ'
  obtain ⟨⟨Q', q_bracket_bound, pm_identity⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (integral_point_preserved c a) q_bracket_bound pm_identity).2 p p1
  have eval_nonvanishing : σ (modular_j_invariant_ratio Q.τ) = modular_j_invariant_ratio Q'.τ := by rw [j_invariant_equals_c4_cubed, j_invariant_equals_c4_cubed, map_pow, q_bracket_bound]
  obtain ⟨X', x1, C0prime_lower_bound, -, n0_cubed_le_n⟩ := hI σ P Q P' Q' X c a (by rw [j_invariant_equals_c4_cubed, j_invariant_equals_c4_cubed, map_pow, r.1]) eval_nonvanishing
  rw [e] at x1
  rcases n0_cubed_le_n p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, C0prime_lower_bound.trans b, eval_nonvanishing, x⟩
  · exact ⟨X', _, -M', x1, C0prime_lower_bound.trans b, eval_nonvanishing, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem valuation_gt_one_when_neg {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : valuation_log_at w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [valuation_log_at, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [valuation_log_at] using h

theorem finite_neg_valued_places (j : K) : {w : HeightOneSpectrum (𝓞 K) | valuation_log_at w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ valuation_gt_one_when_neg h

theorem max_coeff_sum_le (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-valuation_log_at v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [valuation_log_at]
  · exact number_field_height_valuation_bounds.negative_valuation_sum_bounded_by_log_height h s

theorem product_valuation_height_bound (hW : ∀ w : HeightOneSpectrum (𝓞 K), residue_char_at_height_one w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), valuation_log_at w j < 0 → valuation_log_at w (6 * p : K) = 0 →
      p ≤ -valuation_log_at w j ∨ p ≤ -valuation_log_at w j') : p * binomial_poly_def p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (max_coeff_sum_le j (finite_neg_valued_places j).toFinset) (max_coeff_sum_le j' (finite_neg_valued_places j).toFinset))
  rw [binomial_poly_def, weighted_log_norm_sum_modular_forms_core, finsum_eq_sum_of_support_subset _ (s := (finite_neg_valued_places j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (residue_char_at_height_one w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-valuation_log_at w j) 0 + max (-valuation_log_at w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-valuation_log_at w j) 0 + max (-valuation_log_at w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬valuation_log_at w j < 0 := by simpa using c
    simp [c'] at hw

theorem valuation_two_eq_one_modular_polynomial_auxiliary {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : valuation_log_at w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem mixed_weight_vanishing (hW : ultrafilter_approximation) (hE : Ext) (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) : cross_term_type := by
  intro p hp K _ _ ι τ j h_prime_lower_bound hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := jac_times_prod p pp
  obtain ⟨tree_eval_degree_bound, -, -, smoothness_elimination_density⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := smoothness_elimination_density ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ product_valuation_height_bound (fun w ↦ (tree_eval_degree_bound w).2) fun w a b ↦ ?_⟩
  · refine (product_valuation_height_bound (j' := 0) (fun w ↦ (tree_eval_degree_bound w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modular_j_invariant_ratio τ) := hj ▸ e.one_lt_iff_one_lt.2 (valuation_gt_one_when_neg a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (valuation_two_eq_one_modular_polynomial_auxiliary pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, boolean_component_weight⟩ := distinct_roots_inverse_valuation odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : mat2_zmod_p p, group_action_on_matroid τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, galois_compatibility_from_conjugation hC hI s.cm e' r, matrix_twisted_commutation_order odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := small_truncation_span (O := O) (x := modular_j_invariant_ratio τ) pp Γ
      (Set.finite_range fun B ↦ modular_j_invariant_ratio (farey_transform p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, C0prime_lower_bound, n0_cubed_le_n, -⟩ := h _ _ (matrix_relation_and_det pp B τ).1 (matrix_relation_and_det pp B τ).2
        exact n0_cubed_le_n ▸ j_invariant_match_under_relation pp x1 C0prime_lower_bound) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T⟩ := galois_compatibility_power h _ _ _ (matrix_relation_and_det pp B τ).1 (matrix_relation_and_det pp B τ).2
        rw [h1, mul_one] at delta_le_v0_times_2T
        exact n0_cubed_le_n.trans (j_invariant_unique_mod_relation pp (matrix_relation_and_det pp B τ).1 (matrix_relation_and_det pp B τ).2 x1 C0prime_lower_bound delta_le_v0_times_2T)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact boolean_component_weight B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -valuation_log_at w j := ⟨-WithZero.log (w.valuation K f), by rw [valuation_log_at]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modular_j_invariant_ratio τ) := hj ▸ e.one_lt_iff_one_lt.2 (valuation_gt_one_when_neg a)
    obtain ⟨B, hB⟩ := j_invariant_match_under_relation pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases valuation_dichotomy_root d1 d2 hx ((hΨ τ (modular_j_invariant_ratio τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : valuation_log_at w j' = p * valuation_log_at w j := by simp [valuation_log_at, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : valuation_log_at w j = p * valuation_log_at w j' := by simp [valuation_log_at, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-valuation_log_at w j', by rw [h3, mul_neg]⟩)

end
end modular_forms_core.G
