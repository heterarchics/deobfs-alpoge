import Proofs.valuation_reduction_props_2
import Proofs.valuation_poly_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.axiomatic_witness_structure

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures Val matrix_step_function_data_structure
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem split {x y : K} (h : adjoin k {x, y} = ⊤) (hy : y ^ 2 ∈ k⟮x⟯) (u : K) :
    ∃ p ∈ k⟮x⟯, ∃ q ∈ k⟮x⟯, u = p + q * y := by
  have h1 : u ∈ (k⟮x⟯⟮y⟯).toSubalgebra := (adjoin_simple_adjoin_simple k x y).ge (h ▸ IntermediateField.mem_top)
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hy⟩ : k⟮x⟯)))).isAlgebraic] at h1
  induction h1 using Algebra.adjoin_induction with
  | mem z hz => exact ⟨0, zero_mem _, 1, one_mem _, by simpa using hz⟩
  | algebraMap r => exact ⟨r, r.2, 0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    obtain ⟨p', hp', q', hq', rfl⟩ := h'
    exact ⟨_, add_mem hp hp', _, add_mem hq hq', by ring⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    obtain ⟨p', hp', q', hq', rfl⟩ := h'
    exact ⟨_, add_mem (mul_mem hp hp') (mul_mem (mul_mem hq hq') hy), _, add_mem (mul_mem hp hq') (mul_mem hq hp'),
      by ring⟩

theorem chain_from_atTop_convergence (δ : Derivation k K K) (μ : Valuation K ℝ≥0) (M : IntermediateField k K) (h2 : μ 2 = 1)
    (H : ∀ a ∈ M, μ (δ a) ≤ μ a) {p z : K} (hp : p ∈ M) (hz : z ^ 2 ∈ M) : μ (δ (p + z)) ≤ μ (p + z) := by
  have sigma_tendsto_at_top (z : K) (hz : z ^ 2 ∈ M) (h : μ (p - z) ≤ μ (p + z)) : μ (δ (p + z)) ≤ μ (p + z) := by
    have h3 := μ.map_add_le le_rfl h
    have h4 := μ.map_sub_le le_rfl h
    rw [show p + z + (p - z) = 2 * p by ring, map_mul, h2, one_mul] at h3
    rw [show p + z - (p - z) = 2 * z by ring, map_mul, h2, one_mul] at h4
    rw [map_add]
    refine μ.map_add_le ((H p hp).trans h3) (le_trans ?_ h4)
    by_cases h0 : z = 0
    · simp [h0]
    have h5 := H _ hz
    rw [sq, δ.leibniz, smul_eq_mul, ← two_mul, map_mul, map_mul, map_mul, h2, one_mul] at h5
    exact le_of_mul_le_mul_left h5 ((Valuation.pos_iff μ).mpr h0)
  rcases le_or_gt (μ (p - z)) (μ (p + z)) with h | h
  · exact sigma_tendsto_at_top z hz h
  have h3 := sigma_tendsto_at_top (-z) (by simpa using hz) (by simpa [← sub_eq_add_neg] using h.le)
  rw [← sub_eq_add_neg] at h3
  have h4 := H ((p - z) * (p + z)) (by convert sub_mem (pow_mem hp 2) hz using 1; ring)
  have h5 : μ ((p + z) * δ (p - z)) ≤ μ ((p - z) * (p + z)) := by
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul_left h3 _
  have reduction_coordinate_height_dichotomy := μ.map_sub_le h4 h5
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, map_mul, map_mul] at reduction_coordinate_height_dichotomy
  exact le_of_mul_le_mul_left reduction_coordinate_height_dichotomy (zero_le.trans_lt h)

theorem to_function_integral (V : ValuationSubring K) {c x a : K} (hx : x ≠ 0) (ha : a ≠ 0) (e : a = x ^ 8 - 5 * x ^ 6 - x ^ 2 + 5)
    (h0 : V.valuation 46128 = 1) (h1 : (1 / x) ^ 2 * (c * a) ∈ V)
    (h2 : ((8 * x ^ 7 - 30 * x ^ 5 - 2 * x) / a) ^ 2 * (c * a) ∈ V) : c ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * c ∈ V) : c ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : c * (8 * x ^ 6 - 30 * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    have h4 : (-1016 * x ^ 6 + 1210 * x ^ 4 + 9150 * x ^ 2) ∈ V ∧ 127 * x ^ 6 - 310 * x ^ 4 - 1550 * x ^ 2 - 189 ∈ V := by
      constructor <;> apply_rules [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    refine aux h0 ?_
    convert add_mem (mul_mem h4.1 h1) (mul_mem h4.2 h3) using 1
    rw [e]
    field_simp
    ring
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : 5 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 5 * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem, ofNat_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (5 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 5 * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem expand_by_count (X : Frame k K) :
    X.D (X.x ^ 8 - 5 * X.x ^ 6 - X.x ^ 2 + 5) = 8 * X.x ^ 7 - 30 * X.x ^ 5 - 2 * X.x := by
  have h5 : X.D 5 = 0 := X.D.map_natCast 5
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, h5, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem submodule_2 [alg_closed_char_zero_with_transcendental_ext k K] (cl : conjecture_bundle_reduced_basis_valuation) (formal_derivative_of_bivariate_poly : counting_bound_axioms.kappa_formula_for_linear_shift) (X : Frame k K) {y : K} (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 5 * X.x ^ 6 - X.x ^ 2 + 5) : (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (mem_ring_iff_sum_decomposition cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := formal_derivative_of_bivariate_poly k K X Q
  have hD := expand_by_count X
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.upper_tail_sup 0 x
  · have hx := (cl.valuation_ring_char k K Q x).mpr h
    have h1 : Q.upper_tail_sup 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
      rw [cl.valuation_ring_char, Q.iff_le_valuation (pow_ne_zero 2 hy), Q.valuation_nat_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio hy] at this
      exact .inr (by omega)
    have h2 : 46128 - (x ^ 7 - 5 * x ^ 5 - x) * (-1016 * x ^ 5 + 1210 * x ^ 3 + 9150 * x) ∈ Q.R ∧
        (x ^ 7 - 5 * x ^ 5 - x) * (127 * x ^ 6 - 310 * x ^ 4 - 1550 * x ^ 2 - 189) * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    rw [cl.valuation_ring_char, cl.valuation_ring_char] at h2
    have h3 := Q.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (Q.zero_algebraMap cl.trivial_on_base 230640⁻¹) (Q.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation
      (Q.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h2.1 (Q.val_mono_valuation_algebraic_properties_3 (neg_nonpos.mpr (d1 h)) h1)) (Q.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h2.2 (val_neg_degree_bound cl X h1)))
    convert val_power_mul cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀, map_ofNat]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    field_simp
    linear_combination (exp := 1) (-46128 + (x ^ 7 - 5 * x ^ 5 - x) * (-1016 * x ^ 5 + 1210 * x ^ 3 + 9150 * x)) * e +
      (x ^ 7 - 5 * x ^ 5 - x) * (127 * x ^ 6 - 310 * x ^ 4 - 1550 * x ^ 2 - 189) * hD
  · have t := compatibility_condition_extension_data_boundedness.sup_det_log_bound cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.iff_le_valuation x0] at h
    have shifted_cl_index := compatibility_condition_extension_data_boundedness.const cl (y := Q) 5
    have h1 := (((((shifted_cl_index.mul cl (t.pow cl 8)).sub_2 cl (t.pow cl 6)).sub_2 cl (shifted_cl_index.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).one_inv_x cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (val_power_mul cl (.inr (Q.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio x0).ge : Q.upper_tail_sup (-Q.to_fin_conversion x) x⁻¹) 8) h1
    refine Q.val_mono_valuation_algebraic_properties_3 (m := (8 : ℕ) * -Q.to_fin_conversion x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_ofNat, map_one]
    congr 1
    field_simp
    ring

theorem no_solution_at_place_five (cl : conjecture_bundle_reduced_basis_valuation) (formal_derivative_of_bivariate_poly : counting_bound_axioms.kappa_formula_for_linear_shift) (va : Val.entropy_admissibility) (pl : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {F K : Type} [Field F]
    [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] {n g : ℕ} (P : integral_data F K n)
    (X : Frame dual_algebraic_closure_Q K) {y : K} (l : FinitePlace F) (top : adjoin dual_algebraic_closure_Q {X.x, y} = ⊤) (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 5 * X.x ^ 6 - X.x ^ 2 + 5) (rat : P.is_fixed F X.x) (hl : l 5 < 1) : ¬special_place_condition P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.finite_homogeneous_polynomial_vanishing]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.finite_homogeneous_polynomial_vanishing, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.entropy_admissibility_2 dual_algebraic_closure_Q _ nat
  generalize E.fin l = v at *
  have frame_derivative_formula (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast frame_derivative_formula n ▸ nat n
  replace hl : β 5 < 1 := by exact_mod_cast frame_derivative_formula 5 ▸ hl
  have unit : β 2 * β 46128 = 1 := by
    rw [← map_mul, show (2 * 46128 : dual_algebraic_closure_Q) = 1 + 5 * 18451 by norm_num]
    exact β.map_one_add_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_right' (nat 18451)).trans_lt hl)
  have primrec_snd_unpair : β 2 = 1 := le_antisymm (nat 2) (unit.ge.trans (mul_le_of_le_one_right' (nat 46128)))
  rw [primrec_snd_unpair, one_mul] at unit
  have x0 : X.x ≠ 0 := by simpa using frame_point_not_in_base_image X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).mp ((h1 2 le_rfl).1.ge (submodule_2 cl formal_derivative_of_bivariate_poly X hy e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, frame_derivative_formula] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, eval_subst_valuation, gl_lift_valuation_cover⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at gl_lift_valuation_cover
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at gl_lift_valuation_cover
    have h4 : V.valuation 46128 = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((eval_subst_valuation 46128⁻¹).mpr (by simp [frame_derivative_formula, unit]))
      rw [map_inv₀, map_ofNat, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr (ofNat_mem V _)) (h5.resolve_left ?_)
      rw [← map_ofNat (algebraMap dual_algebraic_closure_Q K)]
      simp
    have := (hi j).trans ((eval_subst_valuation _).mp (to_function_integral V x0 y2 e h4 (X.hD ▸ gl_lift_valuation_cover X.x (by simp))
      (by rw [← expand_by_count X, ← e]; exact gl_lift_valuation_cover _ (by simp))))
    exact_mod_cast frame_derivative_formula _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (5 : dual_algebraic_closure_Q) (n := m + 2) m.succ.succ_pos
  have bound_le_two_pow_threshold : 0 < β 5 := (Valuation.pos_iff β).mpr (by norm_num)
  have etale_lifting_2 (m) : β (r m) ^ (m + 2) = β 5 := by rw [← map_pow, hr]
  have poly_f (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, bound_le_two_pow_threshold.ne] using etale_lifting_2 m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (etale_lifting_2 m ▸ hl)
  have := (cl.derivation_negativity_degree dual_algebraic_closure_Q K X.x (frame_point_not_in_base_image X)).1
  choose μ hμ using fun m => (va.affine_ratio_map dual_algebraic_closure_Q K β X.x 0).1 (β (r m)) (poly_f m)
    (fun h => (minpoly.mem_range_of_degree_eq_one dual_algebraic_closure_Q _ (IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q
      (minpoly.irreducible h.isIntegral))).elim fun c hc => frame_point_not_in_base_image X c hc.symm) inferInstance
  have int_matrix_to_complex_matrix (m c) : μ m (algebraMap dual_algebraic_closure_Q K c) = β c := by
    have := hμ m (.C c)
    rw [Polynomial.aeval_C, (va.poly dual_algebraic_closure_Q β 0 (β (r m)) (poly_f m)).const] at this
    exact_mod_cast this
  have transfer_integral_closure (m) : μ m 5 = β (r m) ^ (m + 2) := by rw [etale_lifting_2, ← int_matrix_to_complex_matrix m, map_ofNat (algebraMap dual_algebraic_closure_Q K)]
  have interleave_sequences_transcendental_element_existence (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly dual_algebraic_closure_Q β 0 (β (r m)) (poly_f m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / 5 ∈ {φ ∈ (μ m').valuationSubring | P.is_fixed F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq, and_iff_left (show P.is_fixed F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_ofNat]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, interleave_sequences_transcendental_element_existence, transfer_integral_closure, div_le_one₀ (pow_pos (poly_f _) _),
      pow_le_pow_iff_right_of_lt_one₀ (poly_f _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.is_fixed F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, int_matrix_to_complex_matrix, frame_derivative_formula]
    exact NNReal.coe_le_coe.symm
  have default_sup_element : y ^ 2 ∈ dual_algebraic_closure_Q⟮X.x⟯ := by
    have := mem_adjoin_simple_self dual_algebraic_closure_Q X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top default_sup_element u
    refine chain_from_atTop_convergence (X.x • X.D) (μ m) _ (by rw [← primrec_snd_unpair, ← int_matrix_to_complex_matrix m, map_ofNat (algebraMap dual_algebraic_closure_Q K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) default_sup_element)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, interleave_sequences_transcendental_element_existence]
    exact_mod_cast derivation_valuation_bound_2.valuation_bound_on_adjoin_element va.poly X β 0 (ρ := β (r m)) (poly_f m) _ (hμ m) a ha
  have reduction_coordinate_height_dichotomy : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, int_matrix_to_complex_matrix, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, interleave_sequences_transcendental_element_existence, e] at reduction_coordinate_height_dichotomy
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine reduction_coordinate_height_dichotomy.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, interleave_sequences_transcendental_element_existence, transfer_integral_closure, ← pow_add] <;> exact h7 _ (by omega)

end bounded_height_framework.scheme_height_bounds.axiomatic_witness_structure
