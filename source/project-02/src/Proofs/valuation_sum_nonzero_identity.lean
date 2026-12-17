import Proofs.scaled_span_lattice
import Proofs.rational_evaluation_denominator
import Proofs.witt_vector_valuation_2
import Proofs.local_factor_trivialization
import Proofs.valuation_module_bounds_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open extended_scheme_cofinal_bounds.local_ideal_axiom target_witness_existence

theorem valuation_sum_nonzero_identity : nonzero_valuation_sum_identity_conditional := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ω hω
  have key : ∀ β ∈ P, ∃ a m : ℕ, 0 < a ∧ a ≤ m ∧ ω ≠ 0 ∧ b.1 ω ^ m = M.v (S.H_dominates_image β).1 (M.par β) ^ a := fun β h => by
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 (hP.sub h)
    obtain ⟨h1, h2⟩ := hω β h
    replace h2 := h2 (hP.sub h)
    rw [show M.v (S.H_dominates_image β).1 (M.par β) = b.1 c by
      rw [← hM.ext (S.H_dominates_image β).1, ← hc, map_mul, M_v_par_eq_one hM.pre, mul_one]] at h2 ⊢
    have p1 : (0 : ℝ) < b.1 c := by simpa [pos_iff_ne_zero] using c0
    have p2 : (b.1 c : ℝ) < b.1 ω := h2
    obtain ⟨q, hq⟩ := rational_evaluation_properties.rational_evaluation (o.k.local_existence_main hB) b ω
    obtain ⟨q', hq'⟩ := rational_evaluation_properties.rational_evaluation (o.k.local_existence_main hB) b c
    rw [neg_log] at hq hq'
    have q0 : 0 < q := by
      have := Real.log_neg (p1.trans p2) (show (b.1 ω : ℝ) < 1 from h1)
      exact_mod_cast (show (0 : ℝ) < q by linarith)
    have q_bracket_bound : q < q' := by exact_mod_cast (show (q : ℝ) < q' by linarith [Real.log_lt_log p1 p2])
    have poly_f := div_pos q0 (q0.trans q_bracket_bound)
    have e : (((q / q').num.toNat : ℕ) : ℚ) = (q / q').den * (q / q') := by
      rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.2 poly_f).le]
    refine ⟨(q / q').num.toNat, (q / q').den, by simpa using poly_f, ?_, fun h0 => by simp [h0] at h2,
      NNReal.coe_injective (Real.log_injOn_pos (pow_pos (p1.trans p2) _) (pow_pos p1 _) ?_)⟩
    · have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℚ) (q / q').den) ((div_le_one (q0.trans q_bracket_bound)).2 q_bracket_bound.le)
      exact_mod_cast e ▸ this
    · have e' : (((q / q').num.toNat : ℕ) : ℝ) * q' = (q / q').den * q := by
        exact_mod_cast by rw [e, mul_assoc, div_mul_cancel₀ _ (q0.trans q_bracket_bound).ne']
      simp only [NNReal.coe_pow, Real.log_pow]
      rw [← hq, ← hq'] at e'
      linarith
  choose! a m a0 am h using key
  refine ⟨∏ β ∈ P, m β, Finset.prod_pos fun β hβ => (a0 β hβ).trans_le (am β hβ), fun N hN hd => ?_⟩
  choose! e he using fun β (hβ : β ∈ P) => (Finset.dvd_prod_of_mem m hβ).trans hd
  have one : ∀ β ∈ P, 1 ≤ a β * e β ∧ a β * e β ≤ N := fun β hβ =>
    ⟨mul_pos (a0 β hβ) (Nat.pos_of_mul_pos_left (he β hβ ▸ hN)), (Nat.mul_le_mul_right _ (am β hβ)).trans (he β hβ).ge⟩
  refine ⟨fun β => if β ∈ P then a β * e β else if S.H_dominates_image β ∈ P then a (S.H_dominates_image β) * e (S.H_dominates_image β) else 1,
    fun β => ?_, fun β => ?_, fun β hβ => ⟨(h β hβ).1, by rw [if_pos hβ, pow_mul, ← (h β hβ).2, ← pow_mul, ← he β hβ]⟩⟩
  · have := norm_valuation_module_bounds.of_option o.k hB hM hP β
    rw [S.involution_is_identity]
    split_ifs <;> tauto
  · split_ifs with h1 h2
    exacts [one _ h1, one _ h2, ⟨le_rfl, hN⟩]

theorem degree_injection_base_existence : degree_injection_implies_base_existence := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA ω N k hk
  have pre := hP.model.pre
  have kronecker_delta_index : ∀ β ∈ P, w (io β) ≠ 0 := fun β h e => by
    obtain ⟨c, c0, -, hc⟩ := (pre.par β).2.2 (hP.sub h)
    exact c0 ((algebraMap Ω F).injective (by rw [← hc, hA.width β h, e]))
  refine ⟨fun j => if ∃ β ∈ P, io β = j then ω / w j else 1, fun β h => ?_, fun j h => if_neg fun ⟨β, h1, h2⟩ =>
    h β h1 h2, fun j => ?_⟩
  · rw [if_pos ⟨β, h, rfl⟩, hA.width β h, Algebra.smul_def, ← map_mul, div_mul_cancel₀ _ (kronecker_delta_index β h)]
  split_ifs with h
  · obtain ⟨β, h, rfl⟩ := h
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 (by simpa using kronecker_delta_index β h)), ← pre.ext (S.H_dominates_image β).1, ← hA.width β h, map_mul,
      M_v_par_eq_one pre, mul_one, ← pow_le_pow_iff_left₀ zero_le zero_le (show N ≠ 0 by have := hk.one β; omega),
      (hk.pow β h).2]
    exact pow_le_pow_of_le_one zero_le (pre.par β).1.2.2 (hk.one β).2
  · simp

theorem main_result_prop_a_implies_f : prop_a_implies_f := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP N G k hN hG ho hk
  obtain ⟨m0, mul⟩ := o.valuation_extension_property_via_adjoin.mul L Ω F t hB X b S M hM.pre
  obtain ⟨g1, g2, galois_factor_multiplicative⟩ := (mul G hG.eval_term).1 N
  rw [zpow_natCast] at g1 g2 galois_factor_multiplicative
  have d0 := (o.twist L Ω F t hB hg X b S M hM P hP).1
  have height_bound_implications : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have sigma_tendsto_at_top : ∀ i, S.d i + 2 + N * S.val i < gauss_valuation_exponent M (G ^ N) i := fun i => by
    rw [(galois_factor_multiplicative i).2.1]
    nlinarith [hG.deg i, d0 i]
  refine ⟨⟨g1, by rw [g2, hG.neg_low_s, natCast_zsmul, mul_smul], fun i => by
    nlinarith [sigma_tendsto_at_top i, Int.natCast_nonneg (S.val i)]⟩, fun ε hε q hq => ?_⟩
  have : ∀ n : ℕ, gauss_valuation_nondegeneracy M (fun β => G β ^ N * q β ^ min n (k β)) ∧
      ∀ i, gauss_valuation_exponent M (G ^ N) i - n * S.val i ≤ gauss_valuation_exponent M (fun β => G β ^ N * q β ^ min n (k β)) i := fun n => by
    induction n with
    | zero => simpa using ⟨g1, fun _ => le_rfl⟩
    | succ n ih =>
      obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := o.ideal L Ω F t hB X b S M hM.pre (P.filter fun β => n < k β)
        ((Finset.filter_subset _ _).trans hP.sub) ε hε (ideal_sheaf_data_infimum M _ ε) fun _ => rfl
      obtain ⟨aeval_ring_hom_transcendence_composite_result, -, j_cusp_form_discriminant_decay⟩ := (mul _ ih.1).2.1 _ choice_I2_lower_bound
      rw [show (fun β => G β ^ N * q β ^ min (n + 1) (k β)) = (fun β => G β ^ N * q β ^ min n (k β)) *
        ideal_sheaf_data_infimum M (P.filter fun β => n < k β) ε from funext fun β => ?_]
      · refine ⟨aeval_ring_hom_transcendence_composite_result, fun i => ?_⟩
        rw [(j_cusp_form_discriminant_decay i).2.1]
        push_cast
        linarith [ih.2 i, choice_alpha_exponential_bound i]
      · simp only [Pi.mul_apply, ideal_sheaf_data_infimum, Finset.mem_filter, ho]
        by_cases h : n < k β
        · simp only [h, and_true, ← hq, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), pow_succ, mul_assoc]
        · simp [h, min_eq_right (not_lt.1 h), min_eq_right ((not_lt.1 h).trans n.le_succ)]
  obtain ⟨h1, h2⟩ := this N
  simp only [min_eq_right (hk _)] at h1 h2
  exact ⟨h1, fun i => by linarith [sigma_tendsto_at_top i, h2 i]⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
