module
public import Proofs.smallness_dual_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix bounded_height_framework.One bounded_height_framework.V.adelic_transcendence_setup

namespace weighted_norm_abs_val_transfer

theorem composition_invariance {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : witt_coefficient_filter_condition w ε x u) : witt_coefficient_filter_condition w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

theorem prime_indicator_multiplicative (f_is_additive : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (a b : ℚ) :
    weighted_norm_adelic_transcendence_setup w (a * b) = weighted_norm_adelic_transcendence_setup w a * weighted_norm_adelic_transcendence_setup w b := by
  rw [← f_is_additive.1, ← f_is_additive.1, ← f_is_additive.1, map_mul]

theorem abs_val_pos_of_ne_zero (f_is_additive : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w a := by
  rw [← f_is_additive.1]
  exact (modular_forms_eisenstein_galois.var_selector w).pos ha

theorem ht_one_eq_one (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 1 = 1 := by
  cases w <;> simp [weighted_norm_adelic_transcendence_setup]

theorem abs_val_transfer_inequality (f_is_additive : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : witt_vector_bound (x' ∘ j) V U G) :
    witt_vector_bound x' V' U' G' := by
  obtain ⟨o, ho, h_min_spec, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := f_is_additive.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (weighted_norm_adelic_transcendence_setup w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, witt_coefficient_filter_condition w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := composition_invariance j (hball (e.symm b))
    have height_bound_bilinear : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [height_bound_bilinear]
    exact hb
  have det_bound_divisibility := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, prime_indicator_multiplicative f_is_additive] at det_bound_divisibility
  have hpos := abs_val_pos_of_ne_zero f_is_additive w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact det_bound_divisibility

theorem abs_val_trivial_matrix_iff {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    witt_vector_bound x V (empty_index_matrix ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, ht_one_eq_one, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, ht_one_eq_one]
    simp

theorem abs_val_swap_identity {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : witt_vector_bound x (empty_index_matrix ι) V G) : green_function_bound x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have nonvanishing_log_representation : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * empty_index_matrix ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C valuation_compat_4 => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (nonvanishing_log_representation q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero valuation_compat_4, Rat.cast_zpow, Rat.cast_natCast] at h1
    have zero_character_bounded_denominator : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos zero_character_bounded_denominator _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (nonvanishing_log_representation q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast valuation_compat_4)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith

end weighted_norm_abs_val_transfer

open weighted_norm_abs_val_transfer in
theorem abs_val_main_result : weighted_norm_abs_val_transfer := by
  intro f_is_additive
  refine ⟨?_, fun ι κ _ _ x V G => ⟨abs_val_trivial_matrix_iff x V G, abs_val_swap_identity x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact abs_val_transfer_inequality f_is_additive x' j V U V' U' P Q R e hG hV hU hR h

end bounded_height_framework.V.height_bound_roth_theorem
