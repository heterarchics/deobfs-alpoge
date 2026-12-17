import Proofs.derivation_presentation_structure
import Proofs.geometric_height_conjecture

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.full_equivalence_data
open Polynomial IntermediateField KaehlerDifferential
variable {F K : Type} [Field F] [Field K] [Algebra F K] {u : K} {W W' : ValuationSubring K}

theorem aeval_fin_bot_in_adjoin (o : Over F W) (h : u ∈ W) (p : F[X]) : aeval u p ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (o a) (pow_mem h n)

theorem valuation_unit_iff_not_less_than_one {f : K} : W.valuation f = 1 ↔ f ≠ 0 ∧ f ∈ W ∧ f⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨by rintro rfl; simp at h, h.le, by simp [h]⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  exact le_antisymm h1 ((inv_le_one₀ (by simpa [zero_lt_iff] using h0)).1 h2)

theorem val_algebraMap_eq_id (o : Over F W) {a : F} (h : a ≠ 0) : W.valuation (algebraMap F K a) = 1 :=
  valuation_unit_iff_not_less_than_one.2 ⟨by simpa using h, o a, by simpa using o a⁻¹⟩

theorem div_by_val_lt_mem_V {f : K} (h : W.valuation f < 1) : f ∈ W := (W.valuation_le_one_iff _).1 h.le

theorem not_mem_implies_inverse_valuation_lt_one {f : K} (h : f ∉ W) : W.valuation f⁻¹ < 1 := by
  rw [← W.valuation_le_one_iff, not_le] at h
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

theorem division_in_ring {f g : K} (h : W.valuation f ≤ W.valuation g) : f / g ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem adjoin_shift_eq_top (hu : F⟮u⟯ = ⊤) (a : F) : F⟮u - algebraMap F K a⟯ = ⊤ := by
  rw [eq_top_iff, ← hu, adjoin_simple_le_iff]
  simpa using add_mem (mem_adjoin_simple_self F (u - algebraMap F K a)) (IntermediateField.algebraMap_mem _ a)

theorem adjoin_inverse_eq_top_valuation_pullback_construction (hu : F⟮u⟯ = ⊤) : F⟮u⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← hu, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F u⁻¹)

theorem fraction_ring_representation (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {f : K} (hf : f ∈ W) :
    ∃ p q : F[X], W.valuation (aeval u q) = 1 ∧ f = aeval u p / aeval u q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F f).1 (hu ▸ mem_top)
  by_cases hs : aeval u s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨p, q, c, hc, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' r s (by rintro rfl; simp at hs)
  rw [map_mul, mul_eq_zero, not_or] at hs
  rw [map_mul, map_mul, mul_div_mul_left _ _ hs.1] at hf ⊢
  refine ⟨p, q, ?_, rfl⟩
  obtain ⟨a, b, hab⟩ := hc.isCoprime
  have e := congrArg (aeval u) hab
  simp only [map_add, map_mul, map_one] at e
  refine valuation_unit_iff_not_less_than_one.2 ⟨hs.2, aeval_fin_bot_in_adjoin o h q, ?_⟩
  have : (aeval u q)⁻¹ = aeval u a * (aeval u p / aeval u q) + aeval u b := by
    have := hs.2
    field_simp
    linear_combination -e
  rw [this]
  exact add_mem (mul_mem (aeval_fin_bot_in_adjoin o h a) hf) (aeval_fin_bot_in_adjoin o h b)

theorem val_subtraction (o : Over F W) (h : u ∈ W) (p : F[X]) :
    W.valuation (aeval u p - algebraMap F K (p.coeff 0)) ≤ W.valuation u := by
  have e := congrArg (aeval u) (X_mul_divX_add p)
  simp only [map_add, map_mul, aeval_X, aeval_C] at e
  rw [← e, add_sub_cancel_right, map_mul]
  exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (aeval_fin_bot_in_adjoin o h _))

theorem membership_iff_integrality (o : Over F W) (h : W.valuation u < 1) (p : F[X]) :
    W.valuation (aeval u p) = 1 ↔ p.coeff 0 ≠ 0 := by
  have e := (val_subtraction o (div_by_val_lt_mem_V h) p).trans_lt h
  refine ⟨fun h1 h0 => by simp [h0, h1] at e, fun h0 => ?_⟩
  rw [← val_algebraMap_eq_id o h0] at e ⊢
  exact Valuation.map_eq_of_sub_lt _ e

theorem pair_AD_satisfies (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : W.valuation u < 1) {f : K} (hf : W.valuation f < 1) :
    W.valuation f ≤ W.valuation u := by
  obtain ⟨p, q, hq, rfl⟩ := fraction_ring_representation hu o (div_by_val_lt_mem_V h) (div_by_val_lt_mem_V hf)
  rw [map_div₀, hq, div_one] at hf ⊢
  have h0 : p.coeff 0 = 0 := by_contra fun h0 => hf.ne ((membership_iff_integrality o h p).2 h0)
  simpa [h0] using val_subtraction o (div_by_val_lt_mem_V h) p

theorem le_of_log_le_log (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : u ∈ W) (h' : u ∈ W')
    (H : ∀ q : F[X], W.valuation (aeval u q) = 1 → W'.valuation (aeval u q) = 1) : W ≤ W' := by
  intro f hf
  obtain ⟨p, q, hq, rfl⟩ := fraction_ring_representation hu o h hf
  exact division_in_ring (by rw [H q hq, W'.valuation_le_one_iff]; exact aeval_fin_bot_in_adjoin o' h' p)

theorem unique_2 (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : W.valuation u < 1) (h' : W'.valuation u < 1) :
    W = W' :=
  le_antisymm (le_of_log_le_log hu o o' (div_by_val_lt_mem_V h) (div_by_val_lt_mem_V h') fun q e => (membership_iff_integrality o' h' q).2 ((membership_iff_integrality o h q).1 e))
    (le_of_log_le_log hu o' o (div_by_val_lt_mem_V h') (div_by_val_lt_mem_V h) fun q e => (membership_iff_integrality o h q).2 ((membership_iff_integrality o' h' q).1 e))

theorem var_selector (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : W.valuation u < 1) : W ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties F K := by
  refine ⟨o, fun f hf => ?_⟩
  obtain ⟨p, q, hq, rfl⟩ := fraction_ring_representation hu o (div_by_val_lt_mem_V h) hf
  have h0 := (membership_iff_integrality o h q).1 hq
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have e := (val_subtraction o (div_by_val_lt_mem_V h) (p - C (p.coeff 0 / q.coeff 0) * q)).trans_lt h
  rw [div_sub' (valuation_unit_iff_not_less_than_one.1 hq).1, map_div₀, hq, div_one, mul_comm]
  simpa [h0] using e

theorem expand_by_count (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {f : K} (hf : f ∈ W) : ∃ e ∈ W, D F K f = e • D F K u := by
  obtain ⟨p, q, hq, rfl⟩ := fraction_ring_representation hu o h hf
  refine ⟨(aeval u q)⁻¹ ^ 2 * (aeval u q * aeval u (derivative p) - aeval u p * aeval u (derivative q)),
    mul_mem (pow_mem (valuation_unit_iff_not_less_than_one.1 hq).2.2 _) (sub_mem (mul_mem (aeval_fin_bot_in_adjoin o h _) (aeval_fin_bot_in_adjoin o h _))
      (mul_mem (aeval_fin_bot_in_adjoin o h _) (aeval_fin_bot_in_adjoin o h _))), ?_⟩
  rw [Derivation.leibniz_div, Derivation.comp_aeval_eq, Derivation.comp_aeval_eq, mul_smul, sub_smul, mul_smul,
    mul_smul]

theorem triple_from_pair (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) (h0 : D F K u ≠ 0) (s : K) :
    s • D F K u ∈ kaehler_submodule_span_bounded_height_framework F (W : Set K) ↔ s ∈ W := by
  refine ⟨fun hs => ?_, fun hs => Submodule.subset_span ⟨s, hs, u, h, rfl⟩⟩
  suffices H : ∀ ω ∈ kaehler_submodule_span_bounded_height_framework F (W : Set K), ∃ e ∈ W, ω = e • D F K u by
    obtain ⟨e, he, H⟩ := H _ hs
    rwa [smul_left_injective K h0 H]
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, f, hf, rfl⟩ := hx
    obtain ⟨e, he, H⟩ := expand_by_count hu o h hf
    exact ⟨c * e, mul_mem hc he, by rw [H, mul_smul]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := hy
    exact ⟨e + e', add_mem he coroot_commutes_with_other_e, by rw [add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨algebraMap F K a * e, mul_mem (o a) he, by rw [mul_smul, algebraMap_smul]⟩

theorem chain_polynomial (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {t τ c : K} (ht : D F K t ≠ 0)
    (e : D F K t = τ • D F K u) (hc : c ≠ 0) (H : ∀ s : K, s • D F K t ∈ kaehler_submodule_span_bounded_height_framework F (W : Set K) ↔ s / c ∈ W) :
    W.valuation (c * τ) = 1 := by
  have h0 : D F K u ≠ 0 := fun h => ht (by rw [e, h, smul_zero])
  have h1 : τ ≠ 0 := fun h => ht (by rw [e, h, zero_smul])
  simp only [e, ← mul_smul, triple_from_pair hu o h h0] at H
  refine valuation_unit_iff_not_less_than_one.2 ⟨mul_ne_zero hc h1, (H c).2 (by simp [hc]), ?_⟩
  rw [mul_inv_rev, ← div_eq_mul_inv]
  exact (H _).1 (by simp [h1])

theorem ratio_def {w : K} (hu : F⟮u⟯ = ⊤) (hw : F⟮w⟯ = ⊤) (o : Over F W) (o' : Over F W') (h1 : W.valuation u < 1)
    (h2 : W.valuation w < 1) (h3 : W'.valuation u⁻¹ < 1) (h4 : W'.valuation w⁻¹ < 1) (V : ValuationSubring K)
    (v : Over F V) : u / w ∈ V := by
  by_cases a : V.valuation w < 1
  · obtain rfl := unique_2 hw v o a h2
    exact division_in_ring (pair_AD_satisfies hw v h2 h1)
  by_cases b : u ∈ V
  · exact division_in_ring (((V.valuation_le_one_iff _).2 b).trans (not_lt.1 a))
  obtain rfl := unique_2 (adjoin_inverse_eq_top_valuation_pullback_construction hu) v o' (not_mem_implies_inverse_valuation_lt_one b) h3
  simpa [div_eq_mul_inv, mul_comm] using division_in_ring (pair_AD_satisfies (adjoin_inverse_eq_top_valuation_pullback_construction hu) v h3 h4)

theorem valuation_aeval_bound_integrality_adjoin_valuation (o : Over F W) (p : F[X]) :
    W.valuation (aeval u p) ≤ max 1 (W.valuation u) ^ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans
    ((pow_le_pow_left' (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))

def denominator_clearing_pair_valuation_construction (F : Type) [Field F] [Algebra F K] (u : K) (W W' : ValuationSubring K) : Prop := ∃ m > 0, ∃ g : K,
  (∀ V, Over F V → V.valuation g ≤ max 1 (V.valuation u) ^ m) ∧ W.valuation g = max 1 (W.valuation u) ^ m ∧
    W'.valuation g ≠ max 1 (W'.valuation u) ^ m

theorem not_le_implies_separating_element (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : u ∈ W) (n : ¬ W ≤ W') :
    denominator_clearing_pair_valuation_construction F u W W' := by
  have h1 := max_eq_left ((W.valuation_le_one_iff _).2 h)
  by_cases h' : u ∈ W'
  · have := mt (le_of_log_le_log hu o o' h h') n
    push Not at this
    obtain ⟨q, hq, hq'⟩ := this
    refine ⟨q.natDegree + 1, by omega, aeval u q, fun V v => (valuation_aeval_bound_integrality_adjoin_valuation v q).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)), by rw [h1, one_pow, hq], ?_⟩
    rwa [max_eq_left ((W'.valuation_le_one_iff _).2 h'), one_pow]
  · rw [← W'.valuation_le_one_iff, not_le] at h'
    exact ⟨1, one_pos, 1, fun V _ => by simp, by simp [h1], by simpa [max_eq_right h'.le] using h'.ne⟩

theorem not_le_implies_separating_element_general (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (n : ¬ W ≤ W') : denominator_clearing_pair_valuation_construction F u W W' := by
  by_cases h : u ∈ W
  · exact not_le_implies_separating_element hu o o' h n
  have h0 : u ≠ 0 := by rintro rfl; exact h (zero_mem _)
  obtain ⟨m, hm, g, h1, h2, h3⟩ := not_le_implies_separating_element (adjoin_inverse_eq_top_valuation_pullback_construction hu) o o' (div_by_val_lt_mem_V (not_mem_implies_inverse_valuation_lt_one h)) n
  have v0 : ∀ V : ValuationSubring K, V.valuation u ≠ 0 := fun V => by simpa using h0
  have e : ∀ V : ValuationSubring K, max 1 (V.valuation u) = V.valuation u * max 1 (V.valuation u⁻¹) := fun V => by
    rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ (v0 V), max_comm]
  refine ⟨m, hm, u ^ m * g, fun V v => ?_, ?_, ?_⟩ <;> rw [e, map_mul, map_pow, mul_pow]
  · exact mul_le_mul' le_rfl (h1 V v)
  · rw [h2]
  · exact fun H => h3 (mul_left_cancel₀ (pow_ne_zero _ (v0 _)) H)

def main_comparison (u : K) : Fin 3 → K := ![u, u - 1, u⁻¹]

theorem test_elements_generate_top (hu : F⟮u⟯ = ⊤) (k : Fin 3) : F⟮main_comparison u k⟯ = ⊤ := by
  fin_cases k
  exacts [hu, by simpa [main_comparison] using adjoin_shift_eq_top hu 1, adjoin_inverse_eq_top_valuation_pullback_construction hu]

theorem inverse_not_small_valuation (h0 : u ≠ 0) (h : u ∈ W) : ¬ W.valuation u⁻¹ < 1 := by
  rw [map_inv₀, not_lt]
  exact (one_le_inv₀ (by simpa [zero_lt_iff] using h0)).2 ((W.valuation_le_one_iff _).2 h)

theorem union_translated_tiles (o : Over F W) {a b : F} (h : W.valuation (u - algebraMap F K a) < 1)
    (h' : W.valuation (u - algebraMap F K b) < 1) : a = b := by
  have e := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub] at e
  exact by_contra fun n => e.ne (val_algebraMap_eq_id o (sub_ne_zero.2 n))

theorem valuation_lt_one_implies_mem_valuation_pullback_construction_3 (o : Over F W) {a : F} (h : W.valuation (u - algebraMap F K a) < 1) : u ∈ W := by
  simpa using add_mem (div_by_val_lt_mem_V h) (o a)

theorem three_transforms_not_in_unit_ball (o : Over F W) (h0 : u ≠ 0) {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1)
    (h : W.valuation (u - algebraMap F K a) < 1) (k : Fin 3) : ¬ W.valuation (main_comparison u k) < 1 := fun e => by
  fin_cases k
  exacts [a0 (union_translated_tiles o h (by simpa [main_comparison] using e)), a1 (union_translated_tiles o h (by simpa [main_comparison] using e)),
    inverse_not_small_valuation h0 (valuation_lt_one_implies_mem_valuation_pullback_construction_3 o h) e]

theorem transforms_valuation_uniqueness (o : Over F W) (h0 : u ≠ 0) {j k : Fin 3} (h : W.valuation (main_comparison u j) < 1)
    (h' : W.valuation (main_comparison u k) < 1) : j = k := by
  have a : W.valuation u < 1 → W.valuation (u - 1) < 1 → False := fun e e' =>
    zero_ne_one (union_translated_tiles (u := u) o (a := 0) (b := 1) (by simpa using e) (by simpa using e'))
  have b : W.valuation u < 1 → W.valuation u⁻¹ < 1 → False := fun e => inverse_not_small_valuation h0 (div_by_val_lt_mem_V e)
  have c : W.valuation (u - 1) < 1 → W.valuation u⁻¹ < 1 → False := fun e =>
    inverse_not_small_valuation h0 (valuation_lt_one_implies_mem_valuation_pullback_construction_3 o (a := 1) (by simpa using e))
  fin_cases j <;> fin_cases k
  exacts [rfl, (a h h').elim, (b h h').elim, (a h' h).elim, rfl, (c h h').elim, (b h' h).elim, (c h' h).elim, rfl]

theorem unit_valuation_is_one_valuation_pullback_construction {f : K} (h : f ∈ W) (n : ¬ W.valuation f < 1) : W.valuation f = 1 :=
  le_antisymm ((W.valuation_le_one_iff _).2 h) (not_lt.1 n)

def reduction_candidate_def (u f : K) (W : ValuationSubring K) : Prop := f ∈ W ∧ ((∃ k, W.valuation (main_comparison u k) < 1) →
  W.valuation f < 1) ∧ ∀ b ∈ W, ((∃ k, W.valuation (main_comparison u k) < 1) → W.valuation b < 1) → b / f ∈ W

theorem u_times_u_minus_one_is_candidate (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h : u ∈ W) : reduction_candidate_def u (u * (u - 1)) W := by
  have h1 := sub_mem h (one_mem W)
  have a : W.valuation u < 1 → W.valuation (u - 1) = 1 := fun e =>
    unit_valuation_is_one_valuation_pullback_construction h1 fun e' => absurd (transforms_valuation_uniqueness (j := 0) (k := 1) o h0 e e') (by decide)
  have b : W.valuation (u - 1) < 1 → W.valuation u = 1 := fun e' =>
    unit_valuation_is_one_valuation_pullback_construction h fun e => absurd (transforms_valuation_uniqueness (j := 0) (k := 1) o h0 e e') (by decide)
  refine ⟨mul_mem h h1, fun ⟨k, e⟩ => ?_, fun f hf H => division_in_ring ?_⟩ <;> rw [map_mul]
  · fin_cases k
    exacts [by rw [a e, mul_one]; exact e, by rw [b e, one_mul]; exact e, (inverse_not_small_valuation h0 h e).elim]
  · by_cases e : W.valuation u < 1
    · rw [a e, mul_one]
      exact pair_AD_satisfies hu o e (H ⟨0, e⟩)
    rw [unit_valuation_is_one_valuation_pullback_construction h e, one_mul]
    by_cases e' : W.valuation (u - 1) < 1
    · exact pair_AD_satisfies (test_elements_generate_top hu 1) o e' (H ⟨1, e'⟩)
    · rwa [unit_valuation_is_one_valuation_pullback_construction h1 e', W.valuation_le_one_iff]

theorem u_inv_is_candidate_when_inverse_in_W (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h : u⁻¹ ∈ W) (h1 : W.valuation (1 - u⁻¹) = 1) :
    reduction_candidate_def u u⁻¹ W ∧ (u ∈ W → W.valuation (u⁻¹ / (u * (u - 1))) = 1) := by
  have a : W.valuation (u - 1) = W.valuation u := by
    rw [show u - 1 = u * (1 - u⁻¹) by field_simp, map_mul, h1, mul_one]
  have b : ¬ W.valuation u < 1 := by simpa using inverse_not_small_valuation (inv_ne_zero h0) h
  refine ⟨⟨h, fun ⟨k, e⟩ => ?_, fun f hf H => division_in_ring ?_⟩, fun m => by simp [a, unit_valuation_is_one_valuation_pullback_construction m b]⟩
  · fin_cases k
    exacts [(b e).elim, (b (a ▸ e)).elim, e]
  · by_cases e : W.valuation u⁻¹ < 1
    · exact pair_AD_satisfies (adjoin_inverse_eq_top_valuation_pullback_construction hu) o e (H ⟨2, e⟩)
    · rwa [unit_valuation_is_one_valuation_pullback_construction h e, W.valuation_le_one_iff]

open Classical in
theorem valuation_of_reduction_denominator (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {t τ c : K} (ht : D F K t ≠ 0)
    (e : D F K t = τ • D F K u) (hc : c ≠ 0) (H : ∀ s : K, s • D F K t ∈ kaehler_submodule_span_bounded_height_framework F (W : Set K) ↔ s / c ∈ W) :
    W.valuation (c / if u ∈ W then u * (u - 1) else u⁻¹) =
      W.valuation (τ * (u * (u - 1)))⁻¹ * max 1 (W.valuation u) := by
  have h2 : τ ≠ 0 := fun h => ht (by rw [e, h, zero_smul])
  split_ifs with h
  · rw [max_eq_left ((W.valuation_le_one_iff _).2 h), ← chain_polynomial hu o h ht e hc H, ← map_mul]
    congr 1
    field_simp
  · have d := (D F K).leibniz_inv u⁻¹
    rw [inv_inv] at d
    have g := chain_polynomial (adjoin_inverse_eq_top_valuation_pullback_construction hu) o (div_by_val_lt_mem_V (not_mem_implies_inverse_valuation_lt_one h)) ht (by rw [e, d, ← mul_smul]) hc H
    rw [max_eq_right (not_le.1 (mt (W.valuation_le_one_iff _).1 h)).le, ← map_mul,
      show c / u⁻¹ = -(c * (τ * -u ^ 2) * (1 - u⁻¹) * ((τ * (u * (u - 1)))⁻¹ * u)) by field_simp,
      Valuation.map_neg, map_mul, map_mul, g, W.valuation.map_one_sub_of_lt (not_mem_implies_inverse_valuation_lt_one h), one_mul, one_mul]

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.full_equivalence_data
