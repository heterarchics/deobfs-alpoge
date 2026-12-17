import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    {b : Valuation Ω ℝ≥0} (hC : conjecture_bundle_reduced_basis_valuation) (conditional_select : gauss_valuation_axioms L b) (f a : F) :
    ∃ p : Polynomial Ω, gauss_valuation_poly b p = 1 ∧ (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → x.upper_tail_sup 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f ∧ x.val f = c ∧ ¬x.upper_tail_sup 0 a := by
  have fin : {x : valuation_subring_data_reduced_basis_valuation Ω F | x.upper_tail_sup 0 f ∧ ¬x.upper_tail_sup 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    · exact (hC.valuation_finite_support_3 Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.to_fin_conversion a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := conditional_select.is_match_at q
  have g_at_base : gauss_valuation_poly b q ≠ 0 := fun h => q0 ((conditional_select.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [conditional_select.mul, conditional_select.const, map_inv₀, ← hk, inv_mul_cancel₀ g_at_base], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.upper_tail_sup 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base _) (x.place_vanishes_at_power hC hx n)
    by_cases h : x.upper_tail_sup 0 a
    · simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.to_fin_conversion a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.upper_tail_sup n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.zero_algebraMap hC.trivial_on_base 1
        | succ n ih => simpa [pow_succ] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ih (x.val_reduction_step hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.val_mono_valuation_algebraic_properties_3 (by omega) (x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (h1 _) (reg r)) (Or.inr le_rfl))
  · have drop_first_var_aeval : q.coeff k ≠ 0 := fun h => g_at_base (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, drop_first_var_aeval, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem valuation_boundedness_from_six_hypotheses_valuation_residue_field_approximation_2 : valuation_boundedness_from_six_hypotheses_valuation_residue_field_approximation_3 := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have valuation_prime_not_dvd := hI L Ω F b S V hb hV f hf
  have g : ∀ i, valuation_subring_condition_Frame b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.val_ev_dominated_by_const i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.dependent_pair_type | V.is_wth_power_form f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.valuation_finite_support_3 L (S.K i) _
      (sub_ne_zero.2 (((k.val_ev_dominated_by_const i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.iff_le_valuation (sub_ne_zero.2 (((k.val_ev_dominated_by_const i f).1 (g i)).2 _))).1 (P.val_reduction_step hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx) (hb.1 x hx),
        fun i => hV.val_mul_le_one (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.zero_algebraMap hC.trivial_on_base 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.multiplicative_to_additive_valuation _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.v_add_le_one (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.zero_algebraMap hC.trivial_on_base c, fun i => by rwa [hV.ext]⟩, fun a ha => (valuation_prime_not_dvd a ha).1,
    fun a ha => (valuation_prime_not_dvd a ha).2.1, fun a ha => (valuation_prime_not_dvd a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.ultrametric_separation (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold valuation_reduction_data_reduced_basis_valuation.ev
    rw [hV.cast_zmod_add _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ((valuation_prime_not_dvd a ha).1 β hβ) ((valuation_prime_not_dvd a' ha').1 β hβ)
  · unfold valuation_reduction_data_reduced_basis_valuation.ev
    rw [hV.cast_zmod_mul _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ((valuation_prime_not_dvd a ha).1 β hβ) ((valuation_prime_not_dvd a' ha').1 β hβ)
  · unfold valuation_reduction_data_reduced_basis_valuation.ev
    rw [k.const _ c l h, β.2.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
  · have n := ((k.val_ev_dominated_by_const i f).1 (g i)).2
    obtain ⟨P, hP⟩ := torsion_point_exponential (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.upper_tail_sup 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.to_fin_conversion (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.upper_tail_sup 0 (V.red i f) := by
      simpa using hC.multiplicative_to_additive_valuation _ _ P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) (P.zero_algebraMap hC.trivial_on_base l)
    have h3 := (P.val_eq_zero_iff_nonunit hC (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1)).2 h1
    rw [P.val_subtraction hC h2 (P.zero_algebraMap hC.trivial_on_base l), P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
