import Mathlib
import Proofs.cyclotomic_quotient_cardinality
import Proofs.exact_sequence_invariants
import Proofs.finite_group_cardinality
import Proofs.kernel_complex_exact_sequence
import Proofs.exact_sequence_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private lemma nat_card_eq_zero_iff_not_finite (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem end_power_subgroup_transfer (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (f_cod_restrict : AddMonoid.End H) (h_mem_filter_2 : ∀ h : H, (f_cod_restrict h : A) = σ h) :
    (finite_kernel_image_at_n f_cod_restrict n ↔ finite_kernel_image_at_n σ n) ∧ rational_cardinality_ratio f_cod_restrict n = rational_cardinality_ratio σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (f_cod_restrict ⟨x, hx⟩).2
    rw [h_mem_filter_2] at this
    exact this
  let rat_alg_hom : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have h_quotient_sigma : ∀ a : A, rat_alg_hom (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have semiconj_quotient_sigma : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ rat_alg_hom :=
    fun a => (h_quotient_sigma a).symm
  have h_semiconj_val : Function.Semiconj (Subtype.val : H → A) f_cod_restrict σ := fun h => h_mem_filter_2 h
  have hQ : rat_alg_hom ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(rat_alg_hom ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (semiconj_quotient_sigma.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have term_odirzr : f_cod_restrict ^ n = 1 := by
    ext h
    show ((⇑(f_cod_restrict ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (h_semiconj_val.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have h_flatness_2 : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (f_cod_restrict a) = σ (H.subtype a) := fun a => h_mem_filter_2 a
  have h_succ_embedding : ∀ b : A, QuotientAddGroup.mk' H (σ b) = rat_alg_hom (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨h_finite_chars, hQq⟩ := finite_order_endomorphism_properties rat_alg_hom n hQ
  obtain ⟨h_log_height_nonneg_2, h_q_plus_one_bound⟩ := h_finite_chars
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    snake_lemma_periodic_exact f_cod_restrict σ rat_alg_hom n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_flatness_2 hfσ h_succ_embedding term_odirzr hσ hQ
  have ex := short_exact_sequence_invariant_product f_cod_restrict σ rat_alg_hom n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_flatness_2 hfσ h_succ_embedding
    term_odirzr hσ hQ
  have i0 : Finite (quotient_ker_one_minus_sigma_mod_range f_cod_restrict n) ↔ Finite (quotient_ker_one_minus_sigma_mod_range σ n) := by
    constructor
    · intro h
      exact exact_middle_finite f₀ f₁ e₀
    · intro h
      exact exact_middle_finite f₅ f₀ e₅
  have i_two_ge_one : Finite (quotient_ker_sum_mod_range_one_minus_sigma f_cod_restrict n) ↔ Finite (quotient_ker_sum_mod_range_one_minus_sigma σ n) := by
    constructor
    · intro h
      exact exact_middle_finite f₃ f₄ e₃
    · intro h
      exact exact_middle_finite f₂ f₃ e₂
  have iff : finite_kernel_image_at_n f_cod_restrict n ↔ finite_kernel_image_at_n σ n := by
    unfold finite_kernel_image_at_n
    rw [i0, i_two_ge_one]
  refine ⟨iff, ?_⟩
  by_cases hfin : finite_kernel_image_at_n f_cod_restrict n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨h_log_height_nonneg_2, h_q_plus_one_bound⟩
    rw [heq, hQq, mul_one]
  · have h_frobenius : ¬ finite_kernel_image_at_n σ n := fun h => hfin (iff.mpr h)
    unfold finite_kernel_image_at_n at hfin h_frobenius
    unfold rational_cardinality_ratio
    by_cases h0 : Finite (quotient_ker_one_minus_sigma_mod_range f_cod_restrict n)
    · have h1 : ¬ Finite (quotient_ker_sum_mod_range_one_minus_sigma f_cod_restrict n) := fun h => hfin ⟨h0, h⟩
      have h_coeff_eq_5 : ¬ Finite (quotient_ker_sum_mod_range_one_minus_sigma σ n) := fun h => h1 (i_two_ge_one.mpr h)
      rw [(nat_card_eq_zero_iff_not_finite _).mpr h1, (nat_card_eq_zero_iff_not_finite _).mpr h_coeff_eq_5]
      simp
    · have k_nonneg : ¬ Finite (quotient_ker_one_minus_sigma_mod_range σ n) := fun h => h0 (i0.mpr h)
      rw [(nat_card_eq_zero_iff_not_finite _).mpr h0, (nat_card_eq_zero_iff_not_finite _).mpr k_nonneg]
      simp

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
