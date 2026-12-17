import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem adapted_one (m : Ideal (𝓞 K)) : totally_positive_mod_m K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem totally_positive_mod_m.mul {a b : 𝓞 K} (ha : totally_positive_mod_m K M m a) (hb : totally_positive_mod_m K M m b) :
    totally_positive_mod_m K M m (a * b) := by
  obtain ⟨ha0, imaginary_part_inequality, h_a_pos⟩ := ha
  obtain ⟨corollary_Q, hb1, h_exponent_pos⟩ := hb
  refine ⟨mul_ne_zero ha0 corollary_Q, ?_, fun v boolean_component_weight => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ imaginary_part_inequality) hb1
  · have := mul_pos (h_a_pos v boolean_component_weight) (h_exponent_pos v boolean_component_weight)
    simpa [map_mul] using this

theorem ideal_congruent_refl (I : Ideal (𝓞 K)) : equiv_ideal_relation K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, adapted_one m, adapted_one m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem ideal_congruent_symm {I J : Ideal (𝓞 K)} (h : equiv_ideal_relation K M m I J) : equiv_ideal_relation K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hermitian_matrix_eq, h_nonvanishing_6, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, h_nonvanishing_6, hermitian_matrix_eq, he.symm⟩

theorem ideal_congruent_trans {I J L : Ideal (𝓞 K)} (h₁ : equiv_ideal_relation K M m I J)
    (h₂ : equiv_ideal_relation K M m J L) : equiv_ideal_relation K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hermitian_matrix_eq, h_nonvanishing_6, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_witness_76, h_entropy_bound_7, coroot_commutes_with_other_e⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, totally_positive_mod_m.mul ha hc, totally_positive_mod_m.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hermitian_matrix_eq.mul_left h_witness_76, h_nonvanishing_6.mul_left h_entropy_bound_7, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [coroot_commutes_with_other_e]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem ideal_congruent_mul {I J I' J' : Ideal (𝓞 K)} (h : equiv_ideal_relation K M m I J)
    (h' : equiv_ideal_relation K M m I' J') : equiv_ideal_relation K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hermitian_matrix_eq, h_nonvanishing_6, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_witness_76, h_entropy_bound_7, coroot_commutes_with_other_e⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, totally_positive_mod_m.mul ha hc, totally_positive_mod_m.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hermitian_matrix_eq.mul_left h_witness_76, h_nonvanishing_6.mul_left h_entropy_bound_7, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, coroot_commutes_with_other_e]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem ideal_congruent_cancel_mul {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : equiv_ideal_relation K M m (I * L) (J * L)) : equiv_ideal_relation K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hermitian_matrix_eq, h_nonvanishing_6, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, hermitian_matrix_eq, h_nonvanishing_6, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem ideal_coprime_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 left_kernel_of_one_minus_eps.1, hI.2.mul_left left_kernel_of_one_minus_eps.2⟩

theorem top_ideal_coprime (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem span_coprime_of_congruent_one {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
