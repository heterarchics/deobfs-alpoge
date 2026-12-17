import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_valuation_submodule

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

def valuation_submodule_pair_valuation_submodule (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.upper_tail_sup n f}
  add_mem' ha hb := hL.multiplicative_to_additive_valuation k F P n _ _ ha hb
  zero_mem' := P.zero_base_valuation_arithmetic_laurent_series n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hL.trivial_on_base c) hf

theorem valuation_submodule_mem_iff_pair_valuation_submodule (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) (f : F) :
    f ∈ valuation_submodule_pair_valuation_submodule hL P n ↔ P.upper_tail_sup n f := Iff.rfl

theorem valuation_add_eq_min (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.to_fin_conversion a = n) (hb : P.upper_tail_sup (n + 1) b) : a + b ≠ 0 ∧ P.to_fin_conversion (a + b) = n := by
  have hsum : P.upper_tail_sup n (a + b) :=
    hL.multiplicative_to_additive_valuation k F P n _ _ (Or.inr ha.ge) (P.val_mono_valuation_algebraic_properties_3 (by omega) hb)
  have kernel_nonzero : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.val_neg_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨kernel_nonzero, ?_⟩
  rcases hsum with h | h
  · exact absurd h kernel_nonzero
  by_contra hlt
  have h2 : P.upper_tail_sup (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.upper_tail_sup (n + 1) a := by simpa using P.val_sub_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem valuation_of_scalar_map (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (a : k) (i : ℤ) :
    P.basis_enum z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.partial_sum_coeff_recovery k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.zero_base_valuation_arithmetic_laurent_series 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem valuation_one_from_frame_condition (hL : conjecture_bundle_reduced_basis_valuation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.to_fin_conversion g) (hK : Φ.K P = 0) : P.to_fin_conversion g = 1 := by
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := F)
  have hz := P.valuation_uniformizer_val hL.h_val_surjective
  obtain ⟨hDz, h_valuation_power⟩ := Φ.frame_derivative_and_K_identity hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value hL.frame_k_formula P hz
  have h_intro_var_43 : P.to_fin_conversion (Φ.D P.frame_K_of_other_place) = 0 := by omega
  have hE := (hL.h_derivation_coeff_formula k F P P.frame_K_of_other_place (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.to_fin_conversion g - 1)
  simp only [Derivation.coe_restrictScalars, hD, h_intro_var_43, Derivation.zero_apply, zero_add] at hE
  have h_card_icc : P.to_fin_conversion g - 1 + 1 - P.to_fin_conversion g = 0 := by ring
  rw [h_card_icc, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    valuation_of_scalar_map hL P hz] at hE
  have hm : P.to_fin_conversion g - 1 - 0 + 1 = P.to_fin_conversion g := by ring
  rw [hm] at hE
  by_contra kernel_nonzero
  have hne' : P.to_fin_conversion g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.coeff_nonvanishing k F P P.frame_K_of_other_place (Φ.D P.frame_K_of_other_place) hz hDz).2
  rw [h_intro_var_43] at hc1
  have norm_inv_two_complex_le_one := (hL.coeff_nonvanishing k F P P.frame_K_of_other_place g hz hg).2
  have hc3 : ((P.to_fin_conversion g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) norm_inv_two_complex_le_one hE.symm

theorem surj_units_and_elements (hL : conjecture_bundle_reduced_basis_valuation) {U : Submodule k F} {E : divisor_data k F} (hU : independent_pair_structure U E)
    (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.to_fin_conversion u = -E P := by
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (valuation_submodule_pair_valuation_submodule hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, add_order_eq_n⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, valuation_submodule_mem_iff_pair_valuation_submodule] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.upper_tail_sup (-E P) x.1 := (hL.valuation_ring_membership k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, valuation_submodule_mem_iff_pair_valuation_submodule, valuation_subring_data_reduced_basis_valuation.upper_tail_sup,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end bounded_height_framework.reduced_basis_valuation.Pair.pair_valuation_submodule
