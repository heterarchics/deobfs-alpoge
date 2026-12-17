module
public import Proofs.eisenstein_galois_main

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix ComplexConjugate
open scoped MatrixGroups

namespace valuation_ring_norm_properties

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ}

def valuation_ring_subring_valuation_ring_norm_properties (boolean_component_weight : IsNonarchimedean v) : Subring ℂ where
  carrier := {z | ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1}
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, by simp, by rw [map_mul]; nlinarith [v.nonneg a, v.nonneg b]⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, by simp, (boolean_component_weight a b).trans (max_le ha hb)⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, by simp, by rwa [map_neg_eq_map]⟩

variable {p : ℕ} [Fact p.Prime]

theorem std_add_char_pth_power : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

theorem std_add_char_unit_norm (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ) * conj (ZMod.stdAddChar t : ℂ) = 1 := by
  rw [Complex.mul_conj', AddChar.norm_apply]; simp

theorem roots_of_unity_closed_under_conj {z : ℂ} (hz : z ∈ cyclotomic_subring p) : conj z ∈ cyclotomic_subring p := by
  have hζ : conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) := by
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, std_add_char_pth_power]
    calc conj (ZMod.stdAddChar (1 : ZMod p) : ℂ)
        = ((ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p)) *
            conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, std_add_char_unit_norm, mul_one]
  have hle : cyclotomic_subring p ≤ (cyclotomic_subring p).comap (starRingEnd ℂ) := by
    unfold cyclotomic_subring
    rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Subring.mem_comap, hζ]
    exact pow_mem (Subring.subset_closure (Set.mem_singleton _)) _
  exact hle hz

theorem rep_matrix_entry_norm {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ)
    (g : SL(2, ZMod p)) (x y : ZMod p) (hz : ρ g x y ≠ 0) :
    ρ g x y * conj (ρ g x y) = (p : ℂ)⁻¹ ∨ ρ g x y * conj (ρ g x y) = 1 := by
  have hU : ∑ y, ρ g x y * conj (ρ g x y) = 1 := by
    have := congrFun (congrFun (hρ.1 g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  by_cases hg : g 1 0 = 0
  · obtain ⟨c, -, hc⟩ := hρ.2.2.2 g hg
    right
    simp only [hc] at hU hz ⊢
    split_ifs at hz ⊢ with hy
    · simpa [hy, mul_mul_mul_comm, scaled_additive_character, std_add_char_unit_norm] using hU
    · exact absurd rfl hz
  · obtain ⟨c, hc⟩ := hρ.2.2.1 g hg
    left
    simp only [hc, map_mul, mul_mul_mul_comm, scaled_additive_character, std_add_char_unit_norm, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at hU ⊢
    exact eq_inv_of_mul_eq_one_right hU

end valuation_ring_norm_properties

open valuation_ring_norm_properties in
theorem main_result_modular_forms_eisenstein_galois_4 : valuation_ring_norm_properties := by
  intro p _ ρ L v _ hρ boolean_component_weight hζ h_selector_def g x y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpL : v (p : L) = 1 := h_selector_def _ (by simp)
  have h_v_zeta_eq_one : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ valuation_ring_subring_valuation_ring_norm_properties boolean_component_weight := by
    set h_z_eq_kappa : L := ⟨_, hζ⟩ with h_mem_l
    refine ⟨h_z_eq_kappa, rfl, ?_⟩
    have h : h_z_eq_kappa ^ p = 1 := Subtype.ext (by simpa [h_mem_l] using std_add_char_pth_power)
    have := congrArg v h
    rw [map_pow, v.map_one] at this
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).mp this).le
  have hint : cyclotomic_subring p ≤ valuation_ring_subring_valuation_ring_norm_properties boolean_component_weight := by
    unfold cyclotomic_subring
    exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h_v_zeta_eq_one)
  have entry : ∀ z : ℂ, (p : ℂ) ^ 2 * z ∈ cyclotomic_subring p → ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1 := by
    intro z hz
    obtain ⟨a, ha, hva⟩ := hint hz
    refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
    · push_cast [ha]
      field_simp
    · rw [map_div₀, map_pow, hpL]
      simpa using hva
  obtain ⟨a, ha, hva⟩ := entry _ (hρ.2.1 g x y)
  refine ⟨a, ha, hva, fun hz => ?_⟩
  obtain ⟨b, hb, hvb⟩ := entry (conj (ρ g x y)) (by
    simpa using roots_of_unity_closed_under_conj (hρ.2.1 g x y))
  have hab : v (a * b) = 1 := by
    rcases rep_matrix_entry_norm hρ g x y hz with h | h
    · have : a * b = (p : L)⁻¹ := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_inv₀, hpL, inv_one]
    · have : a * b = 1 := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_one]
  rw [map_mul] at hab
  nlinarith [v.nonneg a, v.nonneg b]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
