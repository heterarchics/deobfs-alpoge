module
public import Proofs.gauss_sum_modular_bounds
public import Proofs.zmod_gauss_sum

@[expose] public section

namespace gauss_sum_counting_bounds

private theorem unit_count_mod_p_eq_filter (p c : ℕ) [NeZero c] (a₀ d₀ : ZMod p) :
    count_coprime_pairs_mod_p p c a₀ d₀ = (Finset.univ.filter fun u : (ZMod c)ˣ =>
      (((u : ZMod c).val : ℕ) : ZMod p) = a₀ ∧
        ((((u⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ZMod p) = d₀).card := by
  unfold count_coprime_pairs_mod_p
  symm
  apply Finset.card_nbij (fun u : (ZMod c)ˣ => ((u : ZMod c).val, ((u⁻¹ : (ZMod c)ˣ) : ZMod c).val))
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_, hu.2⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val, Units.mul_inv]
  · intro u _ v _ huv
    exact Units.ext (ZMod.val_injective _ (Prod.ext_iff.mp huv).1)
  · rintro ⟨a, d⟩ block_sign_matrix
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at block_sign_matrix
    obtain ⟨⟨ha, hd⟩, infimum_related_value, hpa, hpd⟩ := block_sign_matrix
    have hu : (a : ZMod c) * (d : ZMod c) = 1 := by
      rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact infimum_related_value
    let u : (ZMod c)ˣ := ⟨a, d, hu, by rw [mul_comm]; exact hu⟩
    refine ⟨u, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change (((a : ZMod c).val : ℕ) : ZMod p) = a₀
        rw [ZMod.val_cast_of_lt ha, hpa]
      · change (((d : ZMod c).val : ℕ) : ZMod p) = d₀
        rw [ZMod.val_cast_of_lt hd, hpd]
    · change ((a : ZMod c).val, (d : ZMod c).val) = (a, d)
      rw [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hd]

private theorem indicator_as_additive_character_sum (p c : ℕ) [NeZero c] (r : ZMod p) (y : ZMod c) :
    (if ((y.val : ℕ) : ZMod p) = r then (1 : ℂ) else 0) =
      ∑ h : ZMod c, gauss_sum_modular p c r h * ZMod.stdAddChar (h * y) := by
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have key : ∀ x : ℕ, ∑ h : ZMod c, (c : ℂ)⁻¹ * ZMod.stdAddChar (-(h * (x : ZMod c))) *
      ZMod.stdAddChar (h * y) = if (x : ZMod c) = y then 1 else 0 := by
    intro x
    have log_height_bound_2 : ∀ h : ZMod c, (c : ℂ)⁻¹ * ZMod.stdAddChar (-(h * (x : ZMod c))) *
        ZMod.stdAddChar (h * y) = (c : ℂ)⁻¹ * ZMod.stdAddChar (h * (y - (x : ZMod c))) := by
      intro h
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [log_height_bound_2, ← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar c),
      sub_eq_zero, ZMod.card]
    by_cases hxy : (x : ZMod c) = y
    · simp [hxy, hc]
    · simp [hxy, Ne.symm hxy]
  simp only [gauss_sum_modular, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [key]
  have h_nilpotent_3 : ∀ x ∈ (Finset.range c).filter (fun x : ℕ => (x : ZMod p) = r),
      (if (x : ZMod c) = y then (1 : ℂ) else 0) = if x = y.val then 1 else 0 := by
    intro x hx
    have hxc : x < c := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    congr 1
    apply propext
    constructor
    · rintro rfl
      exact (ZMod.val_cast_of_lt hxc).symm
    · rintro rfl
      exact ZMod.natCast_zmod_val y
  rw [Finset.sum_congr rfl h_nilpotent_3, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and]

theorem count_as_double_character_sum (p c : ℕ) [NeZero c] (a₀ d₀ : ZMod p) :
    (count_coprime_pairs_mod_p p c a₀ d₀ : ℂ) = ∑ h : ZMod c, ∑ k : ZMod c,
      gauss_sum_modular p c a₀ h * gauss_sum_modular p c d₀ k * ZMod.zmod_gauss_sum c h k := by
  rw [unit_count_mod_p_eq_filter, Finset.natCast_card_filter]
  calc
    _ = ∑ u : (ZMod c)ˣ, (if (((u : ZMod c).val : ℕ) : ZMod p) = a₀ then (1 : ℂ) else 0) *
          (if ((((u⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ZMod p) = d₀ then (1 : ℂ) else 0) := by
      simp_rw [ite_zero_mul_ite_zero, mul_one]
    _ = ∑ u : (ZMod c)ˣ, (∑ h : ZMod c, gauss_sum_modular p c a₀ h * ZMod.stdAddChar (h * (u : ZMod c))) *
          ∑ k : ZMod c, gauss_sum_modular p c d₀ k *
            ZMod.stdAddChar (k * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [indicator_as_additive_character_sum, indicator_as_additive_character_sum]
    _ = _ := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ZMod.zmod_gauss_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [AddChar.map_add_eq_mul]
      ring

end gauss_sum_counting_bounds
