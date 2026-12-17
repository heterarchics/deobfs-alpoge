import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem sign_function_squared_is_one (x : ℝ) : sign_as_complex x * sign_as_complex x = 1 := by
  unfold sign_as_complex
  split_ifs <;> norm_num

private theorem product_symmetric_difference_identity {ι : Type*} [DecidableEq ι] (f : ι → ℂ)
    (hf : ∀ i, f i * f i = 1) (A B : Finset ι) :
    (∏ i ∈ A, f i) * (∏ i ∈ B, f i) = ∏ i ∈ (A \ B) ∪ (B \ A), f i := by
  have hA : ∏ i ∈ A, f i = (∏ i ∈ A \ B, f i) * ∏ i ∈ A ∩ B, f i := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)),
      Finset.sdiff_inter_self_left]
  have hB : ∏ i ∈ B, f i = (∏ i ∈ B \ A, f i) * ∏ i ∈ A ∩ B, f i := by
    rw [Finset.inter_comm, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := B) (s₂ := A)),
      Finset.sdiff_inter_self_left]
  have hC : (∏ i ∈ A ∩ B, f i) * ∏ i ∈ A ∩ B, f i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hf i
  have hD : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
  rw [Finset.prod_union hD, hA, hB]
  calc (∏ i ∈ A \ B, f i) * (∏ i ∈ A ∩ B, f i) * ((∏ i ∈ B \ A, f i) * ∏ i ∈ A ∩ B, f i)
      = (∏ i ∈ A \ B, f i) * (∏ i ∈ B \ A, f i) *
          ((∏ i ∈ A ∩ B, f i) * ∏ i ∈ A ∩ B, f i) := by ring
    _ = (∏ i ∈ A \ B, f i) * ∏ i ∈ B \ A, f i := by rw [hC, mul_one]

theorem hecke_character_multiplication (c d : HeckeCharacter K) :
    ∃ e : HeckeCharacter K, e.modulus = c.modulus * d.modulus ∧
      ∀ I : Ideal (𝓞 K), e.toFun I = c.toFun I * d.toFun I := by
  classical
  refine ⟨{
    toFun := fun I => c.toFun I * d.toFun I
    modulus := c.modulus * d.modulus
    real_infinite_places := (c.real_infinite_places \ d.real_infinite_places) ∪ (d.real_infinite_places \ c.real_infinite_places)
    modulus_ne_bot := fun h => (Ideal.mul_eq_bot.1 h).elim c.modulus_ne_bot d.modulus_ne_bot
    map_top := by simp [c.map_top, d.map_top]
    map_mul := fun I J => by rw [c.map_mul, d.map_mul]; ring
    norm_le_one := fun I => by
      rw [norm_mul]
      calc ‖c.toFun I‖ * ‖d.toFun I‖ ≤ 1 * 1 :=
            mul_le_mul (c.norm_le_one I) (d.norm_le_one I) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    eq_zero_iff := fun I hI => by
      rw [mul_eq_zero, c.eq_zero_iff I hI, d.eq_zero_iff I hI, IsCoprime.mul_right_iff]
      tauto
    map_span := fun a ha h1 => by
      have h_coeff_eq_5 : a - 1 ∈ c.modulus * d.modulus := h1
      have hc : a - 1 ∈ c.modulus := Ideal.mul_le_left (I := c.modulus) (J := d.modulus) h_coeff_eq_5
      have hd : a - 1 ∈ d.modulus := Ideal.mul_le_right (I := c.modulus) (J := d.modulus) h_coeff_eq_5
      show c.toFun _ * d.toFun _ = _
      rw [c.map_span a ha hc, d.map_span a ha hd]
      exact product_symmetric_difference_identity _ (fun v => sign_function_squared_is_one _) _ _ }, rfl, fun I => rfl⟩

end

end invariant_function_structure.hecke_characters_and_lseries
