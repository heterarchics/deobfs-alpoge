module
public import Proofs.finset_update_family
public import Proofs.zmod_crt_bijection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem divisor_is_positive {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem chinese_remainder_component_formula {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : uniform_ball D N)
    (r : uniform_ball D (N₁ / s)) (j : D) : (field_combine_mod s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := divisor_is_positive hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem crt_pair_bijective {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : uniform_ball D N × uniform_ball D (N₁ / s) => (field_combine_mod s p.1 p.2, field_residual_div s p.1 p.2) := by
  have hs0 : 0 < s := divisor_is_positive hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [chinese_remainder_component_formula hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [chinese_remainder_component_formula hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_r_le_r_prime : r = r' := funext hr
    subst h_r_le_r_prime
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [field_residual_div, sub_left_inj] at e2
      have hb : ∀ y : uniform_ball D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have finset_product_norm_ratio := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at finset_product_norm_ratio
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, finset_product_norm_ratio]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [uniform_ball, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem crt_family_bijective {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, uniform_ball D (N i)) × (∀ i, uniform_ball D (N₁ i / s)) =>
      ((fun i => (field_combine_mod s (p.1 i) (p.2 i) : uniform_ball D (N₁ i))),
        (fun i => (field_residual_div s (p.1 i) (p.2 i) : uniform_ball D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (crt_pair_bijective (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (uniform_ball D (N i)) * Fintype.card (uniform_ball D (N₁ i / s)) =
        Fintype.card (uniform_ball D (N₁ i)) * Fintype.card (uniform_ball D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (crt_pair_bijective (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem crt_preserves_independence {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, saturation_set → uniform_ball D (N i)} {R : ∀ i, saturation_set → uniform_ball D (N₁ i / s)}
    (h : proper_analytic_action_data (pair_height_add (fun o i => T i o) (fun o i => R i o))) :
    proper_analytic_action_data (pair_height_add (fun o i => (field_combine_mod s (T i o) (R i o) : uniform_ball D (N₁ i)))
      (fun o i => (field_residual_div s (T i o) (R i o) : uniform_ball D (N i / s)))) := by
  exact independent_family_measure.equiv_preserves_valid_config h (Equiv.ofBijective _ (crt_family_bijective (D := D) s N N₁ hs))

theorem crt_preserves_independence_with_v {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, saturation_set → uniform_ball D (N i)} {R : ∀ i, saturation_set → uniform_ball D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : saturation_set → Θ)
    (h : proper_analytic_action_data (pair_height_add V (pair_height_add (fun o i => T i o) (fun o i => R i o)))) :
    proper_analytic_action_data (pair_height_add V (pair_height_add (fun o i => (field_combine_mod s (T i o) (R i o) : uniform_ball D (N₁ i)))
      (fun o i => (field_residual_div s (T i o) (R i o) : uniform_ball D (N i / s))))) := by
  exact independent_family_measure.equiv_preserves_valid_config h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (crt_family_bijective (D := D) s N N₁ hs)))

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer
