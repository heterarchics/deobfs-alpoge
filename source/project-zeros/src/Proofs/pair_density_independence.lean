module

public import Proofs.zeta_approximation_sieve

@[expose] public section

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.density_and_independence_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem zmod_filter_card_upper_bound (U : ℕ) [NeZero U] (k : ℕ) [DecidablePred fun a : ZMod U => U ≤ a.val + k] :
    (Finset.univ.filter fun a : ZMod U => U ≤ a.val + k).card ≤ k := by
  calc _ ≤ (Finset.Ico (U - k) U).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_Ico,
            Set.mem_Ico] at ha ⊢
          exact ⟨by omega, ZMod.val_lt a⟩
        · intro a _ b _ hab
          exact ZMod.val_injective U hab
    _ ≤ k := by rw [Nat.card_Ico]; omega

theorem zmod_lt_filter_card_bound (U : ℕ) [NeZero U] (k : ℕ) [DecidablePred fun a : ZMod U => a.val < k] :
    (Finset.univ.filter fun a : ZMod U => a.val < k).card ≤ k := by
  calc _ ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_range,
            Set.mem_Iio] at ha ⊢
          exact ha
        · intro a _ b _ hab
          exact ZMod.val_injective U hab
    _ = k := Finset.card_range k

theorem pair_density_bound {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : product_finite_type → ZMod U) (B : product_finite_type → Γ)
    (h : uniform_random_variable fun o => (A o, B o)) (Q : ZMod U → Γ → Prop) [DecidableRel Q]
    {G : ℕ} (hQ : ∀ b, (Finset.univ.filter fun a : ZMod U => Q a b).card ≤ G) :
    probability_x (fun o => Q (A o) (B o)) ≤ (G : ℝ) / U := by
  classical
  refine (independent_family_measure.probability_of_preimage h (fun p : ZMod U × Γ => Q p.1 p.2)).trans_le ?_
  have hc : (Finset.univ.filter fun p : ZMod U × Γ => Q p.1 p.2).card ≤ G * Fintype.card Γ := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc _ ≤ ∑ _b : Γ, G := Finset.sum_le_sum fun b _ => by
            have hb := hQ b
            rw [Finset.card_filter] at hb
            convert hb
      _ = G * Fintype.card Γ := by simp [mul_comm]
  have hU : (0 : ℝ) < U := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne U)
  unfold gl_index_type.probability_x
  rw [Fintype.card_prod, ZMod.card]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
  · rw [h0, mul_zero, Nat.cast_zero, div_zero]
    exact div_nonneg (Nat.cast_nonneg _) hU.le
  · have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast h0
    rw [div_le_div_iff₀ (by push_cast; positivity) hU]
    have hc' : ((Finset.univ.filter fun p : ZMod U × Γ => Q p.1 p.2).card : ℝ) ≤
        G * Fintype.card Γ := by exact_mod_cast hc
    push_cast
    calc _ ≤ ((G : ℝ) * Fintype.card Γ) * U := mul_le_mul_of_nonneg_right (by convert hc') hU.le
      _ = _ := by ring

theorem wrap_probability_bound {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : product_finite_type → ZMod U) (B : product_finite_type → Γ)
    (h : uniform_random_variable fun o => (A o, B o)) (g : Γ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) :
    probability_x (fun o => U ≤ (A o).val + g (B o)) ≤ (G : ℝ) / U := by
  classical
  exact pair_density_bound A B h (fun a b => U ≤ a.val + g b) fun b => by
    convert (zmod_filter_card_upper_bound U (g b)).trans (hg b)

theorem box_independent_coordinates {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (X : product_finite_type → Box q) (hX : uniform_random_variable X) {α β : σ} (hαβ : α ≠ β) : uniform_random_variable fun o => (X o α, X o β) := by
  let f : Box q →+ ZMod (q α) × ZMod (q β) := (Pi.evalAddMonoidHom _ α).prod (Pi.evalAddMonoidHom _ β)
  have hf : Function.Surjective f := fun c => ⟨Pi.single α c.1 + Pi.single β c.2, by
    ext <;> simp [f, hαβ, hαβ.symm]⟩
  exact hX.comp (surjective_add_hom_is_measurable f hf)

theorem conditional_event_density_bound {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : product_finite_type → ZMod U) (B : product_finite_type → Γ)
    (h : uniform_random_variable fun o => (A o, B o)) (g : Γ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) {P : product_finite_type → Prop}
    (hP : ∀ o, P o → (A o).val < g (B o)) : probability_x P ≤ (G : ℝ) / U := by
  classical
  calc probability_x P ≤ probability_x (fun o => (A o).val < g (B o)) := 
        MeasureTheory.measureReal_mono fun o ho => hP o ho
    _ ≤ _ := pair_density_bound A B h (fun a b => a.val < g b) fun b => by
        convert (zmod_lt_filter_card_bound U (g b)).trans (hg b)

end spectral_character_approximation.canonical_submodule_pair.density_and_independence_bounds
