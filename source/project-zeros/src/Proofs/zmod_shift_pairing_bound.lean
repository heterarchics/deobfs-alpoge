module
public import Proofs.residue_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.zmod_shift_pairing_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

private theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem zmod_equiv_cocycle_bound {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (boolean_component_weight : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, boolean_component_weight]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem pairing_shift_commute {κ m k N modulus_exponent_shifted N₁ : ℕ} [NeZero modulus_exponent_shifted] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    (finset_input : Finset (is_norm_on_R2 κ k → ℤ)) (x : lifted_state 𝓔 N) (γ : lifted_state finset_input modulus_exponent_shifted) (D : is_norm_on_R2 κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < modulus_exponent_shifted) :
    add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted (add_zmod_contribution (k := k) 𝓔 N x D) γ =
      add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted x (shift_modular (𝓔 := finset_input) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [add_residue_contribution, add_zmod_contribution, shift_modular, zmod_shift_add, extend_index_set, lifted_eval]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have boolean_component_weight : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod modulus_exponent_shifted)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [boolean_component_weight]
    push_cast
    ring
  · simp

open Classical in
theorem pairing_mismatch_count_bound {κ m k N modulus_exponent_shifted N₁ : ℕ} [NeZero N] [NeZero modulus_exponent_shifted] [NeZero N₁] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    (finset_input : Finset (is_norm_on_R2 κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * modulus_exponent_shifted) :
    ((Finset.univ.filter fun p : lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁) =>
        add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted (add_zmod_contribution (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted p.1 (shift_modular (𝓔 := finset_input) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (lifted_state 𝓔 N) * Fintype.card (lifted_state finset_input modulus_exponent_shifted) * Fintype.card (is_norm_on_R2 κ k → ZMod N₁)) := by
  have h_cast_left : (0 : ℝ) < modulus_exponent_shifted := Nat.cast_pos.mpr (NeZero.pos modulus_exponent_shifted)
  let S : is_norm_on_R2 κ k → Finset (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => modulus_exponent_shifted ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, modulus_exponent_shifted * (S β).card ≤ N₁ * Fintype.card (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁)) :=
    fun β => zmod_equiv_cocycle_bound
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : is_norm_on_R2 κ k → ZMod modulus_exponent_shifted)))
        (Equiv.refl _)))
      (fun p : lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have card_seminorm_structure : Fintype.card (is_norm_on_R2 κ k) = κ * (k + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (lifted_state 𝓔 N) : ℝ) * Fintype.card (lifted_state finset_input modulus_exponent_shifted) * Fintype.card (is_norm_on_R2 κ k → ZMod N₁) =
      (Fintype.card (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : modulus_exponent_shifted * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, modulus_exponent_shifted * (S β).card
        ≤ ∑ _β : is_norm_on_R2 κ k, N₁ * Fintype.card (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, card_seminorm_structure, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁) =>
        add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted (add_zmod_contribution (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted p.1 (shift_modular (𝓔 := finset_input) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra kernel_nonzero_2
    simp only [not_exists, not_le] at kernel_nonzero_2
    exact hp (pairing_shift_commute 𝓔 finset_input p.1 p.2.1 p.2.2 kernel_nonzero_2)
  have log_bound_8 : (modulus_exponent_shifted : ℝ) * ((Finset.univ.filter fun p : lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁) =>
        add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted (add_zmod_contribution (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted p.1 (shift_modular (𝓔 := finset_input) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left modulus_exponent_shifted hcard).trans hsum
  have aeval_residual_eq := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (lifted_state 𝓔 N × lifted_state finset_input modulus_exponent_shifted × (is_norm_on_R2 κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ h_cast_left
  calc _ ≤ _ := log_bound_8
    _ ≤ _ := aeval_residual_eq
    _ = _ := by ring

end spectral_character_approximation.pairing_pattern_structure.zmod_shift_pairing_bounds
