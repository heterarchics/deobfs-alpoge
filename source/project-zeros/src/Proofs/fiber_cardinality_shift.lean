module
public import Proofs.phase_composition_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.fiber_triple_weighted_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

section higher_structure_transfer

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem fiber_card_constant (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (y : Y) :
    (Finset.univ.filter fun x => π x = y).card = (Finset.univ.filter fun x => π x = 0).card := by
  symm
  refine Finset.card_bij' (fun x _ => T y x) (fun x _ => T (-y) x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, zero_add]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, add_neg_cancel]
  · intro x _
    exact hT y x
  · intro x _
    have h := hT (-y) x
    rwa [neg_neg] at h

theorem total_card_product_formula (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) :
    Fintype.card X = Fintype.card Y * (Finset.univ.filter fun x => π x = 0).card := by
  rw [← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (by intro x _; simp),
    Finset.sum_congr rfl (fun y _ => fiber_card_constant π T hπ hT y), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

theorem fiber_card_over_subset (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (S : Finset Y) :
    (Finset.univ.filter fun x => π x ∈ S).card =
      S.card * (Finset.univ.filter fun x => π x = 0).card := by
  have h : ∀ y ∈ S, ((Finset.univ.filter fun x => π x ∈ S).filter fun x => π x = y).card =
      (Finset.univ.filter fun x => π x = 0).card := by
    intro y hy
    rw [← fiber_card_constant π T hπ hT y, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hy, h⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S) (by intro x hx; simpa using hx),
    Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

end higher_structure_transfer

def evaluate_triple_component {G : Type} {κ m N N₁ : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) (α : index_type_sieve_approximation_main_theorems G κ m)
    (p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) : ZMod N × ZMod N₁ :=
  ((p.2.1 α.1.1).2 (α.1.2, α.2), p.2.2 α)

def shift_triple_by_delta {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (q : index_type_sieve_approximation_main_theorems G κ m → ℕ)
    (α : index_type_sieve_approximation_main_theorems G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) :
    (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) :=
  (p.1, fun h => ((p.2.1 h).1, (p.2.1 h).2 +
      if h = α.1.1 then (Pi.single (α.1.2, α.2) y.1 : is_norm_on_R2 κ m → ZMod N) else 0),
    p.2.2 + (Pi.single α y.2 : index_type_sieve_approximation_main_theorems G κ m → ZMod N₁))

theorem shift_then_evaluate_adds {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) (α : index_type_sieve_approximation_main_theorems G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) :
    evaluate_triple_component 𝓔 q α (shift_triple_by_delta 𝓔 q α y p) = evaluate_triple_component 𝓔 q α p + y := by
  rcases y with ⟨t, s⟩
  simp [evaluate_triple_component, shift_triple_by_delta]

theorem double_shift_is_identity {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) (α : index_type_sieve_approximation_main_theorems G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) :
    shift_triple_by_delta 𝓔 q α (-y) (shift_triple_by_delta 𝓔 q α y p) = p := by
  rcases y with ⟨t, s⟩
  rcases p with ⟨Z, γ, D⟩
  simp only [shift_triple_by_delta, Prod.fst_neg, Prod.snd_neg]
  refine Prod.ext rfl (Prod.ext (funext fun h => ?_) ?_)
  · by_cases hh : h = α.1.1
    · subst hh
      simp [Pi.single_neg]
    · simp [hh]
  · simp [Pi.single_neg]

theorem large_sum_pair_cardinality_bound {N N₁ : ℕ} [NeZero N] [NeZero N₁] :
    (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card ≤ N₁ * N₁ := by
  calc (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card
      ≤ ((Finset.univ : Finset (ZMod N₁)) ×ˢ Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y.2, N - 1 - y.1.val)) ?_ ?_
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hy
          have h2 := ZMod.val_lt y.2
          simp only [Finset.coe_product, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_range, Set.mem_prod, Set.mem_univ, Finset.coe_range, Set.mem_Iio]
          omega
        · intro one_le_y_x _ y2 _ h
          simp only [Prod.mk.injEq] at h
          have h1 := ZMod.val_lt one_le_y_x.1
          have h2 := ZMod.val_lt y2.1
          exact Prod.ext (ZMod.val_injective N (by omega)) h.1
    _ = N₁ * N₁ := by simp [ZMod.card]

theorem swap_evaluation_order {G : Type} {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    {q : index_type_sieve_approximation_main_theorems G κ m → ℕ} (Z : ∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) (γ : G → lifted_state 𝓔 N) (D : index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)
    (h : ∀ α : index_type_sieve_approximation_main_theorems G κ m, ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val < N) :
    lift_residue_map 𝓔 N (zmod_shift_add (q := fun _ => N₁) Z D) γ = lift_residue_map 𝓔 N Z (compose_phase_with_d 𝓔 N N₁ γ D) := by
  funext α
  have boolean_component_weight : ((γ α.1.1).2 (α.1.2, α.2) + (((D α).val : ℕ) : ZMod N)).val =
      ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val := by
    rw [ZMod.val_add, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show (D α).val < N by have := h α; omega), Nat.mod_eq_of_lt (h α)]
  simp only [lift_residue_map, compose_phase_with_d, sieve_equidistribution.add_int_to_zmod, zmod_shift_add, shift_modular, lifted_eval, Prod.mk.eta]
  rw [boolean_component_weight]
  push_cast
  ring

theorem collision_count_bound {G : Type} [Fintype G] [DecidableEq G] {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁]
    (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) [∀ α, NeZero (q α)] {τ : ℝ}
    (hτ : ((Fintype.card (index_type_sieve_approximation_main_theorems G κ m) * N₁ : ℕ) : ℝ) ≤ τ * N) :
    ((Finset.univ.filter fun p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) =>
        lift_residue_map 𝓔 N (zmod_shift_add (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          lift_residue_map 𝓔 N p.1 (compose_phase_with_d 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) * Fintype.card (G → lifted_state 𝓔 N) *
        Fintype.card (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) := by
  letI : DecidableEq ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) :=
    Classical.decEq _
  set S : Finset (ZMod N × ZMod N₁) := Finset.univ.filter fun y => N ≤ y.1.val + y.2.val with hS
  have hsub : (Finset.univ.filter fun p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) ×
        (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) =>
        lift_residue_map 𝓔 N (zmod_shift_add (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          lift_residue_map 𝓔 N p.1 (compose_phase_with_d 𝓔 N N₁ p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun α : index_type_sieve_approximation_main_theorems G κ m => Finset.univ.filter fun p => evaluate_triple_component 𝓔 q α p ∈ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra kernel_nonzero_2
    push_neg at kernel_nonzero_2
    apply hp
    apply swap_evaluation_order
    intro α
    have h := kernel_nonzero_2 α
    simpa [hS, evaluate_triple_component] using h
  have hY : Fintype.card (ZMod N × ZMod N₁) = N * N₁ := by simp [ZMod.card]
  have hF : ∀ α : index_type_sieve_approximation_main_theorems G κ m, (Finset.univ.filter fun p => evaluate_triple_component 𝓔 q α p ∈ S).card * N ≤
      N₁ * Fintype.card ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) := by
    intro α
    have h1 := fiber_card_over_subset (evaluate_triple_component (N := N) (N₁ := N₁) 𝓔 q α) (shift_triple_by_delta 𝓔 q α)
      (shift_then_evaluate_adds 𝓔 q α) (double_shift_is_identity 𝓔 q α) S
    have h2 := total_card_product_formula (evaluate_triple_component (N := N) (N₁ := N₁) 𝓔 q α) (shift_triple_by_delta 𝓔 q α)
      (shift_then_evaluate_adds 𝓔 q α) (double_shift_is_identity 𝓔 q α)
    have h3 : S.card ≤ N₁ * N₁ := large_sum_pair_cardinality_bound
    rw [hY] at h2
    rw [h1, h2]
    set F := (Finset.univ.filter fun p => evaluate_triple_component (N := N) (N₁ := N₁) 𝓔 q α p = 0).card
    calc S.card * F * N ≤ N₁ * N₁ * F * N := by gcongr
      _ = N₁ * (N * N₁ * F) := by ring
  have hU := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun α : index_type_sieve_approximation_main_theorems G κ m => Finset.univ.filter fun p => evaluate_triple_component 𝓔 q α p ∈ S)
  have hsum : (∑ α : index_type_sieve_approximation_main_theorems G κ m, (Finset.univ.filter fun p => evaluate_triple_component 𝓔 q α p ∈ S).card) * N ≤
      Fintype.card (index_type_sieve_approximation_main_theorems G κ m) * (N₁ * Fintype.card ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) ×
        (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁))) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _α : index_type_sieve_approximation_main_theorems G κ m, N₁ * Fintype.card ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) ×
          (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) := Finset.sum_le_sum fun α _ => hF α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hb := (Nat.mul_le_mul_right N ((Finset.card_le_card hsub).trans hU)).trans hsum
  have hX : (Fintype.card ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) : ℝ) =
      Fintype.card (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) * Fintype.card (G → lifted_state 𝓔 N) *
        Fintype.card (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  rw [← hX]
  have hR : ((Finset.univ.filter fun p : (∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) ×
        (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁) =>
        lift_residue_map 𝓔 N (zmod_shift_add (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          lift_residue_map 𝓔 N p.1 (compose_phase_with_d 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) * N ≤
      (Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) * (N₁ * Fintype.card ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) ×
        (G → lifted_state 𝓔 N) × (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁))) := by
    exact_mod_cast hb
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcx : (0 : ℝ) ≤ Fintype.card ((∀ α : index_type_sieve_approximation_main_theorems G κ m, ZMod (q α)) × (G → lifted_state 𝓔 N) ×
      (index_type_sieve_approximation_main_theorems G κ m → ZMod N₁)) := Nat.cast_nonneg _
  push_cast at hτ
  have h_sum_elim := mul_le_mul_of_nonneg_right hτ hcx
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end fiber_triple_weighted_bounds

end spectral_character_approximation.pairing_pattern_structure
