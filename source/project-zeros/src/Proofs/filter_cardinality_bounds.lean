module
public import Proofs.threshold_sieve_construction
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.cardinality_filter_bounds

theorem cardinality_bound_strict_inequality {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {Q q : ℕ}
    [NeZero Q] [NeZero q] (α : σ) (β : τ) (s : Finset ((σ → ZMod Q) × (τ → ZMod q)))
    (hs : ∀ p ∈ s, (p.1 α).val < (p.2 β).val) :
    s.card * Q ≤ q * Fintype.card ((σ → ZMod Q) × (τ → ZMod q)) := by
  classical
  let e : (σ → ZMod Q) × (τ → ZMod q) ≃
      (ZMod Q × ZMod q) × (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) :=
    ((Equiv.piSplitAt α _).prodCongr (Equiv.piSplitAt β _)).trans (Equiv.prodProdProdComm _ _ _ _)
  have he : ∀ p, (e p).1 = (p.1 α, p.2 β) := fun p => rfl
  let A : Finset (ZMod Q × ZMod q) := Finset.univ.filter fun x => x.1.val < x.2.val
  have hA : A.card ≤ q * q := by
    calc A.card ≤ ((Finset.range q) ×ˢ (Finset.range q)).card := by
          refine Finset.card_le_card_of_injOn (fun x : ZMod Q × ZMod q => (x.1.val, x.2.val)) ?_ ?_
          · intro x hx
            have hx' : x.1.val < x.2.val := by simpa [A] using hx
            have h2 : x.2.val < q := ZMod.val_lt x.2
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_product,
              Finset.mem_range]
            exact ⟨by omega, h2⟩
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext (ZMod.val_injective _ hxy.1) (ZMod.val_injective _ hxy.2)
      _ = q * q := by simp
  have hsub : s.map e.toEmbedding ⊆ A ×ˢ Finset.univ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    have hp' : (e p).1 = (p.1 α, p.2 β) := he p
    simp only [Equiv.coe_toEmbedding, hp', A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs p hp
  have hcard : s.card ≤ A.card * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_map, Finset.card_product, Finset.card_univ] at h
  have hP : Fintype.card ((σ → ZMod Q) × (τ → ZMod q)) =
      Q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  rw [hP]
  calc s.card * Q ≤ A.card * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ ≤ q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) * Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
    _ = q * (Q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q))) := by ring

theorem filter_cardinality_bound (κ m k : ℕ) :
    (Finset.univ.filter fun α : Filter.is_norm_on_R2 κ m => (α.2 : ℕ) ≤ k).card ≤ κ * (k + 1) := by
  calc (Finset.univ.filter fun α : Filter.is_norm_on_R2 κ m => (α.2 : ℕ) ≤ k).card
        ≤ ((Finset.univ : Finset (Fin κ)) ×ˢ Finset.range (k + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun α : Filter.is_norm_on_R2 κ m => (α.1, (α.2 : ℕ))) ?_ ?_
          · intro α hα
            have hα' : (α.2 : ℕ) ≤ k := by simpa using hα
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_product,
              Finset.mem_range, Finset.coe_univ, Set.mem_univ, Finset.mem_univ, true_and]
            omega
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext hxy.1 (Fin.ext hxy.2)
    _ = κ * (k + 1) := by simp

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem projection_compatibility_cardinality_filter_bounds {κ m k N Q q' : ℕ} [NeZero Q] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (x : lifted_state 𝓔 N)
    (p : (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))
    (hp : ∀ α, pairing_pattern_structure.extend_index_set (m := m) k (fun β => ((p.2 β).val : ℤ)) α ≤ ((p.1 α).val : ℤ)) :
    pairing_pattern_structure.add_zmod_contribution (k := k) 𝓔 N (shift_modular (N₁ := Q) x (lattice_sieve_indicator_bounds.product_shift_equiv (κ := κ) (m := m) (k := k) Q q' p).1)
      (lattice_sieve_indicator_bounds.product_shift_equiv (κ := κ) (m := m) (k := k) Q q' p).2 = shift_modular (N₁ := Q) x p.1 := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := hp α
  simp only [pairing_pattern_structure.add_zmod_contribution, shift_modular, zmod_shift_add, lattice_sieve_indicator_bounds.product_shift_equiv, Equiv.coe_fn_mk]
  unfold pairing_pattern_structure.extend_index_set at hα ⊢
  split_ifs at hα ⊢ with h
  · beta_reduce at hα ⊢
    generalize (p.2 (α.1, ⟨(α.2 : ℕ), Nat.lt_succ_of_le h⟩)).val = n at hα ⊢
    generalize p.1 α = a at hα ⊢
    have hn : n ≤ a.val := by exact_mod_cast hα
    have n_lt_q : n < Q := lt_of_le_of_lt hn (ZMod.val_lt a)
    have boolean_component_weight : (n : ZMod Q).val = n := ZMod.val_natCast_of_lt n_lt_q
    have hsub : (a - (n : ZMod Q)).val = a.val - n := by
      rw [ZMod.val_sub (by rw [boolean_component_weight]; exact hn), boolean_component_weight]
    simp only [Int.cast_natCast]
    rw [hsub, Nat.cast_sub hn]
    ring
  · simp

theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift {κ m k N Q q' : ℕ} [NeZero N] [NeZero Q] [NeZero q'] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (s : Finset (lifted_state 𝓔 N × ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))))
    (hs : ∀ x ∈ s, ∃ α, ((x.2.1 α).val : ℤ) < pairing_pattern_structure.extend_index_set (m := m) k (fun β => ((x.2.2 β).val : ℤ)) α) :
    s.card * Q ≤ Fintype.card (lifted_state 𝓔 N) *
      (κ * (k + 1) * q' * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) := by
  classical
  let F : is_norm_on_R2 κ m → Finset ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) := fun α =>
    Finset.univ.filter fun p => ((p.1 α).val : ℤ) < pairing_pattern_structure.extend_index_set (m := m) k (fun β => ((p.2 β).val : ℤ)) α
  have hF : ∀ α, (F α).card * Q ≤
      (if (α.2 : ℕ) ≤ k then q' else 0) * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) := by
    intro α
    by_cases h : (α.2 : ℕ) ≤ k
    · rw [if_pos h]
      refine cardinality_bound_strict_inequality α (α.1, ⟨(α.2 : ℕ), Nat.lt_succ_of_le h⟩) (F α) fun p hp => ?_
      have hp' := (Finset.mem_filter.1 hp).2
      rw [pairing_pattern_structure.extend_index_set, dif_pos h] at hp'
      exact_mod_cast hp'
    · rw [if_neg h, zero_mul]
      have hsub : F α ⊆ ∅ := by
        intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        rw [pairing_pattern_structure.extend_index_set, dif_neg h] at hp'
        omega
      have h0 := Finset.card_le_card hsub
      rw [Finset.card_empty, Nat.le_zero] at h0
      rw [h0, zero_mul]
  have hB : (Finset.univ.biUnion F).card * Q ≤
      κ * (k + 1) * q' * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) := by
    calc (Finset.univ.biUnion F).card * Q ≤ (∑ α, (F α).card) * Q :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ α, (F α).card * Q := Finset.sum_mul _ _ _
      _ ≤ ∑ α : is_norm_on_R2 κ m, (if (α.2 : ℕ) ≤ k then q' else 0) *
            Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) :=
          Finset.sum_le_sum fun α _ => hF α
      _ = (Finset.univ.filter fun α : is_norm_on_R2 κ m => (α.2 : ℕ) ≤ k).card * q' *
            Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) := by
          rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ κ * (k + 1) * q' * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (filter_cardinality_bound κ m k))
  have hs' : s ⊆ Finset.univ ×ˢ Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨α, hα⟩ := hs x hx
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩⟩
  have hc := Finset.card_le_card hs'
  rw [Finset.card_product, Finset.card_univ] at hc
  calc s.card * Q ≤ Fintype.card (lifted_state 𝓔 N) * (Finset.univ.biUnion F).card * Q := Nat.mul_le_mul_right _ hc
    _ = Fintype.card (lifted_state 𝓔 N) * ((Finset.univ.biUnion F).card * Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hB

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.cardinality_filter_bounds

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem combined_le_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m k N Q q' : ℕ} [NeZero N] [NeZero Q] [NeZero q']
    {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {ξ : approximation_data_field_sieve_construction w (lifted_state 𝓔 N)} {y₁ : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod Q)}
    {y₂ : approximation_data_field_sieve_construction w (is_norm_on_R2 κ k → ZMod q')} {δ₁ δ₂ S Λ e τ : ℝ}
    (h₁ : Le (shift_modular (𝓔 := 𝓔) (N₁ := Q)) ξ y₁ δ₁) (h₂ : Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := q')) ξ y₂ δ₂)
    (hM : matrix_word_data.valuation_ordering_property ξ S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q) :
    Le (shift_modular (𝓔 := 𝓔) (N₁ := Q)) ξ (pushforward_via_equiv y₁ y₂) (δ₁ + δ₂ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  have H1 : Le (fun (a : lifted_state 𝓔 N) (p : (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) => shift_modular (N₁ := Q) a p.1)
      ξ (pair_module_construction y₁ y₂) δ₁ :=
    matrix_word_data.le_monotone_under_add_right (matrix_word_data.le_map_index h₁ (matrix_word_data.prod_fst_is_valid (Φ := is_norm_on_R2 κ k → ZMod q')))
      (matrix_word_data.preimage_2 Prod.snd (matrix_word_data.prod_snd_is_valid (Φ := is_norm_on_R2 κ m → ZMod Q)) y₂)
  have H2 : Le (fun (a : lifted_state 𝓔 N) (p : (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) =>
      add_zmod_contribution (k := k) 𝓔 N a p.2) ξ (pair_module_construction y₁ y₂) δ₂ := by
    obtain ⟨hb, hd⟩ := matrix_word_data.le_monotone_under_add_right (matrix_word_data.le_map_index h₂ (matrix_word_data.prod_snd_is_valid (Φ := is_norm_on_R2 κ m → ZMod Q)))
      (matrix_word_data.preimage_2 Prod.fst (matrix_word_data.prod_fst_is_valid (Φ := is_norm_on_R2 κ k → ZMod q')) y₁)
    refine ⟨hb, fun A X hX => ?_⟩
    have hY : (pair_module_construction y₁ y₂).Y X = (matrix_word_data.add (matrix_word_data.preimage_2 Prod.snd (matrix_word_data.prod_snd_is_valid (Φ := is_norm_on_R2 κ m → ZMod Q)) y₂)
        (matrix_word_data.preimage_2 Prod.fst (matrix_word_data.prod_fst_is_valid (Φ := is_norm_on_R2 κ k → ZMod q')) y₁)).Y X :=
      normed_smul_metric_space.op_commutativity _ _
    rw [hY]
    exact hd A X hX
  have ideal_generation_bounds := matrix_word_data.le_map_index (matrix_word_data.le_compose H1 H2)
    (matrix_word_data.equiv_is_valid (product_shift_equiv (κ := κ) (m := m) (k := k) Q q'))
  refine matrix_word_data.le_snd_projection
    (act := fun (a : lifted_state 𝓔 N) (p : (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) => shift_modular (N₁ := Q) a p.1)
    (fst_projection_fn := shift_modular (𝓔 := 𝓔) (N₁ := Q)) (fun _ _ => rfl)
    (matrix_word_data.le_approximate_action ideal_generation_bounds (fun p => h₁.1 p.1) h_tau0_nonneg hτ₁ ?_ hM)
  have key : ∀ s : Finset (lifted_state 𝓔 N × ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))),
      (∀ x ∈ s, shift_modular (N₁ := Q) x.1 x.2.1 ≠ add_zmod_contribution (k := k) 𝓔 N
        (shift_modular (N₁ := Q) x.1 (product_shift_equiv (κ := κ) (m := m) (k := k) Q q' x.2).1)
        (product_shift_equiv (κ := κ) (m := m) (k := k) Q q' x.2).2) →
      (s.card : ℝ) ≤ τ * (Fintype.card (lifted_state 𝓔 N) * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) := by
    intro s hs
    have hc := cardinality_filter_bounds.zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift s fun x hx => by
      by_contra hno
      push_neg at hno
      exact hs x hx (cardinality_filter_bounds.projection_compatibility_cardinality_filter_bounds x.1 x.2 hno).symm
    have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hΓ : (0 : ℝ) ≤ Fintype.card (lifted_state 𝓔 N) := Nat.cast_nonneg _
    have hP : (0 : ℝ) ≤ Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) := Nat.cast_nonneg _
    have hc' : (s.card : ℝ) * Q ≤ (Fintype.card (lifted_state 𝓔 N) : ℝ) *
        (((κ * (k + 1) * q' : ℕ) : ℝ) * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) := by
      exact_mod_cast hc
    have h1 : (Fintype.card (lifted_state 𝓔 N) : ℝ) *
        (((κ * (k + 1) * q' : ℕ) : ℝ) * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) ≤
        Fintype.card (lifted_state 𝓔 N) * (τ * Q * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ hP) hΓ
    have h2 : (s.card : ℝ) * Q ≤
        τ * (Fintype.card (lifted_state 𝓔 N) * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) * Q := by
      calc (s.card : ℝ) * Q ≤ _ := hc'.trans h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hQ
  have gen : ∀ {well_typed_assignment : lifted_state 𝓔 N × ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) → Prop} {inst : DecidablePred well_typed_assignment},
      (∀ x, well_typed_assignment x → shift_modular (N₁ := Q) x.1 x.2.1 ≠ add_zmod_contribution (k := k) 𝓔 N
        (shift_modular (N₁ := Q) x.1 (product_shift_equiv (κ := κ) (m := m) (k := k) Q q' x.2).1)
        (product_shift_equiv (κ := κ) (m := m) (k := k) Q q' x.2).2) →
      ((@Finset.filter _ well_typed_assignment inst Finset.univ).card : ℝ) ≤
        τ * (Fintype.card (lifted_state 𝓔 N) * Fintype.card ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q'))) :=
    fun h_t_2 => key _ fun x hx => h_t_2 x (Finset.mem_filter.1 hx).2
  exact gen fun _ h => h

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
