module
public import Proofs.orbit_prime_divisors

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open exact_period_orbit_growth

variable {P : Type} {Φ : P → P} {β : P}

private theorem relation_successor_step {i : ℕ} {x : P} (h : exact_period_orbit Φ β i (Φ x)) :
    exact_period_orbit Φ β (i + 1) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [Function.iterate_succ_apply], fun s hs => ?_, fun k hk => h3 (k + 1) ?_⟩
  · cases s with
    | zero =>
      intro hx
      exact h3 1 (by simp [← hx])
    | succ s =>
      rw [Function.iterate_succ_apply]
      exact h2 s (by omega)
  · rw [Function.iterate_succ_apply', hk]

private theorem eq_sSup_level_set {i j : ℕ} {p : P} (hi : exact_period_orbit Φ β i p)
    (hj : exact_period_orbit Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem relation_exists_bounded_index {x : P} {n : ℕ} (hn : Φ^[n] x = β)
    (hx : ∀ k, Φ^[k] β ≠ x) : ∃ i ≤ n, exact_period_orbit Φ β i x := by
  classical
  have hex : ∃ n, Φ^[n] x = β := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun s hs => Nat.find_min hex hs,
    hx⟩

private theorem preimage_exists_under_periodic_map {k a : ℕ} (hper : Φ^[k + 1] β = β)
    (h : ¬ phi_injective_at Φ (Φ^[a] β)) : ∃ x, Φ x = Φ^[a] β ∧ ∀ c, Φ^[c] β ≠ x := by
  have back : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
    intro c
    rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
      Function.iterate_add_apply, hper]
  simp only [phi_injective_at, not_forall] at h
  obtain ⟨x, x', hx, hx', kernel_nonzero⟩ := h
  by_contra H
  push Not at H
  obtain ⟨b, rfl⟩ := H x hx
  obtain ⟨c, rfl⟩ := H x' hx'
  rw [← Function.iterate_succ_apply' Φ b] at hx
  rw [← Function.iterate_succ_apply' Φ c] at hx'
  exact kernel_nonzero (by rw [← back b, ← back c, hx, hx'])

private theorem bounded_periodic_witness_exists {k a j : ℕ} (hper : Φ^[k + 1] β = β)
    (hj : Φ^[j] (Φ^[a] β) = β) (h : ¬ phi_injective_at Φ (Φ^[a] β)) :
    ∃ i ≤ j + 1, ∃ p, exact_period_orbit Φ β i p := by
  obtain ⟨x, hx, hoff⟩ := preimage_exists_under_periodic_map hper h
  obtain ⟨i, hi, hp⟩ := relation_exists_bounded_index
    (by rw [Function.iterate_succ_apply, hx, hj] : Φ^[j + 1] x = β) hoff
  exact ⟨i, hi, x, hp⟩

private theorem surjective_three_point_witness (hsurj : Function.Surjective Φ)
    (h_three_le_iterate : ∀ y₁ y₂ y₃, phi_injective_at Φ y₁ → phi_injective_at Φ y₂ → phi_injective_at Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_integrable_5 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i ≤ 3, ∃ p, exact_period_orbit Φ β i p := by
  by_cases hp : ∃ k, Φ^[k + 1] β = β
  swap
  · push Not at hp
    obtain ⟨x, hx⟩ := hsurj β
    obtain ⟨i, hi, hxi⟩ := relation_exists_bounded_index (n := 1) hx
      fun c hc => hp c (by rw [Function.iterate_succ_apply', hc, hx])
    exact ⟨i, by omega, x, hxi⟩
  obtain ⟨k, hper⟩ := hp
  by_contra H
  have one : ∀ a j, j ≤ 2 → Φ^[j] (Φ^[a] β) = β → phi_injective_at Φ (Φ^[a] β) := by
    intro a j hj hβ
    by_contra h
    obtain ⟨i, hi, p, hp⟩ := bounded_periodic_witness_exists hper hβ h
    exact H ⟨i, by omega, p, hp⟩
  by_cases h2 : Φ^[2] β = β
  · obtain ⟨γ, hγ, kernel_nonzero⟩ := h_integrable_5
    have hγ' : Φ γ = Φ β := one 0 0 (by norm_num) rfl (Φ γ) (Φ β) hγ h2
    exact kernel_nonzero (one 1 1 (by norm_num) h2 γ β hγ' rfl)
  have coordinate_satisfies_H : Φ^[1] (Φ^[k] β) = β := by
    rwa [← Function.iterate_add_apply, add_comm]
  have hz2 : Φ^[2] (Φ^[k + k] β) = β := by
    rw [← Function.iterate_add_apply, show 2 + (k + k) = (k + 1) + (k + 1) by omega,
      Function.iterate_add_apply, hper, hper]
  have height_zero_one_bound : Φ^[0] β ≠ Φ^[k] β := fun h =>
    h2 (Function.iterate_fixed (by rw [← h] at coordinate_satisfies_H; exact coordinate_satisfies_H) 2)
  have h_height_bound_17 : Φ^[0] β ≠ Φ^[k + k] β := fun h => h2 (by rw [← h] at hz2; exact hz2)
  have h12 : Φ^[k] β ≠ Φ^[k + k] β := by
    intro h
    have e : Φ^[1] (Φ^[k + k] β) = Φ^[k] β := by
      rw [← Function.iterate_add_apply, show 1 + (k + k) = k + (k + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [← h, coordinate_satisfies_H] at e
    exact height_zero_one_bound e
  exact h_three_le_iterate _ _ _ (one 0 0 (by norm_num) rfl) (one k 1 (by norm_num) coordinate_satisfies_H)
    (one (k + k) 2 le_rfl hz2) height_zero_one_bound h_height_bound_17 h12

private theorem finset_extension_step (hsurj : Function.Surjective Φ) {i : ℕ} (S : Finset P)
    (hS : ∀ p ∈ S, exact_period_orbit Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', exact_period_orbit Φ β (i + 1) p) ∧ S.card ≤ S'.card ∧
      ((∀ p ∈ S, ¬ phi_injective_at Φ p) → 2 * S.card ≤ S'.card) := by
  classical
  have : ∀ y, ∃ a b, Φ a = y ∧ Φ b = y ∧ (¬ phi_injective_at Φ y → a ≠ b) := by
    intro y
    by_cases h : phi_injective_at Φ y
    · obtain ⟨a, ha⟩ := hsurj y
      exact ⟨a, a, ha, ha, fun h' => (h' h).elim⟩
    · simp only [phi_injective_at, not_forall] at h
      obtain ⟨a, b, ha, hb, hab⟩ := h
      exact ⟨a, b, ha, hb, fun _ => hab⟩
  choose a b hab using this
  have is_unit_preserved_under_ring_map : ∀ y, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y).1, (hab y).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_, fun h => ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact relation_successor_step (by rw [is_unit_preserved_under_ring_map y p hp]; exact hS y hy)
  · have hsub : S ⊆ (S.biUnion fun y => {a y, b y}).image Φ := fun y hy =>
      Finset.mem_image.2 ⟨a y, Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, (hab y).1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.card_biUnion,
      Finset.sum_congr rfl fun y hy => Finset.card_pair ((hab y).2.2 (h y hy)),
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y _ y' _ kernel_nonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact kernel_nonzero ((is_unit_preserved_under_ring_map y x hx).symm.trans (is_unit_preserved_under_ring_map y' x hx'))

theorem surj_dynamics_finite_fixed_points_main : surj_dynamics_finite_fixed_points := by
  intro P Φ β hsurj h_three_le_iterate h_integrable_5 D
  classical
  obtain ⟨i₀, hi₀, p, hp⟩ := surjective_three_point_witness hsurj h_three_le_iterate h_integrable_5
  let option_condition : ℕ → Prop := fun j => ∃ q, exact_period_orbit Φ β (i₀ + j) q ∧ phi_injective_at Φ q
  have size_bound_2 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, exact_period_orbit Φ β (i₀ + k) q) ∧ 1 ≤ S.card ∧
      k + 1 ≤ S.card + ((Finset.range k).filter option_condition).card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, h1, hc⟩ := ih
      obtain ⟨S', hS', hle, h2⟩ := finset_extension_step hsurj S hS
      refine ⟨S', hS', h1.trans hle, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hb : option_condition k
      · simp only [hb, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hb, ↓reduceIte]
        have := h2 fun q hq h => hb ⟨q, hS q hq, h⟩
        omega
  have ht_result : ((Finset.range (D + 1)).filter option_condition).card ≤ 2 := by
    by_contra H
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1
      (by omega : 2 < ((Finset.range (D + 1)).filter option_condition).card)
    obtain ⟨semiconj_map, hqa, twisted_action_on_triple⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨countable_alg_closed, hqb, ub⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨qc, hqc, nonunit_shift_preserves_nonunit⟩ := (Finset.mem_filter.1 hc).2
    refine h_three_le_iterate semiconj_map countable_alg_closed qc twisted_action_on_triple ub nonunit_shift_preserves_nonunit ?_ ?_ ?_ <;> rintro rfl
    · have := eq_sSup_level_set hqa hqb
      omega
    · have := eq_sSup_level_set hqa hqc
      omega
    · have := eq_sSup_level_set hqb hqc
      omega
  obtain ⟨S, hS, -, hc⟩ := size_bound_2 (D + 1)
  exact ⟨i₀ + (D + 1), by omega, S, hS, by omega⟩

end valuation_height_bounds_4.algebraic_height_bounds
