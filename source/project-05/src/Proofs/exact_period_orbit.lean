module
public import Proofs.rigid_pair_iteration

@[expose] public section

namespace valuation_height_bounds_4.exact_period_orbit_growth

variable {P : Type} (Φ : P → P) (β : P)

def phi_injective_at (y : P) : Prop := ∀ x x', Φ x = y → Φ x' = y → x = x'

def exact_period_orbit (i : ℕ) (p : P) : Prop :=
  Φ^[i] p = β ∧ (∀ s < i, Φ^[s] p ≠ β) ∧ ∀ k, Φ^[k] β ≠ p

variable {Φ β}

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

private theorem exact_period_orbit.eq_sSup_level_set {i j : ℕ} {p : P} (hi : exact_period_orbit Φ β i p)
    (hj : exact_period_orbit Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem existence_of_under_surjectivity (hsurj : Function.Surjective Φ)
    (h_three_le_iterate : ∀ y₁ y₂ y₃, phi_injective_at Φ y₁ → phi_injective_at Φ y₂ → phi_injective_at Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_integrable_5 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i p, exact_period_orbit Φ β i p := by
  classical
  by_contra H
  push Not at H
  have h_rk_apply : ∀ n z, Φ^[n] z = β → ∃ k, Φ^[k] β = z := by
    intro n z hz
    by_contra hk
    push Not at hk
    have hex : ∃ n, Φ^[n] z = β := ⟨n, hz⟩
    exact H (Nat.find hex) z ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs, hk⟩
  obtain ⟨w, hw⟩ := hsurj β
  obtain ⟨k, hk⟩ := h_rk_apply 1 w (by simpa using hw)
  have hper : Function.IsPeriodicPt Φ (k + 1) β := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', hk, hw]
  have hinj : ∀ a b, Φ^[a + 1] β = Φ^[b + 1] β → Φ^[a] β = Φ^[b] β := by
    intro a b h
    have e : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
      intro c
      rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
        Function.iterate_add_apply, hper.eq]
    rw [← e a, ← e b, h]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a, phi_injective_at Φ (Φ^[a] β) := by
    intro a
    have iterative_closure : ∀ y, Φ y = Φ^[a] β → ∃ c, Φ^[c] β = y := by
      intro y hy
      refine h_rk_apply ((k + 1) * (a + 1) - a + 1) y ?_
      rw [Function.iterate_succ_apply, hy, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (show a ≤ (k + 1) * (a + 1) by nlinarith)]
      exact (hper.mul_const (a + 1)).eq
    intro x x' hx hx'
    obtain ⟨c, rfl⟩ := iterative_closure x hx
    obtain ⟨c', rfl⟩ := iterative_closure x' hx'
    apply hinj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx, hx']
  have h2 : Φ^[2] β = β := by
    by_contra h2
    have height_zero_one_bound : Φ^[0] β ≠ Φ^[1] β := fun h => h2 (by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', ← h]; simpa using h.symm)
    refine h_three_le_iterate _ _ _ (house_one_le_one_house_function_and_theta_polynomials 0) (house_one_le_one_house_function_and_theta_polynomials 1) (house_one_le_one_house_function_and_theta_polynomials 2) height_zero_one_bound (fun h => h2 h.symm) fun h => height_zero_one_bound ?_
    exact hinj 0 1 h
  obtain ⟨γ, hγ, kernel_nonzero⟩ := h_integrable_5
  have h1 : Φ γ = Φ β := house_one_le_one_house_function_and_theta_polynomials 0 _ _ (by simpa using hγ) (by simpa using h2)
  exact kernel_nonzero (house_one_le_one_house_function_and_theta_polynomials 1 _ _ h1 rfl)

private theorem eventual_non_of_no_three_distinct
    (h_three_le_iterate : ∀ y₁ y₂ y₃, phi_injective_at Φ y₁ → phi_injective_at Φ y₂ → phi_injective_at Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False) :
    ∃ N, ∀ i ≥ N, ∀ p, exact_period_orbit Φ β i p → ¬ phi_injective_at Φ p := by
  by_contra H
  push Not at H
  obtain ⟨i₁, -, p₁, hp₁, hu₁⟩ := H 0
  obtain ⟨i₂, hi₂, p₂, hp₂, hu₂⟩ := H (i₁ + 1)
  obtain ⟨i₃, hi₃, p₃, hp₃, hu₃⟩ := H (i₂ + 1)
  refine h_three_le_iterate p₁ p₂ p₃ hu₁ hu₂ hu₃ ?_ ?_ ?_ <;> rintro rfl
  · have := hp₁.eq_sSup_level_set hp₂; omega
  · have := hp₁.eq_sSup_level_set hp₃; omega
  · have := hp₂.eq_sSup_level_set hp₃; omega

private theorem finset_expansion_step {i : ℕ} (hi : ∀ p, exact_period_orbit Φ β i p → ¬ phi_injective_at Φ p)
    (S : Finset P) (hS : ∀ p ∈ S, exact_period_orbit Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', exact_period_orbit Φ β (i + 1) p) ∧ 2 * S.card ≤ S'.card := by
  classical
  have : ∀ y ∈ S, ∃ a b, Φ a = y ∧ Φ b = y ∧ a ≠ b := by
    intro y hy
    have := hi y (hS y hy)
    simp only [phi_injective_at, not_forall] at this
    obtain ⟨a, b, ha, hb, hab⟩ := this
    exact ⟨a, b, ha, hb, hab⟩
  choose! a b hab using this
  have is_unit_preserved_under_ring_map : ∀ y ∈ S, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y hy x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y hy).1, (hab y hy).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact relation_successor_step (by rw [is_unit_preserved_under_ring_map y hy p hp]; exact hS y hy)
  · rw [Finset.card_biUnion, Finset.sum_congr rfl fun y hy => Finset.card_pair (hab y hy).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy y' hy' kernel_nonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact kernel_nonzero ((is_unit_preserved_under_ring_map y hy x hx).symm.trans (is_unit_preserved_under_ring_map y' hy' x hx'))

theorem arbitrary_large_finset_of_preimages (hsurj : Function.Surjective Φ)
    (h_three_le_iterate : ∀ y₁ y₂ y₃, phi_injective_at Φ y₁ → phi_injective_at Φ y₂ → phi_injective_at Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_integrable_5 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) (D : ℕ) :
    ∃ i, ∃ S : Finset P, (∀ p ∈ S, exact_period_orbit Φ β i p) ∧ D ≤ S.card := by
  obtain ⟨i₀, z, hz⟩ := existence_of_under_surjectivity hsurj h_three_le_iterate h_integrable_5
  obtain ⟨N, hN⟩ := eventual_non_of_no_three_distinct (β := β) h_three_le_iterate
  have kernel_nonzero : ∀ j, ∃ p, exact_period_orbit Φ β (i₀ + j) p := by
    intro j
    induction j with
    | zero => exact ⟨z, hz⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, relation_successor_step hp⟩
  obtain ⟨p, hp⟩ := kernel_nonzero N
  have size_bound_2 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, exact_period_orbit Φ β (i₀ + N + k) q) ∧
      2 ^ k ≤ S.card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hc⟩ := ih
      obtain ⟨S', hS', hc'⟩ := finset_expansion_step (hN _ (by omega)) S hS
      exact ⟨S', hS', by rw [pow_succ]; omega⟩
  obtain ⟨S, hS, hc⟩ := size_bound_2 D
  exact ⟨_, S, hS, Nat.lt_two_pow_self.le.trans hc⟩

end valuation_height_bounds_4.exact_period_orbit_growth
