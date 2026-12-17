module
public import Proofs.polynomial_filtration_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

def linear_recurrence_condition {S ι : Type} [CommRing S] [DecidableEq ι] (n : ℕ) (χ : ι → ℕ → S)
    (τ : (ι → ℕ) → S) : Prop :=
  ∀ (β : ι → ℕ) (a : ι), τ (β + Pi.single a n) = ∑ i ∈ Finset.range n, χ a i * τ (β + Pi.single a i)

theorem trace_satisfies_recurrence {S B ι : Type} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype ι] [DecidableEq ι] (tr : B →ₗ[S] S) {n : ℕ} {χ : ι → ℕ → S} {u : ι → B}
    (hu : ∀ a, u a ^ n = ∑ i ∈ Finset.range n, algebraMap S B (χ a i) * u a ^ i) :
    linear_recurrence_condition n χ fun β => tr (∏ a, u a ^ β a) := by
  intro β a
  have key : ∀ k : ℕ, ∏ e, u e ^ (β + Pi.single a k : ι → ℕ) e = (∏ e, u e ^ β e) * u a ^ k := by
    intro k
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single a (fun e _ he => by simp [he])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp
  simp only [key, hu, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem recurrence_universal_solution {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (Φ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds A) {n : ℕ}
    {c₀ c₁ : ℤ} (hc : 0 ≤ c₀) {χ : ι → ℕ → A} (hχ : ∀ a, ∀ i < n, χ a i ∈ Φ.F c₀ 0)
    {τ₀ : (ι → ℕ) → A} (hτ : ∀ β, (∀ a, β a < n) → τ₀ β ∈ Φ.F c₁ 0) :
    ∃ Q : (ι → ℕ) → A, (∀ β, Q β ∈ Φ.F (c₁ + c₀ * (∑ a, β a : ℕ)) 0) ∧
      ∀ (S : Type) [CommRing S] (φ : A →+* S) (τ : (ι → ℕ) → S),
        linear_recurrence_condition n (fun a i => φ (χ a i)) τ →
        (∀ β, (∀ a, β a < n) → τ β = φ (τ₀ β)) → ∀ β, τ β = φ (Q β) := by
  have main : ∀ (s : ℕ) (β : ι → ℕ), ∑ a, β a = s → ∃ q ∈ Φ.F (c₁ + c₀ * (s : ℕ)) 0,
      ∀ (S : Type) [CommRing S] (φ : A →+* S) (τ : (ι → ℕ) → S),
        linear_recurrence_condition n (fun a i => φ (χ a i)) τ →
        (∀ β, (∀ a, β a < n) → τ β = φ (τ₀ β)) → τ β = φ q := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro β hs
    by_cases hlt : ∀ a, β a < n
    · refine ⟨τ₀ β, Φ.mono (by nlinarith [(Nat.cast_nonneg s : (0 : ℤ) ≤ s)]) le_rfl (hτ β hlt), ?_⟩
      intro S _ φ τ _ h0
      exact h0 β hlt
    push Not at hlt
    obtain ⟨a, ha⟩ := hlt
    set β' := Function.update β a (β a - n) with hβ'
    have hβ : β = β' + Pi.single a n := by
      ext e
      by_cases he : e = a
      · subst he; simp [hβ']; omega
      · simp [hβ', he]
    have hsize : ∀ k, ∑ e, (β' + Pi.single a k : ι → ℕ) e = s - n + k := by
      intro k
      have h1 : ∑ e, (β' + Pi.single a k : ι → ℕ) e = ∑ e, β' e + k := by
        simp [Finset.sum_add_distrib]
      have h2 : ∑ e, β' e + n = s := by
        rw [← hs, hβ]; simp [Finset.sum_add_distrib]
      omega
    have hsn : n ≤ s := by
      have := hsize n
      rw [← hβ] at this
      omega
    have hq : ∀ i < n, ∃ q ∈ Φ.F (c₁ + c₀ * ((s - n + i : ℕ) : ℤ)) 0,
        ∀ (S : Type) [CommRing S] (φ : A →+* S) (τ : (ι → ℕ) → S),
          linear_recurrence_condition n (fun a i => φ (χ a i)) τ →
          (∀ β, (∀ a, β a < n) → τ β = φ (τ₀ β)) → τ (β' + Pi.single a i) = φ q :=
      fun i hi => ih (s - n + i) (by omega) _ (hsize i)
    choose! q h_prod_mem h_cover_witness using hq
    refine ⟨∑ i ∈ Finset.range n, χ a i * q i, ?_, ?_⟩
    · refine AddSubgroup.sum_mem _ fun i hi => ?_
      have hi : i < n := Finset.mem_range.mp hi
      have hm := Φ.mul_mem (hχ a i hi) (h_prod_mem i hi)
      refine Φ.mono ?_ (by simp) hm
      have hc' : ((s - n + i : ℕ) : ℤ) + 1 ≤ (s : ℤ) := by
        have : s - n + i + 1 ≤ s := by omega
        exact_mod_cast this
      nlinarith
    · intro S _ φ τ hrec h0
      rw [hβ, hrec β' a, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, h_cover_witness i (Finset.mem_range.mp hi) S φ τ hrec h0]
  choose Q hQ h_comap_eq_4 using fun β => main (∑ a, β a) β rfl
  exact ⟨Q, hQ, fun S _ φ τ hrec h0 β => h_comap_eq_4 β S φ τ hrec h0⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
