module
public import Proofs.q_series_convergence

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
def q_expansion_property (A : Subring ℂ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (K : ℕ) (β : ℕ → ℂ), (∀ k, β k ∈ A) ∧
    ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (qParam n τ ^ K * f τ)

private theorem hasSum_shift {β : ℕ → ℂ} {x S : ℂ} (M : ℕ)
    (h : HasSum (fun k => β k * x ^ k) S) :
    HasSum (fun k => (if M ≤ k then β (k - M) else 0) * x ^ k) (x ^ M * S) := by
  have hinj : Function.Injective (fun k : ℕ => k + M) := add_left_injective M
  rw [← hinj.hasSum_iff]
  · convert h.mul_left (x ^ M) using 1
    ext k
    simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
      Nat.add_sub_cancel, pow_add]
    ring
  · intro k hk
    have hMk : ¬ M ≤ k := fun hle => hk ⟨k - M, Nat.sub_add_cancel hle⟩
    simp [hMk]

private theorem shifted_coeff_in_subring {A : Subring ℂ} {β : ℕ → ℂ} (hβ : ∀ k, β k ∈ A) (M k : ℕ) :
    (if M ≤ k then β (k - M) else 0) ∈ A := by
  split_ifs
  · exact hβ _
  · exact A.zero_mem

theorem subring_membership_from_approximation {A : Subring ℂ} {n N : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ}
    (hβ : ∀ k, β k ∈ A) (h : qparam_expansion_property n N f β) : q_expansion_property A n f := by
  exact ⟨N, β, hβ, h.2⟩

theorem constant_has_q_expansion {A : Subring ℂ} (n : ℕ) {a : ℂ} (ha : a ∈ A) :
    q_expansion_property A n fun _ => a := by
  refine ⟨0, fun k => if k = 0 then a else 0, fun k => ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact ha
    · exact A.zero_mem
  · convert hasSum_single (f := fun k => (if k = 0 then a else 0) * qParam n τ ^ k) 0
      (fun k hk => by simp [hk]) using 1
    simp

theorem q_expansion_property.add {A : Subring ℂ} {n : ℕ} {f g : ℍ → ℂ} (hf : q_expansion_property A n f)
    (hg : q_expansion_property A n g) : q_expansion_property A n (f + g) := by
  obtain ⟨K₁, β, hβ, hf⟩ := hf
  obtain ⟨K₂, γ, hγ, hg⟩ := hg
  refine ⟨K₁ + K₂, fun k => (if K₂ ≤ k then β (k - K₂) else 0) + (if K₁ ≤ k then γ (k - K₁) else 0),
    fun k => A.add_mem (shifted_coeff_in_subring hβ K₂ k) (shifted_coeff_in_subring hγ K₁ k), fun τ => ?_⟩
  convert (hasSum_shift K₂ (hf τ)).add (hasSum_shift K₁ (hg τ)) using 1
  · ext k
    ring
  · simp only [Pi.add_apply, pow_add]
    ring

theorem q_expansion_property.tag_negate {A : Subring ℂ} {n : ℕ} {f : ℍ → ℂ} (hf : q_expansion_property A n f) :
    q_expansion_property A n (-f) := by
  obtain ⟨K, β, hβ, hf⟩ := hf
  refine ⟨K, fun k => -β k, fun k => A.neg_mem (hβ k), fun τ => ?_⟩
  convert (hf τ).neg using 1
  · ext k
    ring
  · simp only [Pi.neg_apply]
    ring

theorem q_expansion_property.mul {A : Subring ℂ} {n : ℕ} (hn : 0 < n) {f g : ℍ → ℂ}
    (hf : q_expansion_property A n f) (hg : q_expansion_property A n g) : q_expansion_property A n (f * g) := by
  obtain ⟨K₁, β, hβ, hf⟩ := hf
  obtain ⟨K₂, γ, hγ, hg⟩ := hg
  refine ⟨K₁ + K₂, fun k => ∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal k, β nat_log_eval.1 * γ nat_log_eval.2,
    fun k => A.sum_mem fun nat_log_eval _ => A.mul_mem (hβ _) (hγ _), fun τ => ?_⟩
  convert product_of_q_series hn hf hg τ using 1
  simp only [Pi.mul_apply, pow_add]
  ring

def q_expansion_subring_valuation_height_bounds_5 (A : Subring ℂ) {n : ℕ} (hn : 0 < n) : Subring (ℍ → ℂ) where
  carrier := {f | q_expansion_property A n f}
  zero_mem' := constant_has_q_expansion n A.zero_mem
  one_mem' := constant_has_q_expansion n A.one_mem
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.tag_negate
  mul_mem' hf hg := hf.mul hn hg

end valuation_height_bounds_4
