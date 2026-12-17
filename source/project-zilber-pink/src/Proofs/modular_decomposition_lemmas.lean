module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

namespace modular_arithmetic_decomposition

theorem bijective_composition_preserves_property_modular_arithmetic_decomposition {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : saturation_set → Γ} (h : proper_analytic_action_data E) {f : Γ → Δ}
    (hf : Function.Bijective f) : proper_analytic_action_data (f ∘ E) := by
  refine ⟨h.1.comp f, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hf.2 c
  have h_sum_elim_eq : (fun ω => (f ∘ E) ω = f a) = (fun ω => E ω = a) :=
    funext fun ω => propext hf.1.eq_iff
  rw [h_sum_elim_eq, h.2 a, Fintype.card_of_bijective hf]

theorem eq_of_mod_div_eq {a b k : ℕ} (h1 : a % k = b % k) (h2 : a / k = b / k) : a = b := by
  rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]

theorem zmod_eq_implies_mod_eq {a b n : ℕ} (h : (a : ZMod n) = (b : ZMod n)) : a % n = b % n := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using this

theorem div_lt_of_lt_mul_modular_arithmetic_decomposition {a k n : ℕ} (hk : 0 < k) (h : a < k * n) : a / k < n :=
  (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact h)

theorem decomposition_mod_mul (m0 M a : ℕ) :
    a = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) * (m0 * M) + a % m0) := by
  have h1 := Nat.div_add_mod a (m0 * M)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) = q at h1 ⊢
  generalize a % (m0 * M) = r at h1 h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h1
  subst h2
  ring

theorem triple_mod_decomposition (m0 M v₁ a : ℕ) :
    a % (m0 * M * v₁) = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) % v₁ * (m0 * M) + a % m0) := by
  have h0 := Nat.mod_mul (x := a) (a := m0 * M) (b := v₁)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  rw [h0]
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) % v₁ = q
  generalize a % (m0 * M) = r at h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h2
  ring

end modular_arithmetic_decomposition

end additive_combinatorics_sieve.Field
