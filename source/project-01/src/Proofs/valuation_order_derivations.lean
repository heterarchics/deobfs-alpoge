import Proofs.diophantine_implication_chains
import Proofs.transcendence_basis_transfer_3
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open derivation_approximation_framework in
theorem approximation_hypotheses_valuation_definitions.le {K R : Type} [Field K] [Field R] [Algebra K R] {n : ℕ} {D : Fin n → Derivation K R R} {V V' : ValuationSubring R} {ρ ρ' : R} (n' : ρ' ≠ 0)
    (d : ∀ w, ∃ c, V'.valuation w = V'.valuation (algebraMap K R c)) (sigma_tendsto_at_top : ∀ f : R, ∃ m > 0, ∃ g ≠ 0, full_data_transcendence_bounded_freeness D m (fun O => (ht ![f] O)⁻¹) g)
    (h : ∀ m g, full_data_transcendence_bounded_freeness D m (fun _ => 1) g → (V.valuation g ≤ V.valuation ρ ^ m ↔ V'.valuation g ≤ V'.valuation ρ' ^ m)) : V ≤ V' := fun f hf => by
  obtain ⟨m, -, g, g_at_base, b⟩ := sigma_tendsto_at_top f
  obtain ⟨c, e⟩ := d (ρ' ^ m / g)
  replace e := e.symm
  rw [map_div₀, eq_div_iff (V'.valuation.ne_zero_iff.2 g_at_base), ← map_mul, map_pow] at e
  have r : ∀ a, (∀ O : ValuationSubring R, O.valuation a ≤ ht ![f] O) → full_data_transcendence_bounded_freeness D m (fun _ => 1) (a * (algebraMap K R c * g)) := fun a l O o =>
    ((b O o).smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o.2 c)))).smul (mul_inv_le_one_of_le₀ (l O) zero_le)
  have r1 := r 1 fun O => (map_one O.valuation).trans_le (height_one_le_derivation_approximation_framework _ _)
  rw [one_mul] at r1
  have := (h m _ (r f fun O => valuation_le_height ![f] O 0)).1 ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' ((V.valuation_le_one_iff f).2 hf)).trans ((h m _ r1).2 e.le)))
  rw [map_mul, e] at this
  exact (V'.valuation_le_one_iff f).1 ((mul_le_iff_le_one_left (pow_pos (V'.valuation.pos_iff.2 n') m)).1 this)

theorem implies_statement : extended_hypotheses_bundle → valuation_subring_uniqueness_under_derivations := fun o n K R _ _ _ _ O V z D f gt k => by
  obtain ⟨ρ, poly_f, a, b⟩ := (k true).2.1
  obtain ⟨ρ', rho_preserves_integral_subring, a', b'⟩ := (k false).2.1
  have fiber_over_set : ∀ i, ∀ c ∈ O, algebraMap K R c ∈ V i := fun i c m => (k i).1.ge m
  have h : ∀ m q, derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) q → ((V true).valuation q ≤ (V true).valuation ρ ^ m ↔ (V false).valuation q ≤ (V false).valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l _ (fiber_over_set false)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l _ (fiber_over_set true)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have sigma_tendsto_at_top := fun y : R => (o.sigma_tendsto_at_top K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (approximation_hypotheses_valuation_definitions.le rho_preserves_integral_subring (k false).2.2 sigma_tendsto_at_top h) (approximation_hypotheses_valuation_definitions.le poly_f (k true).2.2 sigma_tendsto_at_top fun m q r => (h m q r).symm)
end ideal_saturation_main_theorems.D
