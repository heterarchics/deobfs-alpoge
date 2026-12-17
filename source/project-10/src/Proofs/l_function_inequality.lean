module
public import Proofs.complement_open_boundary
public import Proofs.orbit_encard_distinct
public import Proofs.cusp_form_period_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem main_result_9 : main_chain_to_valuation_height_bounds_5_2 := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f with hK
  have ha_applied : 0 < period_lattice_covolume L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), distinct_orbit_condition M a c L k w₀ → (k : ℝ) * period_lattice_covolume L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | distinct_orbit_condition M a c L k w} :=
      complement_subset_open_if_countable_boundary (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact cusp_form_period_pair_inequality hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / period_lattice_covolume L := by
    have h0 : distinct_orbit_condition M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / period_lattice_covolume L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * period_function a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * period_function a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (orbit_encard_implies_distinct_orbit_condition h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / period_lattice_covolume L := by
      rw [le_div_iff₀ ha_applied]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / period_lattice_covolume L)
    push_cast at h3 h4
    linarith
  have hD : period_orbit_count (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : period_orbit_count (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(period_orbit_count (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (period_orbit_count (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((period_orbit_count (Gamma0 M) a c L).toNat : ℝ) * period_lattice_covolume L
      ≤ (N : ℝ) * period_lattice_covolume L := by gcongr
    _ ≤ K / period_lattice_covolume L * period_lattice_covolume L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K ha_applied.ne'

end valuation_height_bounds_4
