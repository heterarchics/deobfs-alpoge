module
public import Proofs.schwarz_lemma_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler

private lemma valuation_power_closure {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : subadditive_monotone_functional R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem valuation_coefficient_bound_heights_valuations_kahler_3 : valuation_coefficient_bound_heights_valuations_kahler_2 := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, opaque_X_property_from_group_data, hout⟩ := hc F M L S n J wt
  have hmem : edge_point u H ∈ S'.V 0 ρ (l + n) :=
    opaque_X_property_from_group_data 0 ρ l (edge_point u H) (fun β => by simpa using hcoeff β) hcard
  have house_pow_le_pow_house : edge_point u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [edge_point, map_pow] using valuation_power_closure S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (edge_point u (H ^ p)) house_pow_le_pow_house β

end valuation_height_bounds_3.heights_valuations_kahler
