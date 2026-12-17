module
public import Proofs.sieve_lift_constructions

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.nonempty_existence_refined.cardinality_log_domain_bound

open spectral_character_approximation.Filter

theorem cardinality_log_bound_cardinality_log_domain_bound {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (kernel_nonzero_2 : 𝓔.Nonempty)
    (hinj : Function.Injective (lifted_eval 𝓔 N)) {B : ℝ} (hB : 0 ≤ B) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ B) :
    Real.log 𝓔.card + (Fintype.card (is_norm_on_R2 κ m) : ℝ) * Real.log N
      ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * Real.log (2 * B + 1) := by
  have is_unit_preserved_under_ring_map : ∀ x : lifted_state 𝓔 N, lifted_eval 𝓔 N x ∈ Fintype.piFinset (fun _ : is_norm_on_R2 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    have h1 := abs_le.mp (homogeneous_poly_eval_bound_galois_valuation_analytic_structure x α)
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [h1.1])
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (lifted_state 𝓔 N)
      ≤ (Fintype.piFinset fun _ : is_norm_on_R2 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (lifted_eval 𝓔 N) (by intro x _; exact is_unit_preserved_under_ring_map x)
      (by intro a _ b _ hab; exact hinj hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have field_ext_intro : Fintype.card (lifted_state 𝓔 N) = 𝓔.card * N ^ Fintype.card (is_norm_on_R2 κ m) := by
    simp [lifted_state, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card]
  rw [field_ext_intro] at hcard
  have omega1_relation : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hM : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ≤ 2 * B + 1 := by
    have e : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.toNat_of_nonneg (by omega)
    have e' : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast e
    rw [e']
    push_cast
    linarith [Int.floor_le B]
  have h_card_bound_43 : (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (is_norm_on_R2 κ m) ≤ (2 * B + 1) ^ Fintype.card (is_norm_on_R2 κ m) := by
    calc (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (is_norm_on_R2 κ m)
        = ((𝓔.card * N ^ Fintype.card (is_norm_on_R2 κ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((⌊B⌋ + 1 - -⌊B⌋).toNat ^ Fintype.card (is_norm_on_R2 κ m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ^ Fintype.card (is_norm_on_R2 κ m) := by push_cast; ring
      _ ≤ (2 * B + 1) ^ Fintype.card (is_norm_on_R2 κ m) := pow_le_pow_left₀ (by positivity) hM _
  have hE : (0 : ℝ) < 𝓔.card := by exact_mod_cast kernel_nonzero_2.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := Real.log_le_log (by positivity) h_card_bound_43
  rw [Real.log_mul hE.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  exact this

end spectral_character_approximation.Base.nonempty_existence_refined.cardinality_log_domain_bound
