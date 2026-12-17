module
public import Proofs.power_series_lift_construction
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem ideal_lattice_representative_existence {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.reversed_polynomial_eval, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : vec_mod_q D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.reversed_polynomial_eval, (G.S : 𝓞 L)} ∧ basis_repr_to_zmod b N₀ (rep r) = r ∧
      (basis_repr_max_nat_abs b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.reversed_polynomial_eval, (G.S : 𝓞 L)} with ideal_span_def
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with h_ideal_span
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have h_n0_ne_zero : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have nonempty_set : ((G.S : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
  have s_in_sublattice : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have ideal_ne_bot : 𝔞 ≠ ⊥ := fun h => nonempty_set ((Submodule.eq_bot_iff _).1 h _ s_in_sublattice)
  have n_ne_bot : 𝔫 ≠ ⊥ := by
    rw [h_ideal_span, Ne, Ideal.span_singleton_eq_bot]
    exact h_n0_ne_zero
  have h_an_ne_bot : 𝔞 * 𝔫 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have h_bezout : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) h_bezout
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : vec_mod_q D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, lift_vec_to_O b r - x r ∈ 𝔫 := by
    refine ⟨fun r => ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * lift_vec_to_O b r, fun r => ?_, fun r => ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ s_in_sublattice)
    · have he : lift_vec_to_O b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * lift_vec_to_O b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * lift_vec_to_O b r) := by
        linear_combination (-(lift_vec_to_O b r)) * h1
      rw [he, h_ideal_span]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨lie_algebra_data, h_rep_zero, hsize⟩ := G.law.tov_nonempty h_an_ne_bot
  have h_log_height_bound_6 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ≤ (A * N₀) ^ Fintype.card D := by
    rw [map_mul, h_ideal_span, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  have bounded_integral_power_and_root : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ A * N₀ := by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) h_log_height_bound_6 (by positivity)
      _ = A * N₀ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hd
  have hc : 0 ≤ c := le_trans zero_le_one G.law.one_le
  have mul_ideal_le : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have h_ideal_mul_le : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r => lie_algebra_data (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r => ⟨?_, ?_, ?_⟩⟩
  · have hy := (Ideal.Quotient.eq).1 (h_rep_zero (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (mul_ideal_le hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := (Ideal.Quotient.eq).1 (h_rep_zero (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (h_ideal_mul_le hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (coeff_eq_zero_iff_dvd b N₀ _).2 hmem
    calc basis_repr_to_zmod b N₀ (lie_algebra_data (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = basis_repr_to_zmod b N₀ ((lie_algebra_data (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - lift_vec_to_O b r) + lift_vec_to_O b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [encode_additive, hz, coeff_reduction_divisor, zero_add]
  · calc (basis_repr_max_nat_abs b (lie_algebra_data (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left bounded_integral_power_and_root hc
      _ = c * A * N₀ := by ring

end additive_combinatorics_sieve.Field.basis_representation_round_trip
