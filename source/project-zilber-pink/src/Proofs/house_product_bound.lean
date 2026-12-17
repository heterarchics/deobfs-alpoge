module
public import Proofs.power_series_lift_construction
public import Proofs.measure_lift_carry_bounds
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem house_product_bound (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem measure_nonadditivity_bound {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    probability_x (fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (G.X k ω) (G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω))) ≠ inv_apply_2 b (G.X k ω) + G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => uniform_ball D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (uniform_ball D G.B₀ × uniform_ball D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → uniform_ball D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × uniform_ball D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_analytic_at_8 : proper_analytic_action_data fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.right_divisibility i ω, G.polynomial_closure i ω)) := independent_family_measure.equiv_preserves_valid_config G.equiv_extension_preserves_injectivity e
  obtain ⟨four_k_eq, -, hind⟩ := (indep_pair_iff_probabilistic_independence_bounds_3
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.right_divisibility i ω, G.polynomial_closure i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.right_divisibility i ω, G.polynomial_closure i ω))).2)).mp h_analytic_at_8
  have hF : measurable_wrt (fun ω => G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.right_divisibility i ω, G.polynomial_closure i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.right_divisibility j ω = G.right_divisibility j ω' := h2
    show G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω) = G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω')
    rw [hR]
  have h_proper_action_5 : proper_analytic_action_data (G.X k) := four_k_eq
  have h_ae_linear : Indep (G.X k) (fun ω => G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.modulus_exponent_shifted k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_entropy_bound_7 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_w_bound_3 : 0 ≤ G.field_val := by linarith [G.h_valuation_bound_20]
  have hPi : NumberField.house ((G.partial_product_primes k : 𝓞 L) : L) ≤ G.field_val ^ (G.n - k) := by
    have := house_product_bound (Finset.Ico k G.n) G.π h_w_bound_3 G.abs_le_mul_height_one
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg h_w_bound_3 _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, basis_repr_max_nat_abs b (G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω)) ≤ ⌊c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (basis_repr_max_nat_abs b (inv_apply_2 b (G.right_divisibility j ω)) : ℝ) ≤ (G.has_sesquilinear_decomposition : ℝ) := by
      exact_mod_cast (field_repr_coeff_lt_q b (G.right_divisibility j ω)).le
    calc (basis_repr_max_nat_abs b (G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.partial_product_primes k : 𝓞 L) : L) * basis_repr_max_nat_abs b (inv_apply_2 b (G.right_divisibility j ω)) :=
          G.law.field_height_mul_le_c3_house_height _ _
      _ ≤ c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg h_w_bound_3 _))
  have hKu : c ^ 4 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ) * (G.u : ℝ) ≤ (G.modulus_exponent_shifted k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have h_cast_left : (G.modulus_exponent_shifted k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [field_data_structure_field_valuation_galois.modulus_exponent_shifted, field_data_structure_field_valuation_galois.u, field_data_structure_field_valuation_galois.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.field_val * (G.has_sesquilinear_decomposition : ℝ) ≤ (G.B₀ : ℝ) := G.h_bound_ineq_2
    have h_h_le_u : G.field_val ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.field_val ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have transcendence_basis_implies_intermediate_field_generation : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [field_data_structure_field_valuation_galois.s, field_data_structure_field_valuation_galois.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [transcendence_basis_implies_intermediate_field_generation]
      nlinarith
    have house_pow_le_pow_house : G.field_val ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ h_w_bound_3 (h_h_le_u.trans hus) m
    rw [h_cast_left, hm, pow_succ]
    calc c ^ 4 * (G.field_val ^ m * G.field_val) * (G.has_sesquilinear_decomposition : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.field_val * (G.has_sesquilinear_decomposition : ℝ)) * (G.field_val ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right house_pow_le_pow_house hu.le)
            (mul_nonneg (pow_nonneg h_w_bound_3 _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (lift_carry_failure_bound b h_proper_action_5 h_ae_linear hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_entropy_bound_7 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.field_val ^ (G.n - k) * (G.has_sesquilinear_decomposition : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.modulus_exponent_shifted k : ℝ) := hKu
    _ = 1 * (G.modulus_exponent_shifted k : ℝ) := by ring

end additive_combinatorics_sieve.Field.basis_representation_round_trip
