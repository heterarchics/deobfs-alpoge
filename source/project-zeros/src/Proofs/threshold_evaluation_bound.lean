module

public import Proofs.combinatorial_prime_encoding
public import Proofs.galois_sieve_bound

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def threshold_nat (β₁ η : ℝ) : ℕ := (ceil_beta_over_eta β₁ η).toNat

theorem threshold_support_and_bound {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : bounded_frequency_condition_spectral_character_approximation β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < threshold_nat β₁ η) ∧ (threshold_nat β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < ceil_beta_over_eta β₁ η := by unfold ceil_beta_over_eta; exact Int.ceil_pos.mpr hpos
  have hE : ((threshold_nat β₁ η : ℕ) : ℤ) = ceil_beta_over_eta β₁ η := by unfold threshold_nat; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, from_membership⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr from_membership
    unfold ceil_beta_over_eta
    rw [Int.lt_ceil]
    linarith
  · have hR : ((threshold_nat β₁ η : ℕ) : ℝ) = ((ceil_beta_over_eta β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold ceil_beta_over_eta
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem fiber_cardinality_equals_Q (D : combinatorial_data_prime_sum_bounded_measurable F) (n : ℕ) (t : Fin (D.power_bound_property n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have h_set_eq_singleton : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold combinatorial_data_prime_sum_bounded_measurable.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold combinatorial_data_prime_sum_bounded_measurable.ρ
      split_ifs with hex
      · rw [D.y_injective n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [h_set_eq_singleton, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.y_injective n h)]
  simp

theorem evaluation_bounded_by_n {G : Type*} (D : combinatorial_data_prime_sum_bounded_measurable F) (ideal_witness : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ averaged_partial_seq (G := G) (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ τ b n j ∧
      averaged_partial_seq (G := G) (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ τ b n j ≤ n := by
  have log_height_bound : ∀ o : Option (Fin (D.power_bound_property n)),
      0 ≤ option_to_seq (real_valued_g D ideal_witness n) o j ∧ option_to_seq (real_valued_g D ideal_witness n) o j ≤ n := by
    rintro (_ | t)
    · simp [option_to_seq]
    · simp only [option_to_seq, real_valued_g, reversed_projection]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [averaged_partial_seq]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (log_height_bound _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, option_to_seq (real_valued_g D ideal_witness n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (log_height_bound _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem evaluation_vanishes_beyond_threshold {G : Type*} (D : combinatorial_data_prime_sum_bounded_measurable F) (ideal_witness : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : ideal_witness ≤ j) :
    averaged_partial_seq (G := G) (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ τ b n j = 0 := by
  simp only [averaged_partial_seq]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [option_to_seq, real_valued_g, reversed_projection]
    have : D.g n t ((ideal_witness : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem sum_evaluation_formula {G : Type*} (D : combinatorial_data_prime_sum_bounded_measurable F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < threshold_nat β₁ η) (hK : 1 ≤ D.power_bound_property n) (J : ℕ)
    (left_kernel_of_one_minus_eps : threshold_nat β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        averaged_partial_seq (G := G) (fun n => Fin (D.power_bound_property n)) (real_valued_g D (threshold_nat β₁ η)) D.ρ τ b n j =
      (D.Q n * D.power_bound_property n : ℕ) / (Fintype.card F : ℝ) * weighted_sum_over_range β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.power_bound_property n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.power_bound_property n ≠ 0)
  have ha : ∀ j, averaged_partial_seq (G := G) (fun n => Fin (D.power_bound_property n)) (real_valued_g D (threshold_nat β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((threshold_nat β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [averaged_partial_seq]
    rw [sum_option_eq_mul_sum (fiber_cardinality_equals_Q D n) (fun o => option_to_seq (real_valued_g D (threshold_nat β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have kernel_nonzero_2 : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k kernel_nonzero_2).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((threshold_nat β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (threshold_nat β₁ η), f ((threshold_nat β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) left_kernel_of_one_minus_eps)) fun j hj j_not_in_k => h0 _ ?_
    simp only [Finset.mem_range] at hj j_not_in_k
    omega
  have s2 : ∑ j ∈ Finset.range (threshold_nat β₁ η), f ((threshold_nat β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (threshold_nat β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (threshold_nat β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have main_theorem_chain_2_main_implication_chains : ∑ j ∈ Finset.range (threshold_nat β₁ η), f j = ∑ k ∈ Finset.Ico 0 (ceil_beta_over_eta β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, threshold_nat]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, main_theorem_chain_2_main_implication_chains]
  simp only [weighted_sum_over_range, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end spectral_character_approximation.prime_sum_bounded_measurable
