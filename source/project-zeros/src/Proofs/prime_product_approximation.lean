module
public import Proofs.chebyshev_theta_bound
public import Proofs.galois_matrix_unramified_prime

@[expose] public section

noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.product_subset_extraction_2

theorem product_subset_extraction {α : Type*} [DecidableEq α] (f : α → ℝ) (B X : ℝ) (hB : 1 ≤ B)
    (hX : 1 ≤ X) (s : Finset α) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ B) (h : X ≤ ∏ a ∈ s, f a) :
    ∃ t ⊆ s, X ≤ ∏ a ∈ t, f a ∧ ∏ a ∈ t, f a ≤ B * X := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, h, ?_⟩
    simp only [Finset.prod_empty] at h ⊢
    nlinarith
  | insert a s ha ih =>
    have hf' : ∀ b ∈ s, 0 ≤ f b ∧ f b ≤ B := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    by_cases hs : X ≤ ∏ b ∈ s, f b
    · obtain ⟨t, height_one_spectrum_of_maximal, h1, h2⟩ := ih hf' hs
      exact ⟨t, height_one_spectrum_of_maximal.trans (Finset.subset_insert a s), h1, h2⟩
    · push_neg at hs
      refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      have hp : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => (hf' b hb).1
      nlinarith [ha0.1, ha0.2]

end additive_combinatorics_sieve.Field.field_galois_approximation.product_subset_extraction_2

namespace additive_combinatorics_sieve.Field.field_galois_approximation
open additive_combinatorics_sieve.Field

theorem prime_product_approximation (L : Type) [Field L] [NumberField L] :
    ∃ Z₀ : ℝ, ∀ Z X : ℝ, Z₀ ≤ Z → 1 ≤ X → Real.log X ≤ Z →
      ∃ Qs : Finset Nat.Primes, (∀ Q ∈ Qs, good_function_structure_probabilistic_independence_bounds L Q ∧ Z < (Q : ℝ) ∧ (Q : ℝ) ≤ 4 * Z) ∧
        X ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ∧ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ 4 * Z * X := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 additive_combinatorics_sieve.theta_difference_lower_bound_eventually
  refine ⟨max a (max ((NumberField.discr L).natAbs : ℝ) 1), ?_⟩
  intro Z X one_point_weighted_sum_probabilistic_independence_bounds hX nonvanishing_log_representation
  have h_nonneg_product_27 : a ≤ Z := le_of_max_le_left one_point_weighted_sum_probabilistic_independence_bounds
  have h_diff_on_ball : ((NumberField.discr L).natAbs : ℝ) ≤ Z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans one_point_weighted_sum_probabilistic_independence_bounds)
  have jac_det_field : 1 ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans one_point_weighted_sum_probabilistic_independence_bounds)
  have h_z_nonneg : 0 ≤ Z := by linarith
  set s : Finset Nat.Primes := (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime with h_s_def
  have hmem : ∀ Q ∈ s, Z < ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ 4 * Z := by
    intro Q hQ
    have hQ' := Finset.mem_Ioc.1 (Finset.mem_subtype.1 (h_s_def ▸ hQ :
      Q ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime))
    exact ⟨(Nat.floor_lt h_z_nonneg).1 hQ'.1, (Nat.le_floor_iff (by linarith)).1 hQ'.2⟩
  have cone_satisfaction : ∀ Q ∈ s, good_function_structure_probabilistic_independence_bounds L Q := by
    intro Q hQ
    unfold good_function_structure_probabilistic_independence_bounds
    intro hdvd
    have kernel_nonzero_2 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (Q : ℕ) ∣ (NumberField.discr L).natAbs := Int.ofNat_dvd_left.1 hdvd
    have h2 : (Q : ℕ) ≤ (NumberField.discr L).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 kernel_nonzero_2) h1
    have h3 : ((Q : ℕ) : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by exact_mod_cast h2
    linarith [(hmem Q hQ).1]
  have h_prod_nat_cast : ∏ Q ∈ s, ((Q : ℕ) : ℝ) =
      ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := by
    rw [h_s_def]
    exact Finset.prod_subtype_eq_prod_filter _
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have h_det_norm_lower_bound : X ≤ ∏ Q ∈ s, ((Q : ℕ) : ℝ) := by
    rw [h_prod_nat_cast]
    have hpos : ∀ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (0 : ℝ) < p := fun p hp => by
      exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hP : 0 < ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := Finset.prod_pos hpos
    rw [← Real.log_le_log_iff h_log_height_nonneg_4 hP, Real.log_prod (fun p hp => (hpos p hp).ne'),
      sum_log_primes_equals_theta_difference Z h_z_nonneg]
    linarith [ha Z h_nonneg_product_27]
  obtain ⟨t, height_one_spectrum_of_maximal, h1, h2⟩ := product_subset_extraction_2.product_subset_extraction (fun Q : Nat.Primes => ((Q : ℕ) : ℝ))
    (4 * Z) X (by linarith) hX s (fun Q hQ => ⟨by positivity, (hmem Q hQ).2⟩) h_det_norm_lower_bound
  refine ⟨t, fun Q hQ => ⟨cone_satisfaction Q (height_one_spectrum_of_maximal hQ), hmem Q (height_one_spectrum_of_maximal hQ)⟩, ?_, ?_⟩
  · push_cast
    exact h1
  · push_cast
    exact h2

end additive_combinatorics_sieve.Field.field_galois_approximation
