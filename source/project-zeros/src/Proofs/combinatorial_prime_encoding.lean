module

public import Proofs.equiv_fiber_asymptotic_bound
public import Proofs.averaged_sequence_transform
public import Proofs.shifted_index_weight_bounds

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure combinatorial_data_prime_sum_bounded_measurable (F : Type) where
  power_bound_property : ℕ → ℕ
  centralizer_extension : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (power_bound_property n) → ℤ → ℕ
  g' : ∀ n, Fin (centralizer_extension n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (power_bound_property n) × Fin (Q n) → F
  y_injective : ∀ n, Function.Injective (y n)

def reversed_projection (ideal_witness : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((ideal_witness : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def combinatorial_data_prime_sum_bounded_measurable.ρ (D : combinatorial_data_prime_sum_bounded_measurable F) (n : ℕ) (u : F) : Option (Fin (D.power_bound_property n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev extended_index_type_prime_sum_bounded_measurable (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)))

abbrev target_type (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k)))

def encoding_map (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (num : ι → ℕ) : extended_index_type_prime_sum_bounded_measurable D num → target_type D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def coefficient_function (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (ideal_witness : ℕ) :
    extended_index_type_prime_sum_bounded_measurable D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = approximation_step_frobenius_approximation_convergence k then reversed_projection ideal_witness (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => reversed_projection ideal_witness (D.g' (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k)))

def real_valued_g (D : combinatorial_data_prime_sum_bounded_measurable F) (ideal_witness : ℕ) (n : ℕ) (t : Fin (D.power_bound_property n)) (j : ℕ) : ℝ :=
  (reversed_projection ideal_witness (D.g n t) j : ℝ)

theorem encoding_equivalence (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (he : Function.Injective e) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (ideal_witness : ℕ) (η : ℝ) (a b : F) :
    fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inl (a, b)) =
      affine_combination_sum e (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) (a, b) := by
  classical
  funext τ u
  simp only [fiber_sum_definition_prime_sum_bounded_measurable, affine_combination_sum, localized_averaged_seq, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold combinatorial_data_prime_sum_bounded_measurable.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.y_injective (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have h_reindex : encoding_map D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [encoding_map, hp₀]
      rw [if_pos h_reindex, hρ]
      by_cases hτ : τ = approximation_step_frobenius_approximation_convergence k
      · subst hτ
        simp [coefficient_function, option_to_seq]
        try rfl
      · have hτ' : ¬approximation_step_frobenius_approximation_convergence k = τ := fun h => hτ h.symm
        simp [coefficient_function, hτ, hτ', stepped_function_value]
    · rintro ⟨a', r, x⟩ _ kernel_nonzero_2
      split_ifs with hb
      · exfalso
        apply kernel_nonzero_2
        rcases x with t | t
        · simp only [encoding_map, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.y_injective _ hy
          subst this
          rfl
        · simp [encoding_map] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold combinatorial_data_prime_sum_bounded_measurable.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [option_to_seq, stepped_function_value]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [encoding_map, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [encoding_map] at hb
      · rfl

open Classical in
theorem evaluation_decomposition_at_inr (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (ideal_witness : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.centralizer_extension (num k))) :
    fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr ⟨k, a, r, t⟩) =
      fun τ u => stepped_function_value η (fun j => (reversed_projection ideal_witness (D.g' (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [fiber_sum_definition_prime_sum_bounded_measurable]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : extended_index_type_prime_sum_bounded_measurable D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn kernel_nonzero_2
    exfalso
    apply kernel_nonzero_2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [encoding_map] at hn'
    · simp only [encoding_map, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem card_finite_type_prime_sum_bounded_measurable_2 (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) :
    Fintype.card (extended_index_type_prime_sum_bounded_measurable D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.power_bound_property (num k) + D.centralizer_extension (num k))) := by
  simp [extended_index_type_prime_sum_bounded_measurable, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem card_finite_type_prime_sum_bounded_measurable_3 (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) :
    Fintype.card (target_type D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.centralizer_extension (num k)) := by
  simp [target_type, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem fiber_card_bound_by_index (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (num : ι → ℕ) (b : target_type D num) :
    (Finset.univ.filter fun n : extended_index_type_prime_sum_bounded_measurable D num => encoding_map D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : extended_index_type_prime_sum_bounded_measurable D num, encoding_map D e num n = encoding_map D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [encoding_map, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.y_injective _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [encoding_map] at hb
          · simp [encoding_map] at hb
          · simp only [encoding_map, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem distinct_elements_same_image_galois (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (ideal_witness : ℕ)
    (n n' : extended_index_type_prime_sum_bounded_measurable D num) (kernel_nonzero_2 : n ≠ n') (hb : encoding_map D e num n = encoding_map D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j ≠ 0) (h2 : ∃ j, coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ approximation_step_frobenius_approximation_convergence n.1 = τ ∧ approximation_step_frobenius_approximation_convergence n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.power_bound_property (num k))),
      (∃ j, coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness ⟨k, a, r, .inl t⟩ τ j ≠ 0) → approximation_step_frobenius_approximation_convergence k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra kernel_nonzero_2
    have : τ ≠ approximation_step_frobenius_approximation_convergence k := fun h => kernel_nonzero_2 h.symm
    simp [coefficient_function, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply kernel_nonzero_2
    simp only [encoding_map, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.y_injective _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [encoding_map] at hb
  · simp [encoding_map] at hb
  · simp only [encoding_map, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl kernel_nonzero_2

end spectral_character_approximation.prime_sum_bounded_measurable
