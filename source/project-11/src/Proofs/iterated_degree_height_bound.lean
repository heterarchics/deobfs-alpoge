import Proofs.coeff_degree_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private theorem iterated_polynomial_degree_and_height_bound (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (hδ : 1 ≤ δ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X]) (k n : ℕ)
    (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (iterate_step_operator M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((iterate_step_operator M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      house_sum_bivariate_poly (iterate_step_operator M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * house_sum_bivariate_poly A := by
  induction l generalizing A k n with
  | nil => simpa [iterate_step_operator] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have reduce_polynomial_identity_to_S : iterate_step_operator M (p :: l) A k = iterate_step_operator M l (operator_on_polynomial_ring M p.1 p.2 k A) (k + 1) := rfl
    obtain ⟨hd, hd'⟩ := natDegree_bound_house_gauss_norm_bounds M p.1 p.2 k n A hA hA'
    have hh := height_bound_house_gauss_norm_bounds M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (operator_on_polynomial_ring M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
        (by nlinarith) hd hd'
    rw [reduce_polynomial_identity_to_S]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc house_sum_bivariate_poly (iterate_step_operator M l (operator_on_polynomial_ring M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * house_sum_bivariate_poly (operator_on_polynomial_ring M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * (Real.exp (3 * Λ + 100 * δ) * house_sum_bivariate_poly A) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * house_sum_bivariate_poly A := by ring

theorem single_step_degree_and_height_bound (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (hδ : 1 ≤ δ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (double_iterate_step_operator M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((double_iterate_step_operator M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      house_sum_bivariate_poly (double_iterate_step_operator M δ (2 * δ ^ 4) A) ≤ Real.exp
          ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * house_sum_bivariate_poly A := by
  set l := (List.range δ).flatMap fun e => (List.range (2 * δ ^ 4)).map fun i =>
      (e + 1, 2 * δ ^ 4 - i) with hl
  have hlen : l.length = 2 * δ ^ 5 := by
    simp [hl, List.length_flatMap, List.sum_replicate]
    ring
  have hmem : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4 := by
    intro p hp
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨e, he, i, -, rfl⟩ := hp
    exact ⟨by simp; omega, by simp⟩
  have delta_pow_bound : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := iterated_polynomial_degree_and_height_bound M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
      (by rw [hlen]; exact delta_pow_bound) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans delta_pow_bound, fun j => (h2 j).trans delta_pow_bound, ?_⟩
  change house_sum_bivariate_poly (iterate_step_operator M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
