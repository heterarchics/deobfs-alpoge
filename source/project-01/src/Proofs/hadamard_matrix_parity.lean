module
public import Proofs.hadamard_gaussian_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private def hadamard_matrix_4x4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private lemma half_hadamard_entry (i k : Fin 4) :
    hadamard_matrix_four i k = (hadamard_matrix_4x4 i k : ℝ) / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [hadamard_matrix_four, hadamard_matrix_4x4]

private lemma half_hadamard_vector_sum (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ k, hadamard_matrix_four i k * (v k : ℝ) = ((∑ k, hadamard_matrix_4x4 i k * v k : ℤ) : ℝ) / 2 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [half_hadamard_entry]
  ring

private def parity_of_column_sum (n : Fin 4 → Fin g → ℤ) (j : Fin g) : Fin 2 :=
  ⟨((∑ k, n k j) % 2).toNat, by omega⟩

private lemma parity_cast_to_int (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    ((parity_of_column_sum n j : ℕ) : ℤ) = (∑ k, n k j) % 2 := by
  show (((∑ k, n k j) % 2).toNat : ℤ) = _
  omega

private def even_column_sum_set : Set (Fin 4 → Fin g → ℤ) :=
  {m | ∀ j, Even (∑ i, m i j)}

private def inverse_hadamard_half (n : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun i j => (∑ k, hadamard_matrix_4x4 i k * n k j - (∑ k, n k j) % 2) / 2

private def forward_hadamard_with_offset (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun k j => (∑ l, hadamard_matrix_4x4 k l * m l j) / 2 + if k = 0 then ((α j : ℕ) : ℤ) else 0

private lemma hadamard_forward_inverse_identity (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, hadamard_matrix_4x4 i k * forward_hadamard_with_offset α m k j = 2 * m i j + ((α j : ℕ) : ℤ) := by
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [forward_hadamard_with_offset, hadamard_matrix_4x4, Fin.sum_univ_four] <;> omega

private lemma parity_recovers_alpha (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) : parity_of_column_sum (forward_hadamard_with_offset α m) = α := by
  funext j
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  have ha := (α j).isLt
  have hs : (∑ k, forward_hadamard_with_offset α m k j) % 2 = ((α j : ℕ) : ℤ) := by
    simp [forward_hadamard_with_offset, hadamard_matrix_4x4, Fin.sum_univ_four]
    omega
  apply Fin.ext
  show ((∑ k, forward_hadamard_with_offset α m k j) % 2).toNat = (α j : ℕ)
  omega

private lemma inverse_transform_identity (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    2 * inverse_hadamard_half n i j + (∑ k, n k j) % 2 = ∑ k, hadamard_matrix_4x4 i k * n k j := by
  fin_cases i <;> simp [inverse_hadamard_half, hadamard_matrix_4x4, Fin.sum_univ_four] <;> omega

private lemma inverse_transform_even_column_sums (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    Even (∑ i, inverse_hadamard_half n i j) := by
  rw [Int.even_iff]
  simp [inverse_hadamard_half, hadamard_matrix_4x4, Fin.sum_univ_four]
  omega

private lemma hadamard_injective (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, hadamard_matrix_4x4 i k * n k j = ∑ k, hadamard_matrix_4x4 i k * n' k j) : n = n' := by
  funext k j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  have h3 := h 3 j
  simp [hadamard_matrix_4x4, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases k <;> simp <;> omega

private lemma half_hadamard_forward_real_identity (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, hadamard_matrix_four i k * (forward_hadamard_with_offset α m k j : ℝ) = (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  have h := half_hadamard_vector_sum (fun k => forward_hadamard_with_offset α m k j) i
  rw [h, hadamard_forward_inverse_identity α m hm]
  push_cast
  ring

private lemma half_hadamard_decomposition (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    ∑ k, hadamard_matrix_four i k * (n k j : ℝ) =
      (inverse_hadamard_half n i j : ℝ) + ((parity_of_column_sum n j : ℕ) : ℝ) / 2 := by
  have h := half_hadamard_vector_sum (fun k => n k j) i
  rw [h, ← inverse_transform_identity n i j,
    show ((parity_of_column_sum n j : ℕ) : ℝ) = (((∑ k, n k j) % 2 : ℤ) : ℝ) by
      rw [← parity_cast_to_int]; norm_cast]
  push_cast
  ring

private lemma injectivity_of_integer_matrix_transform (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, hadamard_matrix_four i k * (n k j : ℝ) = ∑ k, hadamard_matrix_four i k * (n' k j : ℝ)) :
    n = n' := by
  refine hadamard_injective n n' fun i j => ?_
  have e := h i j
  have hn := half_hadamard_vector_sum (fun k => n k j) i
  have hn' := half_hadamard_vector_sum (fun k => n' k j) i
  rw [hn, hn'] at e
  exact_mod_cast (div_left_inj' two_ne_zero).mp e

private lemma alternating_sum_over_binary_vectors (s : Fin g → ℤ) :
    ∑ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      if ∀ j, Even (s j) then (2 : ℂ) ^ g else 0 := by
  have hsplit : ∀ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      ∏ j, (-1 : ℂ) ^ (((β j : ℕ) : ℤ) * s j) := by
    intro β
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  have H_product_rule := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin 2)))
    (fun j b => (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j))
  rw [Fintype.piFinset_univ] at H_product_rule
  simp_rw [hsplit]
  rw [← H_product_rule]
  have log_height_bound_2 : ∀ j, ∑ b : Fin 2, (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j) =
      if Even (s j) then 2 else 0 := by
    intro j
    rw [Fin.sum_univ_two]
    rcases Int.even_or_odd (s j) with hj | hj
    · simp [hj, hj.neg_one_zpow, one_add_one_eq_two]
    · simp [hj.neg_one_zpow, Int.not_even_iff_odd.mpr hj]
  simp_rw [log_height_bound_2]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma poisson_summation_half_shift (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ((2 : ℂ) ^ g)⁻¹ * ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
          F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) =
      ∑' m : Fin 4 → Fin g → ℤ, even_column_sum_set.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m := by
  classical
  have hs : ∀ β : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) := by
    intro β
    refine Summable.of_norm ?_
    simpa [norm_mul] using summable_norm_iff.mpr hF
  rw [← Summable.tsum_finsetSum fun β _ => hs β, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_mul, alternating_sum_over_binary_vectors (fun j => ∑ i, m i j), Set.indicator_apply]
  simp only [even_column_sum_set, Set.mem_ofPred_eq]
  by_cases hm : ∀ j, Even (∑ i, m i j)
  · simp only [hm, implies_true, ↓reduceIte]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  · simp [hm]

private lemma has_sum_indicator_reindexing (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => if parity_of_column_sum n = α then
        F (fun i j => ∑ k, hadamard_matrix_four i k * (n k j : ℝ)) else 0)
      (∑' m : Fin 4 → Fin g → ℤ, even_column_sum_set.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m) := by
  have h1 := (hF.indicator even_column_sum_set).hasSum
  rw [← hasSum_subtype_iff_indicator] at h1
  have hinj : Function.Injective fun m : even_column_sum_set => forward_hadamard_with_offset α m.1 := by
    intro m m' h
    apply Subtype.ext
    funext i j
    have e := half_hadamard_forward_real_identity α m.1 m.2 i j
    rw [show forward_hadamard_with_offset α m.1 = forward_hadamard_with_offset α m'.1 from h,
      half_hadamard_forward_real_identity α m'.1 m'.2 i j] at e
    exact_mod_cast (add_right_cancel e).symm
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [ite_eq_right_iff]
    rintro rfl
    refine absurd ?_ hn
    refine ⟨⟨inverse_hadamard_half n, inverse_transform_even_column_sums n⟩, ?_⟩
    refine injectivity_of_integer_matrix_transform _ _ fun i j => ?_
    rw [half_hadamard_forward_real_identity _ _ (inverse_transform_even_column_sums n), half_hadamard_decomposition]
  · convert h1 using 1
    funext m
    simp only [Function.comp_apply]
    simp only [parity_recovers_alpha α m.1 m.2, ↓reduceIte]
    congr 1
    funext i j
    exact half_hadamard_forward_real_identity α m.1 m.2 i j

theorem poisson_summation_formula_gaussian_theta_transformations_2 (F : (Fin 4 → Fin g → ℝ) → ℂ)
    (hF : ∀ α : Fin g → Fin 2,
      Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ∑' n : Fin 4 → Fin g → ℤ, F (fun i j => ∑ k, hadamard_matrix_four i k * n k j) =
      ((2 : ℂ) ^ g)⁻¹ * ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) * F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  classical
  have hL := hasSum_sum fun α (_ : α ∈ Finset.univ) => has_sum_indicator_reindexing F α (hF α)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hL
  rw [hL.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => (poisson_summation_half_shift F α (hF α)).symm

end bounded_height_framework_2.gaussian_theta_transformations
