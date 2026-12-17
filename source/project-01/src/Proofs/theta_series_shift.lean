module
public import Proofs.symplectic_reduction_properties
public import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def theta_series_sum_gaussian_theta_transformations_2 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + α) ⬝ᵥ τ *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 n + α)) +
    2 * Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + α) ⬝ᵥ (z + β)))

def rational_embedding_gaussian_theta_transformations (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem theta_sum_decomposition_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = theta_series_sum_gaussian_theta_transformations_2 τ (rational_embedding_gaussian_theta_transformations M c.1) (rational_embedding_gaussian_theta_transformations M c.2) z := by
  unfold theta_series_with_shift_gaussian_theta_transformations_3 theta_series_sum_gaussian_theta_transformations_2
  rfl

theorem theta_shift_invariance_first (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : theta_series_sum_gaussian_theta_transformations_2 τ (α + int_to_complex_embedding_gaussian_theta_transformations_2 k) β z = theta_series_sum_gaussian_theta_transformations_2 τ α β z := by
  unfold theta_series_sum_gaussian_theta_transformations_2
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + α) ⬝ᵥ τ *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 n + α)) +
      2 * Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : int_to_complex_embedding_gaussian_theta_transformations_2 (n + k) + α = int_to_complex_embedding_gaussian_theta_transformations_2 n + (α + int_to_complex_embedding_gaussian_theta_transformations_2 k) := by
    ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]; ring
  rw [this]

theorem theta_shift_second_characteristic (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : theta_series_sum_gaussian_theta_transformations_2 τ α (β + int_to_complex_embedding_gaussian_theta_transformations_2 l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l)) * theta_series_sum_gaussian_theta_transformations_2 τ α β z := by
  unfold theta_series_sum_gaussian_theta_transformations_2
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + α) ⬝ᵥ τ *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 n + α)) +
        2 * Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l)) *
        exp (2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem theta_shift_formula_gaussian_theta_transformations_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : theta_series_sum_gaussian_theta_transformations_2 τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        theta_series_sum_gaussian_theta_transformations_2 τ 0 0 (z + τ *ᵥ α + β) := by
  unfold theta_series_sum_gaussian_theta_transformations_2
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ α (int_to_complex_embedding_gaussian_theta_transformations_2 n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem theta_z_integer_shift (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : theta_series_sum_gaussian_theta_transformations_2 τ α β (z + int_to_complex_embedding_gaussian_theta_transformations_2 n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) * theta_series_sum_gaussian_theta_transformations_2 τ α β z := by
  rw [← theta_shift_second_characteristic]
  have hz : z + int_to_complex_embedding_gaussian_theta_transformations_2 n + β = z + (β + int_to_complex_embedding_gaussian_theta_transformations_2 n) := by abel
  unfold theta_series_sum_gaussian_theta_transformations_2
  rw [hz]

theorem theta_tau_integer_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : theta_series_sum_gaussian_theta_transformations_2 τ α β (z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) =
      exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) -
        2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (z + β))) * theta_series_sum_gaussian_theta_transformations_2 τ α β z := by
  unfold theta_series_sum_gaussian_theta_transformations_2
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) -
        2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 m + α) ⬝ᵥ τ *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 m + α)) +
        2 * Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have ratio_le_sum_cross : int_to_complex_embedding_gaussian_theta_transformations_2 (m + n) = int_to_complex_embedding_gaussian_theta_transformations_2 m + int_to_complex_embedding_gaussian_theta_transformations_2 n := by
    ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  have h1 := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ (int_to_complex_embedding_gaussian_theta_transformations_2 m) (int_to_complex_embedding_gaussian_theta_transformations_2 n)
  have h2 := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ α (int_to_complex_embedding_gaussian_theta_transformations_2 n)
  rw [ratio_le_sum_cross]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma theta_sum_unit_scale (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    theta_series_sum_gaussian_theta_transformations_3 1 τ u = theta_series_sum_gaussian_theta_transformations_2 τ 0 0 := by
  ext z
  unfold theta_series_sum_gaussian_theta_transformations_3 theta_series_sum_gaussian_theta_transformations_2
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 m + 0) ⬝ᵥ τ *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 m + 0)) +
      2 * Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = int_to_complex_embedding_gaussian_theta_transformations_2 (m + u) := by
    ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma theta_sum_unit_scale_range_singleton (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (theta_series_sum_gaussian_theta_transformations_3 1 τ) = {theta_series_sum_gaussian_theta_transformations_2 τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, theta_sum_unit_scale]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem theta_uniqueness (h_deformation : theta_span_submodule) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + int_to_complex_embedding_gaussian_theta_transformations_2 n) = exp (2 * Real.pi * I * (α ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n) =
      exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) -
        2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * theta_series_sum_gaussian_theta_transformations_2 τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have h_linear_map : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((h_linear_map.const_mul _).const_add _).neg.cexp.mul hf'
  have h_pos_zero_two : modular_form_transformation_property 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + int_to_complex_embedding_gaussian_theta_transformations_2 m - e - β = (w - e - β) + int_to_complex_embedding_gaussian_theta_transformations_2 m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m - e - β = (w - e - β) + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m := by abel
      have hs := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ.1 α (int_to_complex_embedding_gaussian_theta_transformations_2 m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := h_deformation g 1 τ one_pos hτ h h_pos_zero_two
  rw [theta_sum_unit_scale_range_singleton, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [theta_shift_formula_gaussian_theta_transformations_2 hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def residue_map_dual_number_valuation (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma int_to_fin_mod_cast (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((residue_map_dual_number_valuation M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [residue_map_dual_number_valuation]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma rational_decomposition (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      rational_embedding_gaussian_theta_transformations M (residue_map_dual_number_valuation M hM u) + int_to_complex_embedding_gaussian_theta_transformations_2 (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [rational_embedding_gaussian_theta_transformations, int_to_complex_embedding_gaussian_theta_transformations_2, int_to_fin_mod_cast]
  rw [hu]
  field_simp

theorem theta_rational_characteristic (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    theta_series_sum_gaussian_theta_transformations_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (rational_embedding_gaussian_theta_transformations M (residue_map_dual_number_valuation M hM u) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (fun j => v j / (M : ℤ)))) *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z (residue_map_dual_number_valuation M hM u, residue_map_dual_number_valuation M hM v) := by
  rw [rational_decomposition M hM u, rational_decomposition M hM v,
    theta_shift_invariance_first, theta_shift_second_characteristic, theta_sum_decomposition_gaussian_theta_transformations]

theorem theta_rational_differentiable (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (theta_series_sum_gaussian_theta_transformations_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : theta_series_sum_gaussian_theta_transformations_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (rational_embedding_gaussian_theta_transformations M (residue_map_dual_number_valuation M hM u) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (fun j => v j / (M : ℤ)))) *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z (residue_map_dual_number_valuation M hM u, residue_map_dual_number_valuation M hM v) := by
    ext z; exact theta_rational_characteristic M hM τ u v z
  rw [h]
  exact (gaussian_integral_analysis.differentiability_of_complex_matrix_function hτ.2 _).const_mul _

theorem theta_rational_linear_composition_differentiable (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      theta_series_sum_gaussian_theta_transformations_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (theta_rational_differentiable M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end bounded_height_framework_2.gaussian_theta_transformations
