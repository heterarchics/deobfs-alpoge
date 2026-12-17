module
public import Proofs.bordered_matrix_extension
public import Proofs.gaussian_theta_summability_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex

variable {g M : ℕ}

private theorem snoc_vec_mul_quadratic_form (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (σ : ℂ)
    (u : Fin g → ℂ) (v : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ bordered_matrix_extension τ w σ *ᵥ Fin.snoc (α := fun _ => ℂ) u v =
      u ⬝ᵥ τ *ᵥ u + 2 * v * (u ⬝ᵥ w) + σ * v ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, bordered_matrix_extension, Matrix.of_apply, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ x, v * (w x * u x) = u x * (w x * v) := fun x => by ring
  have h2 : ∀ i, 2 * v * (u i * w i) = u i * (w i * v) + u i * (w i * v) := fun i => by ring
  simp only [h1, h2, Finset.sum_add_distrib]
  ring

private theorem snoc_dot_snoc (u a : Fin g → ℂ) (v b : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ Fin.snoc (α := fun _ => ℂ) a b = u ⬝ᵥ a + v * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem theta_transform_formula (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} {w : Fin g → ℂ} {σ : ℂ}
    (h : symmetric_positive_definite_complex_matrix (bordered_matrix_extension τ w σ)) (c : derivation_rank_kernel_structure g M) (e e' : Fin M) :
    theta_series_zero_linear_term M (bordered_matrix_extension τ w σ) (extend_pair_by_last_cases c e e') =
      ∑' k : ℤ, cexp (Real.pi * I * σ * ((k : ℂ) + ((e : ℕ) : ℂ) / M) ^ 2 +
          2 * Real.pi * I * ((k : ℂ) + ((e : ℕ) : ℂ) / M) * ((e' : ℕ) : ℂ) / M) *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ (((k : ℂ) + ((e : ℕ) : ℂ) / M) • w) c := by
  rw [theta_series_zero_linear_term, theta_series_with_shift_gaussian_theta_transformations_3, ← (Fin.snocEquiv fun _ => ℤ).tsum_eq, Summable.tsum_prod]
  · refine tsum_congr fun k => ?_
    rw [theta_series_with_shift_gaussian_theta_transformations_3, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [← Complex.exp_add]
    congr 1
    set v : ℂ := (k : ℂ) + ((e : ℕ) : ℂ) / M
    set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M
    have hu : (fun j => (((Fin.snocEquiv fun _ => ℤ) (k, n) j : ℤ) : ℂ) + (((extend_pair_by_last_cases c e e').1 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) u v := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snocEquiv, extend_pair_by_last_cases, u, v]
    have hb : (fun j => (0 : Fin (g + 1) → ℂ) j + (((extend_pair_by_last_cases c e e').2 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) (fun j => ((c.2 j : ℕ) : ℂ) / M) (((e' : ℕ) : ℂ) / M) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [extend_pair_by_last_cases]
    have hz : (fun j => (v • w) j + ((c.2 j : ℕ) : ℂ) / M) = v • w + fun j => ((c.2 j : ℕ) : ℂ) / M := rfl
    rw [hu, hb, hz, snoc_vec_mul_quadratic_form, snoc_dot_snoc, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  · obtain hs := (bounded_height_framework_2.gaussian_theta_transformations.summable_product_norm_unit_shift 0 h (fun j => (((extend_pair_by_last_cases c e e').1 j : ℕ) : ℝ) / M)
      fun j => (((extend_pair_by_last_cases c e e').2 j : ℕ) : ℂ) / M).of_norm
    refine (hs.comp_injective (Fin.snocEquiv fun _ => ℤ).injective).congr fun p => ?_
    simp [bounded_height_framework_2.gaussian_theta_transformations.multiset_product_of_reals, bounded_height_framework_2.gaussian_theta_transformations.theta_function_kernel]

end bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure
