module
public import Proofs.hadamard_matrix_parity
public import Proofs.gaussian_theta_summability

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem has_sum_product_of_summable {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_ih⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_ih]
      exact (summable_mul_of_summable_norm h0 h_ih).hasSum
    have hs := Summable.mul_norm h0 h_ih
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have H_product_rule : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_sum_elim_eq : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext H_product_rule
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (H_product_rule p)
    exact ⟨e.hasSum_iff.mp (h_sum_elim_eq ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

theorem has_sum_shifted_product {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => ∏ i, theta_term_theta_series_summability_2 τ (z i) fun j => n i j + a i j)
      (product_of_terms 0 τ a z) := by
  have h := (has_sum_product_of_summable 4 (fun i (n : Fin g → ℤ) => theta_term_theta_series_summability_2 τ (z i) fun j => n j + a i j)
    fun i => (summable_product_norm_unit_shift 0 hτ (a i) (z i)).congr fun n => by simp [multiset_product_of_reals]).1
  convert h using 1
  simp only [product_of_terms, shifted_lattice_sum, multiset_product_of_reals, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_mul]

private theorem quadratic_form_invariance_under_linear_map (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ) :
    ∑ i, (fun j => ((∑ k, hadamard_matrix_four i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        τ *ᵥ (fun j => ((∑ k, hadamard_matrix_four i k * v k j : ℝ) : ℂ)) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v i j : ℂ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  simp [Fin.sum_univ_four, hadamard_matrix_four]
  ring

private theorem bilinear_form_invariance_under_linear_map (v : Fin 4 → Fin g → ℝ) (w : Fin 4 → Fin g → ℂ) :
    ∑ i, (fun j => ((∑ k, hadamard_matrix_four i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * w k j) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ w i := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp [Fin.sum_univ_four, hadamard_matrix_four]
  ring

private theorem product_invariance_under_linear_change (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ)
    (w : Fin 4 → Fin g → ℂ) :
    ∏ i, theta_term_theta_series_summability_2 τ (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * w k j)
        (fun j => ∑ k, hadamard_matrix_four i k * v k j) =
      ∏ i, theta_term_theta_series_summability_2 τ (w i) (v i) := by
  simp only [theta_term_theta_series_summability_2, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, quadratic_form_invariance_under_linear_map,
    bilinear_form_invariance_under_linear_map]

private theorem gauss_sum_shift_by_complex (τ : Matrix (Fin g) (Fin g) ℂ) (z c : Fin g → ℂ) (u : Fin g → ℝ) :
    theta_term_theta_series_summability_2 τ (z + c) u =
      theta_term_theta_series_summability_2 τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ c)) := by
  rw [theta_term_theta_series_summability_2, theta_term_theta_series_summability_2, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private theorem product_expansion_with_binary_shifts (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (α β : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) :
    phase_factor_gaussian_theta_transformations_4 a β *
        ∏ i, theta_term_theta_series_summability_2 τ (shifted_complex_transform z β i) (fun j => (m i j : ℝ) + shifted_real_transform a α i j) =
      ((2 : ℂ) ^ g)⁻¹ * ((-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        ∏ i, theta_term_theta_series_summability_2 τ (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * z k j)
          (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, hadamard_matrix_four i k * a k j)) := by
  have pair_fst_arg : ∀ i, shifted_complex_transform z β i =
      (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * z k j) + fun j => ((β j : ℕ) : ℂ) / 2 := fun i => rfl
  have hshift : ∀ i, (fun j => (m i j : ℝ) + shifted_real_transform a α i j) =
      fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, hadamard_matrix_four i k * a k j :=
    fun i => funext fun j => by rw [shifted_real_transform]; ring
  simp only [pair_fst_arg, hshift, gauss_sum_shift_by_complex, Finset.prod_mul_distrib, ← Complex.exp_sum,
    phase_factor_gaussian_theta_transformations_4]
  rw [show ∀ X P Y : ℂ, ((2 : ℂ) ^ g)⁻¹ * exp X * (P * exp Y) = ((2 : ℂ) ^ g)⁻¹ * (exp (X + Y) * P) from
    fun X P Y => by rw [Complex.exp_add]; ring]
  have bounded_dep_constant : (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) =
      exp (((∑ j, ((β j : ℕ) : ℤ) * ((α j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      one_mul]
  rw [bounded_dep_constant]
  congr 3
  simp only [dotProduct, Fin.sum_univ_four]
  push_cast
  simp [hadamard_matrix_four]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem decomposition_of_gaussian_theta_transformations {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    product_of_terms 0 τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      phase_factor_gaussian_theta_transformations_4 a β * product_of_terms 0 τ (shifted_real_transform a α) (shifted_complex_transform z β) := by
  have hF : ∀ α : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      ∏ i, theta_term_theta_series_summability_2 τ (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * z k j)
        (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, hadamard_matrix_four i k * a k j) := fun α =>
    (has_sum_shifted_product hτ (fun i j => ((α j : ℕ) : ℝ) / 2 + ∑ k, hadamard_matrix_four i k * a k j)
      fun i j => ∑ k, (hadamard_matrix_four i k : ℂ) * z k j).summable.congr fun m =>
        Finset.prod_congr rfl fun i _ => by
          congr 1
          funext j
          ring
  have key := poisson_summation_formula_gaussian_theta_transformations_2 (fun x => ∏ i, theta_term_theta_series_summability_2 τ (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * z k j)
    fun j => x i j + ∑ k, hadamard_matrix_four i k * a k j) hF
  beta_reduce at key
  rw [← (has_sum_shifted_product hτ a z).tsum_eq]
  calc ∑' n : Fin 4 → Fin g → ℤ, ∏ i, theta_term_theta_series_summability_2 τ (z i) (fun j => (n i j : ℝ) + a i j)
      = ∑' n : Fin 4 → Fin g → ℤ, ∏ i, theta_term_theta_series_summability_2 τ (fun j => ∑ k, (hadamard_matrix_four i k : ℂ) * z k j)
          (fun j => ∑ k, hadamard_matrix_four i k * (n k j : ℝ) + ∑ k, hadamard_matrix_four i k * a k j) :=
        tsum_congr fun n =>
          (product_invariance_under_linear_change τ (fun i j => (n i j : ℝ) + a i j) z).symm.trans
            (Finset.prod_congr rfl fun i _ => by
              congr 1
              funext j
              simp only [mul_add, Finset.sum_add_distrib])
    _ = _ := key
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← (has_sum_shifted_product hτ _ _).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun m => (product_expansion_with_binary_shifts τ a z α β m).symm

end bounded_height_framework.gaussian_theta_transformations
