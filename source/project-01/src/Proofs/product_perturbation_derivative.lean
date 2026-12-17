module
public import Proofs.gaussian_theta_transformation_2
public import Proofs.gauss_sum_norm_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem single_insertion (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    product_of_terms (S + Pi.single k {l}) τ a z =
      shifted_lattice_sum (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, shifted_lattice_sum (S i) τ (a i) (z i) := by
  rw [product_of_terms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem derivative_general (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => product_of_terms S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * product_of_terms (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => shifted_lattice_sum (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => has_deriv_at_multiset_shift (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => product_of_terms S τ a (z + t • V)) h ?_
  simp only [single_insertion, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem derivative_single_direction (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => product_of_terms S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * product_of_terms (S + Pi.single k {j}) τ a z) 0 := by
  refine (derivative_general S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem linear_perturbation (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    shifted_complex_transform (z + t • fun k => c k • Pi.single j 1) β =
      shifted_complex_transform z β + t • fun k => (∑ m, (hadamard_matrix_four k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (hadamard_matrix_four k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (hadamard_matrix_four k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (hadamard_matrix_four k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (hadamard_matrix_four k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (hadamard_matrix_four k m : ℂ) * z m l +
        t * ((∑ m, (hadamard_matrix_four k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem symmetry_gaussian_theta_transformations (i k : Fin 4) : hadamard_matrix_four k i = hadamard_matrix_four i k := by
  fin_cases i <;> fin_cases k <;> simp [hadamard_matrix_four]

private theorem single_mul_sum_eval (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem single_sum_x (i k : Fin 4) :
    ∑ m, (hadamard_matrix_four k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = hadamard_matrix_four i k := by
  simp_rw [mul_comm (hadamard_matrix_four k _ : ℂ)]
  rw [single_mul_sum_eval, symmetry_gaussian_theta_transformations]

theorem single_site_expansion {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    product_of_terms (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      phase_factor_gaussian_theta_transformations_4 a β * ∑ k, (hadamard_matrix_four i k : ℂ) *
        product_of_terms (Pi.single k {j}) τ (shifted_real_transform a α) (shifted_complex_transform z β) := by
  have hL := derivative_single_direction 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, phase_factor_gaussian_theta_transformations_4 a β *
      product_of_terms 0 τ (shifted_real_transform a α) (shifted_complex_transform (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, phase_factor_gaussian_theta_transformations_4 a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (hadamard_matrix_four k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          product_of_terms (0 + Pi.single k {j}) τ (shifted_real_transform a α) (shifted_complex_transform z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [linear_perturbation]
    exact derivative_single_direction 0 hτ _ _ _ j
  have e : (fun t : ℂ => product_of_terms 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, phase_factor_gaussian_theta_transformations_4 a β *
        product_of_terms 0 τ (shifted_real_transform a α) (shifted_complex_transform (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => decomposition_of_gaussian_theta_transformations hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [single_mul_sum_eval, single_sum_x, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem double_site_expansion {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    product_of_terms (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      phase_factor_gaussian_theta_transformations_4 a β * ∑ k, ∑ k', (hadamard_matrix_four i k : ℂ) * (hadamard_matrix_four i' k' : ℂ) *
        product_of_terms (Pi.single k {j} + Pi.single k' {j'}) τ (shifted_real_transform a α) (shifted_complex_transform z β) := by
  have hL := derivative_single_direction (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, phase_factor_gaussian_theta_transformations_4 a β *
      ∑ k, (hadamard_matrix_four i k : ℂ) * product_of_terms (Pi.single k {j}) τ (shifted_real_transform a α)
        (shifted_complex_transform (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, phase_factor_gaussian_theta_transformations_4 a β * ∑ k, (hadamard_matrix_four i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (hadamard_matrix_four k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          product_of_terms (Pi.single k {j} + Pi.single k' {j'}) τ (shifted_real_transform a α) (shifted_complex_transform z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [linear_perturbation]
    exact derivative_single_direction _ hτ _ _ _ j'
  have e : (fun t : ℂ => product_of_terms (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, phase_factor_gaussian_theta_transformations_4 a β *
        ∑ k, (hadamard_matrix_four i k : ℂ) * product_of_terms (Pi.single k {j}) τ (shifted_real_transform a α)
          (shifted_complex_transform (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => single_site_expansion hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [single_mul_sum_eval, single_sum_x] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end bounded_height_framework_2.gaussian_theta_transformations
