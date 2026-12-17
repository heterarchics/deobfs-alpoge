module
public import Proofs.gaussian_theta_transitivity

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private def scaled_integer_vector (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def theta_shift_exponent (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (scaled_integer_vector N p ⬝ᵥ τ *ᵥ scaled_integer_vector N p)) -
    2 * Real.pi * I * (scaled_integer_vector N p ⬝ᵥ z)

private lemma scalar_mul_lattice_scaling (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • shift_vector τ p q =
      shift_vector τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [shift_vector, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma theta_shift_by_lattice_gaussian_theta_transformations_4 (hQ : theta_quasi_periodicity_gaussian_theta_transformations_3) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    theta_function_gaussian_theta_transformations_3 N τ (z + (N : ℂ) • shift_vector τ p q) =
      exp (theta_shift_exponent N τ p z) • theta_function_gaussian_theta_transformations_3 N τ z := by
  funext c
  simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
  rw [scalar_mul_lattice_scaling, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (scaled_integer_vector N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [scaled_integer_vector, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, theta_shift_exponent]
  unfold scaled_integer_vector
  push_cast
  ring

private lemma affine_map_differentiable (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma congruent_points_differ_by_lattice (hI : two_congruence_implies_lattice_membership) {τ : Matrix (Fin g) (Fin g) ℂ}
    {z z' : Fin g → ℂ} (hτ : symmetric_positive_definite_imag τ) (h : theta_proportional_gaussian_theta_transformations_3 2 τ τ z z') :
    ∃ p q : Fin g → ℤ, z' = z + ((2 : ℕ) : ℂ) • shift_vector τ p q := by
  obtain ⟨p, q, hpq⟩ := hI g τ z z' hτ h
  exact ⟨p, q, by rw [hpq, Nat.cast_ofNat]⟩

theorem main_theorem_31 : main_theorem_2_gaussian_theta_transformations := by
  intro hD hV hI hQ hE g τ τ' R b hτ hτ' log_height_div
  have h2 : (0 : ℕ) < 2 := by norm_num
  have blocks_eq : 2 ∣ 2 := dvd_refl 2
  have valuation_bound_submodule_2 : (2 : ℕ) ≠ 0 := by norm_num
  choose κ h_nonneg_expression hκ using log_height_div
  have hθ : ∀ z, theta_function_gaussian_theta_transformations_3 2 τ z ≠ 0 := fun z => hV g 2 τ z h2 blocks_eq hτ
  have hcomp : ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 2 τ z c ≠ 0 →
      κ z = theta_series_with_shift_gaussian_theta_transformations_3 2 τ' (R *ᵥ z + b) c / theta_series_with_shift_gaussian_theta_transformations_3 2 τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, theta_series_with_shift_gaussian_theta_transformations_3 2 τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in nhds z0, theta_series_with_shift_gaussian_theta_transformations_3 2 τ z c ≠ 0 :=
      (hD g 2 τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 2 τ' (R *ᵥ z + b) c) z0 :=
      ((hD g 2 τ' c hτ').comp (affine_map_differentiable R b)) z0
    have hden : DifferentiableAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 2 τ z c) z0 := hD g 2 τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + ((2 : ℕ) : ℂ) • shift_vector τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        theta_function_gaussian_theta_transformations_3 2 τ' (R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • shift_vector τ p q)) =
        (κ (z + ((2 : ℕ) : ℂ) • shift_vector τ p q) * exp (theta_shift_exponent 2 τ p z) / κ z) •
          theta_function_gaussian_theta_transformations_3 2 τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • shift_vector τ p q) =
          R *ᵥ (z + ((2 : ℕ) : ℂ) • shift_vector τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, theta_shift_by_lattice_gaussian_theta_transformations_4 hQ valuation_bound_submodule_2 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [h_nonneg_expression z]
    obtain ⟨p', q', hpq⟩ := congruent_points_differ_by_lattice hI (z := R *ᵥ 0 + b)
      (z' := R *ᵥ 0 + b + R *ᵥ (((2 : ℕ) : ℂ) • shift_vector τ p q)) hτ'
      ⟨_, div_ne_zero (mul_ne_zero (h_nonneg_expression _) (exp_ne_zero _)) (h_nonneg_expression 0), hshift 0⟩
    have radius_bound_2 : R *ᵥ (((2 : ℕ) : ℂ) • shift_vector τ p q) =
        ((2 : ℕ) : ℂ) • shift_vector τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (scaled_integer_vector 2 p' ᵥ* R) +
        (2 * Real.pi * I) • scaled_integer_vector 2 p,
      -(Real.pi * I * (scaled_integer_vector 2 p' ⬝ᵥ τ' *ᵥ scaled_integer_vector 2 p')) -
        2 * Real.pi * I * (scaled_integer_vector 2 p' ⬝ᵥ b) +
        Real.pi * I * (scaled_integer_vector 2 p ⬝ᵥ τ *ᵥ scaled_integer_vector 2 p), fun z => ?_⟩
    have hz := hshift z
    rw [radius_bound_2, theta_shift_by_lattice_gaussian_theta_transformations_4 hQ valuation_bound_submodule_2 hτ'.1] at hz
    have eval2_homogeneous_scaling_compatible_embedding_lifting := smul_left_injective ℂ (hV g 2 τ' (R *ᵥ z + b) h2 blocks_eq hτ') hz
    have v_le_bound_expr : κ (z + ((2 : ℕ) : ℂ) • shift_vector τ p q) =
        exp (theta_shift_exponent 2 τ' p' (R *ᵥ z + b) - theta_shift_exponent 2 τ p z) * κ z := by
      rw [exp_sub, eval2_homogeneous_scaling_compatible_embedding_lifting]
      field_simp [h_nonneg_expression z, exp_ne_zero]
    rw [v_le_bound_expr]
    congr 2
    simp only [theta_shift_exponent, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, last_witness⟩ := hE g 2 τ κ h2 hτ hdiff h_nonneg_expression hper
  exact ⟨A, l, c, fun z => by rw [hκ z, last_witness z]⟩

end bounded_height_framework.gaussian_theta_transformations
