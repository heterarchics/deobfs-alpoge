import Proofs.height_discriminant_conjecture
import Proofs.computable_factorization
import Proofs.matrix_factorization_height

section

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open elimination_height_bounds multivariable_power_series_bounds

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem divisibility_of_constructed_function (e : ℕ → ℕ) (g : ℕ) : bounding_constant_definition g ∣ scaled_enumeration_function e g :=
  dvd_mul_left _ _

theorem bounded_by_constructed_function (h : growth_valuation_discriminant_bounds e C) :
    height_bound_family (scaled_enumeration_function e) fun g => composite_bound_matrix_quadratic_forms e C g (scaled_enumeration_function e g) := fun g =>
  have z : scaled_enumeration_function e g ≠ 0 :=
    mul_ne_zero (enumeration_ne_zero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((base_value_divisible_by_eight g).mul_right _).mul_right _,
    computable_factorization_exists h z (dvd_mul_right _ _)⟩

theorem computable_of_constructed_function (he : Computable e) : Computable (scaled_enumeration_function e) := by
  have h : Computable fun g => auxiliary_bound_g_N g 2 := auxiliary_bound_g_N_computable.comp .id (.const 2)
  have h' : Computable bounding_constant_definition := by
    unfold bounding_constant_definition
    exact computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) (computable_function_closure_alt.computable_factorial_computable_function_closure_alt
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt (by fun_prop) h))
  unfold scaled_enumeration_function
  exact computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_divisor_function he) h'

theorem computable_of_composite (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => composite_bound_matrix_quadratic_forms e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => bound_composed_g e x.1 := (computable_of_computable_enum he).comp .fst
  have h₂ : Computable fun g => auxiliary_height_coefficient (bound_expression_g_M_R g (M g) (4 * (g + 1).factorial)) :=
    auxiliary_height_coefficient_computable.comp (computable_composition_matrix_quadratic_forms_2 .id hM (by fun_prop))
  exact computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt h₁ (computable_function_closure_alt.computable_add_computable_function_closure_alt (h₂.comp .fst)
    (.const 1))) .snd)
    (computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt
      (computable_function_closure_alt.computable_list_range_computable_function_closure_alt h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem gaussian_sum_symmetric_matrix_formula {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : pair_of_fin_functions (Fin g) M) :
    theta_series_zero_linear_term M Ω b = complex_exponential_factor (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * eval_quadratic_form_on_lattice M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).1 = x :=
    funext fun i => by simp [hx, embed_real_to_complex_gaussian_sum_identities, scale_lattice_point]
  have h₂ : embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).2 = y :=
    funext fun i => by simp [hy, embed_real_to_complex_gaussian_sum_identities, scale_lattice_point]
  have h₃ : complex_exponential_factor (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = complex_exponential_factor (x ⬝ᵥ y) := by
    rw [complex_exponential_factor, complex_exponential_factor, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [eval_quadratic_form_on_lattice, gauss_sum_shifted, gauss_sum_theta, shifted_momentum, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, complex_exponential_factor, complex_exponential_factor, complex_exponential_factor,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem log_height_invariant_under_root_of_unity {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem height_data_structure_matrix_quadratic_forms.exists_same_height_with_gaussian_sum (z : height_data_structure_matrix_quadratic_forms g M L) (hM : M ≠ 0) :
    ∃ y, proportional_to_embedding z.i (theta_series_zero_linear_term M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, log_height_invariant_under_root_of_unity (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [gaussian_sum_symmetric_matrix_formula z.symmetric_implies.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, complex_exponential_factor, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem logheight_upper_bound (h : height_bound_conjecture_gaussian_theta_transformations_3) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.exists_same_height_with_gaussian_sum (by omega)
  exact e ▸ (hC _ _ z.symmetric_implies L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem exists_bounding_pair (h : height_bound_conjecture_gaussian_theta_transformations_3) : ∃ M C, height_bound_family M C := by
  choose M hM z_sub_x_ne_zero C hC using fun g => logheight_upper_bound h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, z_sub_x_ne_zero g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (discriminant_log_nonneg_valuation_height_bounds_5 L),
    g.cast_nonneg (α := ℝ)]

theorem strong_divisibility_and_bound_existence (h : height_bound_conjecture_gaussian_theta_transformations_3) :
    height_bound_exists_for_dim ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, torsion_point_height_bound_matrix_quadratic_forms g M d k D A := by
  obtain ⟨M, C, h⟩ := exists_bounding_pair h
  obtain ⟨D, -, p⟩ := computable_torsion_degree_bound_holds
  exact ⟨height_bound_main_theorem_matrix_quadratic_forms computable_degree_bound_exists_matrix_quadratic_forms_3 h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end matrix_quadratic_forms

end
