import Proofs.empty_module_19
import Proofs.computable_height_bound_2
import Proofs.matrix_quadratic_height

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K bounded_height_framework.gaussian_theta_transformations NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem gaussian_sum_scaling {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : connected_decomposition_group_action (Fin g) M) :
    theta_series_zero_linear_term M Ω b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * evaluate_quadratic_form M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).1 = x := funext fun i => by simp [hx, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point]
  have h₂ : embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2 = y := funext fun i => by simp [hy, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point]
  have h₃ : ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = ex (x ⬝ᵥ y) := by
    rw [ex, ex, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum, Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [evaluate_quadratic_form, gaussian_lattice_product, scaled_width_nnreal, affine_transform, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by rw [hx, hz]; rfl, ← hy, ← hz, ex, ex, ex,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem logheight_root_of_unity_invariant {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem theta_data_structure.exists_same_logheight_preimage (z : theta_data_structure g M L) (hM : M ≠ 0) :
    ∃ y, proportional_to_embedding z.i (theta_series_zero_linear_term M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, logheight_root_of_unity_invariant (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [gaussian_sum_scaling z.symm_implies.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, ex, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem logheight_upper_bound (h : height_bound_conjecture_gaussian_theta_transformations_3) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : theta_data_structure g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.exists_same_logheight_preimage (by omega)
  exact e ▸ (hC _ _ z.symm_implies L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem exists_M_C_property (h : height_bound_conjecture_gaussian_theta_transformations_3) : ∃ M C, height_bound_family M C := by
  choose M hM z_sub_x_ne_zero C hC using fun g => logheight_upper_bound h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, z_sub_x_ne_zero g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y, mul_nonneg (C g (finrank ℚ L)).cast_nonneg (log_discriminant_nonneg_height_bound_system L),
    g.cast_nonneg (α := ℝ)]

theorem main_result_combined_matrix_quadratic_forms (h : height_bound_conjecture_gaussian_theta_transformations_3) :
    height_bound_exists_for_dim ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, bounded_height_point_with_matrix g M d k D A := by
  obtain ⟨M, C, h⟩ := exists_M_C_property h
  obtain ⟨D, -, p⟩ := computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3
  exact ⟨height_bound_existence_matrix_quadratic_forms_2 morphism_preserves_height_properties_via_composition h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk => ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end matrix_quadratic_forms
