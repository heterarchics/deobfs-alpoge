import Proofs.harmonic_transfer_structure
import Proofs.exponential_factorial_bound

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open matrix_quadratic_forms ring_automorphism_lifting.K Matrix Complex bounded_height_framework.V.algebraic_independence_bounding

def iterated_growth_function_def (g : ℕ) : ℕ := 2 * matrix_quadratic_forms.def_factorial_power_bound g + 64 * g ^ 3

namespace gaussian_theta_braid

variable {g : ℕ}

def double_braid_map {N : ℕ} (b : derivation_rank_kernel_structure g N) : even_indexed_pair_type g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem braid_partition_invariance {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : derivation_rank_kernel_structure g N) : rational_point_lattice_term s (2 * N) Ω z (double_braid_map b).1 = rational_point_lattice_term s N Ω z b := by
  simp [rational_point_lattice_term, double_braid_map, mul_div_mul_left]

theorem gaussian_kernel_equals_theta_series (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    gaussian_kernel Ω s u = theta_function_kernel Ω (embed_real_to_complex_complex_exponential_fundamentals s) u := by
  rw [gaussian_kernel, theta_function_kernel, ex]
  congr 1
  have e : embed_real_to_complex_complex_exponential_fundamentals u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem gaussian_integral_identity {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : connected_decomposition_group_action (Fin g) N) (j : Fin g) :
    power_sum_x Ω (scaled_base_point b) (fun x => (x j : ℂ)) = ex (-(embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2)) * rational_point_lattice_term {j} N Ω 0 b := by
  rw [power_sum_x, theta_series_sum_matrix_quadratic_forms, rational_point_lattice_term, shifted_lattice_sum]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (scaled_base_point b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [scaled_base_point, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2 := by
    funext i
    simp [scaled_base_point, embed_real_to_complex_complex_exponential_fundamentals]
  rw [hu, hz, gaussian_kernel_equals_theta_series]
  congr 1
  simp [multiset_product_of_reals]

theorem exp_dot_product_norm_one (a b : Fin g → ℝ) : ‖ex (-(embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b))‖ = 1 := by
  have : embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, embed_real_to_complex_complex_exponential_fundamentals]
  rw [this, ex, Complex.norm_exp]
  simp

theorem determinant_lower_bound {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : witt_polynomial_data Ω) (hN : matrix_quadratic_forms.def_factorial_power_bound g ≤ N) :
    ∃ I : Fin g → connected_decomposition_group_action (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * matrix_quadratic_forms.trace_imaginary Ω)) ≤
        ‖(of fun k j => power_sum_x Ω (scaled_base_point (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [matrix_quadratic_forms.def_factorial_power_bound, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have boolean_component_weight : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, exp_growth_bound_matrix_quadratic_forms fun x : Fin g → ℝ => (x j : ℂ) := fun j => option_elim_has_property (some j)
  choose c hc hc' using fun k => matrix_coefficient_decomposition_matrix_quadratic_forms (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (connected_decomposition_group_action (Fin g) N) (Fin g) ℂ := of fun b j => power_sum_x Ω (scaled_base_point b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → connected_decomposition_group_action (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => gaussian_kernel Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => complex_exp_ne_zero_complex_exponential_fundamentals _
  let B : Matrix (Fin g) (Fin g) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Fin g) (Fin g) ℂ := of fun k j => (v k j : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e : S = (1 / (N : ℂ)) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      ext k j
      rcases eq_or_ne k j with rfl | hkj
      · simp [S, v, m]
      · simp [S, v, m, hkj, hkj.symm, Matrix.one_apply, Pi.single_apply]
    rw [e, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]
    simp
  have hB := det_continuity_bound (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (boolean_component_weight k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.truncated_theta_approximates_polynomial_times_theta hN (boolean_component_weight k) (hp j) 0
      rw [← hc' k Ω _ _ h.gen_set_at_j (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := exponential_factorial_bound hN
    have h_param_bound_4 : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ h_param_bound_4]
      nlinarith [mul_le_mul_of_nonneg_right f₄ h_param_bound_4.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * matrix_quadratic_forms.trace_imaginary Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, norm_eq_exp_neg_pi_times, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.quadratic_form_upper_bound_matrix_quadratic_forms (boolean_component_weight k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := det_product_bound (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem det_norm_equals {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → connected_decomposition_group_action (Fin g) N) :
    ‖(of fun k j => power_sum_x Ω (scaled_base_point (I k)) fun x => (x j : ℂ)).det‖ = ‖determinant_of_column_matrix N Ω I‖ := by
  have e : (of fun k j => power_sum_x Ω (scaled_base_point (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point (I k)).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point (I k)).2)) * (of fun k j => rational_point_lattice_term {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, gaussian_integral_identity]
  rw [e, det_mul_column, norm_mul, norm_prod, determinant_of_column_matrix]
  simp [exp_dot_product_norm_one]

end gaussian_theta_braid

theorem growth_iterate_lower_bound {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : iterated_growth_function_def g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.le_iterate_self 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_double_iterate g)
  have h_size_bound : 64 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_double_iterate g)
  have a₁ : g + 4 ≤ G^[3] g := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.two_pow_le_next_iterate a₁
  have b₁ : g + 2 ≤ G^[3] g := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.factorial_le_iterate_succ_iterate_growth_coefficient b₁
  have c₁ : matrix_quadratic_forms.def_factorial_power_bound g ≤ G^[5] g := h.dual_scalar_mul_le a₂ b₂
  have c₂ : 2 * matrix_quadratic_forms.def_factorial_power_bound g ≤ G^[6] g := h.dual_scalar_mul_le (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.two_pow_q_le_C h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.dual_scalar_mul_le (h.up h_size_bound (by norm_num)) d₁
  have e₁ : iterated_growth_function_def g ≤ G^[7] g := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open gaussian_theta_braid in
theorem divisibility_condition_holds_for_growth : gaussian_theta_braid iterated_growth_function_def := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : matrix_quadratic_forms.def_factorial_power_bound g ≤ N := by
    have : 2 * matrix_quadratic_forms.def_factorial_power_bound g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < matrix_quadratic_forms.def_factorial_power_bound g := by unfold matrix_quadratic_forms.def_factorial_power_bound; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω sym_implies => ?_⟩
  obtain ⟨I, hI⟩ := determinant_lower_bound sym_implies hN
  refine ⟨fun k => double_braid_map (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ matrix_quadratic_forms.trace_imaginary Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (sym_implies.half_sum_bounded_by_top i)
    have hl : (64 : ℝ) * g ^ 3 ≤ iterated_growth_function_def g := by
      unfold iterated_growth_function_def
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (matrix_quadratic_forms.def_factorial_power_bound g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (iterated_growth_function_def g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [det_norm_equals]
    simp only [evaluated_family, determinant_of_column_matrix, Function.comp_apply, braid_partition_invariance]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
