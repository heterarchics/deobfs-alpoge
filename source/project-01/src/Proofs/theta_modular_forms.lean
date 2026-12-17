import Proofs.smooth_theta_local_equiv
import Proofs.theta_frame_nonvanishing
import Proofs.theta_ideal_divisibility
import Proofs.transcendence_variant_bounds
import Proofs.gaussian_sum_theta
import Proofs.gaussian_theta_summability_5

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.extended_scheme_height_properties
open bounded_height_framework_2.gaussian_theta_transformations Matrix Complex MvPolynomial

variable {g : ℕ}

theorem geometric_sum_roots_of_unity_theta_modular_forms_and_root_of_unity {N : ℕ} (hN : 0 < N) (d : ℤ) :
    ∑ b : Fin N, exp (2 * Real.pi * I * ((d : ℂ) * ((b : ℕ) : ℂ) / N)) = if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hp : ∀ b : ℕ, exp (2 * Real.pi * I * ((d : ℂ) * (b : ℂ) / N)) = exp (2 * Real.pi * I * ((d : ℂ) / N)) ^ b := by
    intro b
    rw [← exp_nat_mul]; congr 1; ring
  simp only [hp]
  rw [Fin.sum_univ_eq_sum_range (fun b => exp (2 * Real.pi * I * ((d : ℂ) / N)) ^ b) N]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    have : exp (2 * Real.pi * I * ((((N : ℤ) * e : ℤ) : ℂ) / N)) = 1 := by
      rw [exp_eq_one_iff]; exact ⟨e, by push_cast; field_simp⟩
    rw [this]; simp
  · have h1 : exp (2 * Real.pi * I * ((d : ℂ) / N)) ≠ 1 := by
      rw [Ne, exp_eq_one_iff]
      rintro ⟨e, he⟩
      refine h ⟨e, ?_⟩
      have h2 : (d : ℂ) / N = e := mul_left_cancel₀ two_pi_I_ne_zero (by rw [he]; ring)
      have h3 : (d : ℂ) = N * e := by rw [← h2]; field_simp
      exact_mod_cast h3
    have h2 : exp (2 * Real.pi * I * ((d : ℂ) / N)) ^ N = 1 := by
      rw [← exp_nat_mul, exp_eq_one_iff]; exact ⟨d, by field_simp⟩
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

def homogeneous_eval_membership_relation (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial (derivation_rank_kernel_structure g N) ℂ, P.IsHomogeneous k ∧
    ∀ w, F w = eval (theta_function_gaussian_theta_transformations_3 N τ ((N : ℂ) • w)) P

theorem homogeneous_poly_span_closed {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {S : Set ((Fin g → ℂ) → ℂ)}
    (hS : ∀ F ∈ S, homogeneous_eval_membership_relation N k τ F) {F : (Fin g → ℂ) → ℂ} (hF : F ∈ Submodule.span ℂ S) : homogeneous_eval_membership_relation N k τ F := by
  induction hF using Submodule.span_induction with
  | mem F h => exact hS F h
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, fun w => by simp⟩
  | add F G _ _ h h' =>
    obtain ⟨P, hP, e⟩ := h
    obtain ⟨Q, hQ, e'⟩ := h'
    exact ⟨P + Q, hP.add hQ, fun w => by simp [e, e']⟩
  | smul c F _ h =>
    obtain ⟨P, hP, e⟩ := h
    exact ⟨C c * P, hP.C_mul c, fun w => by simp [e]⟩

theorem theta_function_is_degree_one {N : ℕ} (hN : 0 < N) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (u : Fin g → ℤ) :
    homogeneous_eval_membership_relation N 1 τ (theta_series_sum_gaussian_theta_transformations_3 (N ^ 2) τ u) := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have theta_nonvanishing : (0 : ℤ) < N := by exact_mod_cast hN
  let a : Fin g → Fin N := fun j => ⟨(u j % N).toNat, by
    have := Int.emod_lt_of_pos (u j) theta_nonvanishing
    have := Int.emod_nonneg (u j) theta_nonvanishing.ne'
    omega⟩
  let r : Fin g → ℤ := fun j => u j / N
  have hu : ∀ j, (u j : ℂ) = N * r j + ((a j : ℕ) : ℂ) := by
    intro j
    have h1 : ((a j : ℕ) : ℤ) = u j % N := Int.toNat_of_nonneg (Int.emod_nonneg (u j) theta_nonvanishing.ne')
    have h2 : u j = N * r j + ((a j : ℕ) : ℤ) := by rw [h1]; exact (Int.mul_ediv_add_emod _ _).symm
    exact_mod_cast h2
  let lam : (Fin g → Fin N) → ℂ := fun b => ((N : ℂ) ^ g)⁻¹ *
    exp (-(2 * Real.pi * I * ∑ j, ((r j : ℂ) + ((a j : ℕ) : ℂ) / N) * (((b j : ℕ) : ℂ) / N)))
  refine ⟨∑ b, C (lam b) * X (a, b), IsHomogeneous.sum _ _ _ fun b _ => (isHomogeneous_X ℂ _).C_mul _, fun w => ?_⟩
  let v : (Fin g → ℤ) → Fin g → ℂ := fun m j => m j + ((a j : ℕ) : ℂ) / N
  let T : (Fin g → ℤ) → ℂ := fun m =>
    exp (Real.pi * I * (v m ⬝ᵥ τ *ᵥ v m) + 2 * Real.pi * I * (v m ⬝ᵥ (N : ℂ) • w))
  let χ : (Fin g → Fin N) → (Fin g → ℤ) → ℂ := fun b m =>
    ∏ j, exp (2 * Real.pi * I * (((m j - r j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / N))
  have log_height_bound_2 : ∀ b m, lam b * exp (Real.pi * I * (v m ⬝ᵥ τ *ᵥ v m) +
      2 * Real.pi * I * (v m ⬝ᵥ fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N)) =
      ((N : ℂ) ^ g)⁻¹ * (T m * χ b m) := by
    intro b m
    simp only [lam, T, χ]
    rw [← exp_sum, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    have : (v m ⬝ᵥ fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N) = v m ⬝ᵥ (N : ℂ) • w +
        (∑ j, ((r j : ℂ) + ((a j : ℕ) : ℂ) / N) * (((b j : ℕ) : ℂ) / N) +
          ∑ j, ((m j - r j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / N) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, v]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [this, ← Finset.mul_sum]; ring
  have hsum : ∀ b : Fin g → Fin N, Summable fun m => exp (Real.pi * I * (v m ⬝ᵥ τ *ᵥ v m) +
      2 * Real.pi * I * (v m ⬝ᵥ fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N)) := by
    intro b
    have := (summable_product_norm_unit_shift 0 hτ (fun j => ((a j : ℕ) : ℝ) / N)
      (fun j => ((N : ℂ) • w) j + ((b j : ℕ) : ℂ) / N)).of_norm
    refine this.congr fun m => ?_
    simp [multiset_product_of_reals, theta_function_kernel, v]
  have h1 : eval (theta_function_gaussian_theta_transformations_3 N τ ((N : ℂ) • w)) (∑ b, C (lam b) * X (a, b)) =
      ∑' m, ∑ b : Fin g → Fin N, ((N : ℂ) ^ g)⁻¹ * (T m * χ b m) := by
    rw [Summable.tsum_finsetSum fun b _ => ((hsum b).mul_left (lam b)).congr (log_height_bound_2 b), map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval_C, eval_X, ← tsum_congr (log_height_bound_2 b), tsum_mul_left]
    rfl
  have h2 : ∀ m, ∑ b : Fin g → Fin N, ((N : ℂ) ^ g)⁻¹ * (T m * χ b m) =
      if ∀ j, (N : ℤ) ∣ m j - r j then T m else 0 := by
    intro m
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ b : Fin g → Fin N, χ b m = ∏ j, if (N : ℤ) ∣ m j - r j then (N : ℂ) else 0 := by
      simp only [← geometric_sum_roots_of_unity_theta_modular_forms_and_root_of_unity hN]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [this]
    split_ifs with h
    · simp only [h, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
      simp
  have hinj : Function.Injective fun (n : Fin g → ℤ) j => (N : ℤ) * n j + r j := fun n n' h =>
    funext fun j => mul_left_cancel₀ theta_nonvanishing.ne' (add_right_cancel (congrFun h j))
  rw [h1, tsum_congr h2, ← hinj.tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [if_pos fun j => ⟨n j, by ring⟩]
    have ratio_le_sum_cross : v (fun j => (N : ℤ) * n j + r j) = (N : ℂ) • fun j => (n j : ℂ) + (u j : ℂ) / ((N ^ 2 : ℕ) : ℂ) := by
      ext j
      simp only [v, Pi.smul_apply, smul_eq_mul, hu j]
      push_cast; field_simp; ring
    simp only [T, ratio_le_sum_cross, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 1
    push_cast; ring
  · intro m hm
    have hm' : ∀ j, (N : ℤ) ∣ m j - r j := by
      by_contra hc
      exact hm (if_neg hc)
    choose n hn using hm'
    exact ⟨n, funext fun j => by have := hn j; show (N : ℤ) * n j + r j = m j; linarith⟩

theorem exists_n_theta_homogeneous (g : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ k : ℕ,
    ∀ F, modular_form_transformation_property ((k + 1) * (2 * n) ^ 2) τ F → homogeneous_eval_membership_relation (2 * n) (k + 1) τ F := by
  obtain ⟨N₀, h⟩ := eventual_frame_membership_property_holds g
  refine ⟨N₀ + 1, Nat.succ_pos _, fun τ hτ => ?_⟩
  have hle : N₀ ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, modular_form_transformation_property ((2 * (N₀ + 1)) ^ 2) τ F → homogeneous_eval_membership_relation (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    homogeneous_poly_span_closed (by rintro _ ⟨u, rfl⟩; exact theta_function_is_degree_one (by omega) hτ u)
      (theta_span_submodule_main g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine homogeneous_poly_span_closed ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem theta_shift_invariance_theta_modular_forms_and_root_of_unity {N : ℕ} (hN : 0 < N) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ)
    (m : Fin g → ℤ) (c : derivation_rank_kernel_structure g N) :
    theta_series_with_shift_gaussian_theta_transformations_3 N τ (z + (2 * N : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m) c = theta_series_with_shift_gaussian_theta_transformations_3 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := theta_quasi_periodicity_main g N τ z 0 (fun j => 2 * N * m j) c hτ
  have e : shift_vector τ 0 (fun j => 2 * N * m j) = (2 * N : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m := by
    ext j; simp [shift_vector, int_to_complex_embedding_gaussian_theta_transformations_2, mulVec, dotProduct]
  rw [e] at h
  rw [h, (exp_eq_one_iff.2 ⟨∑ j, ((c.1 j : ℕ) : ℤ) * (2 * m j), ?_⟩ : exp _ = 1), one_mul]
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero,
    sub_zero, zero_add]
  push_cast
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem theta_shift_quadratic_phase {N : ℕ} (hN : 0 < N) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ)
    (m : Fin g → ℤ) (c : derivation_rank_kernel_structure g N) :
    theta_series_with_shift_gaussian_theta_transformations_3 N τ (z + (2 * N : ℂ) • τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) c =
      exp (-(Real.pi * I * (2 * N) ^ 2 * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) -
        2 * Real.pi * I * (2 * N) * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ z)) * theta_series_with_shift_gaussian_theta_transformations_3 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := theta_quasi_periodicity_main g N τ z (fun j => 2 * N * m j) 0 c hτ
  have e0 : (fun j => (((fun j => 2 * (N : ℤ) * m j) j : ℤ) : ℂ)) = (2 * N : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m := by
    ext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  have e : shift_vector τ (fun j => 2 * N * m j) 0 = (2 * N : ℂ) • τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m := by
    rw [shift_vector, e0, mulVec_smul]
    ext j; simp
  rw [e, e0] at h
  rw [h]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, 2 * m j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have e2 : ((2 * N : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      2 * N * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ z) + ∑ j, 2 * (m j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, int_to_complex_embedding_gaussian_theta_transformations_2, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have phi_preserves_sum_condition : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
    simp [dotProduct]
  rw [e2, phi_preserves_sum_condition, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  push_cast; ring

theorem descent_existence (g : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    elementary_equivalence.smooth_nonvanishing_theta_structure (theta_function_gaussian_theta_transformations_3 (2 * n) τ) := by
  obtain ⟨n, hn, h⟩ := exists_n_theta_homogeneous g
  refine ⟨n, hn, fun τ hτ => ?_⟩
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => riemann_theta_function_differentiable g (2 * n) τ c hτ
  refine ⟨?_, fun z s v ratio_le_sum_cross => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := main_theorem_gaussian_theta_transformations_7 g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : upper_triangle_indices g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, tau_deformation_by_basis, theta_function_gaussian_theta_transformations_3] using this
  · have hl := Fintype.linearIndependent_iff.1 (bounded_height_framework_2.gaussian_theta_transformations.theta_function_gaussian_sum_identities.theta_derivative_linear_independence_theta_function_gaussian_sum_identities g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← ratio_le_sum_cross]
        congr 1
        ext c
        have e1 : fderiv ℂ (theta_function_gaussian_theta_transformations_3 (2 * n) τ) z v c =
            fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] derivation_rank_kernel_structure g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, theta_shift_invariance_theta_modular_forms_and_root_of_unity hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, theta_shift_quadratic_phase hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

end matrix_quadratic_form_bounds.extended_scheme_height_properties
