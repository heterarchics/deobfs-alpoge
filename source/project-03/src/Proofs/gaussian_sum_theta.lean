import Proofs.weighted_homogeneous_eval_4
import Proofs.theta_weighted_homogeneity
import Proofs.gaussian_theta_transformations_9
import Proofs.symplectic_theta_conjecture

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms MvPolynomial

variable {g : ℕ}

def first_component_normalized (M : ℕ) (c : derivation_rank_kernel_structure g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def second_component_normalized (M : ℕ) (c : derivation_rank_kernel_structure g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem gaussian_sum_decomposition_theta_function_gaussian_sum_identities {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ w c = ex (first_component_normalized M c ⬝ᵥ τ *ᵥ first_component_normalized M c +
      2 * (first_component_normalized M c ⬝ᵥ (w + second_component_normalized M c))) *
      scaled_width_nnreal τ (w + τ *ᵥ first_component_normalized M c + second_component_normalized M c) := by
  unfold theta_series_with_shift_gaussian_theta_transformations_3 scaled_width_nnreal
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← complex_exp_add_complex_exponential_fundamentals]
  unfold ex
  set a := first_component_normalized M c with ha
  set b := second_component_normalized M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [symmetric_matrix_dot_product_comm_complex_exponential_fundamentals hτ a (fun i => (n i : ℂ))]
  ring_nf

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities


noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms MvPolynomial

variable {g : ℕ}

theorem first_proj_rounding_eq_normalized {M : ℕ} (c : derivation_rank_kernel_structure g M) : embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point (n := Fin g) c).1 = first_component_normalized M c := by
  funext j; simp [embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, first_component_normalized]

theorem second_proj_rounding_eq_normalized {M : ℕ} (c : derivation_rank_kernel_structure g M) : embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point (n := Fin g) c).2 = second_component_normalized M c := by
  funext j; simp [embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, second_component_normalized]

theorem linear_map_rounding_identity {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    affine_transform Ω (scaled_base_point c) = Ω *ᵥ first_component_normalized M c + second_component_normalized M c := by
  rw [affine_transform, first_proj_rounding_eq_normalized, second_proj_rounding_eq_normalized]

theorem gaussian_sum_symmetry_identity {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : Ω.IsSymm) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g m) :
    discrete_gaussian_lattice m Ω z c = ex (-(first_component_normalized m c ⬝ᵥ second_component_normalized m c)) *
      theta_series_with_shift_gaussian_theta_transformations_3 m Ω ((m : ℂ) • z) c := by
  rw [gaussian_sum_decomposition_theta_function_gaussian_sum_identities sym_implies, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, discrete_gaussian_lattice, first_proj_rounding_eq_normalized, linear_map_rounding_identity]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem theta_lattice_translation_identity {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (c : derivation_rank_kernel_structure g N) :
    lift_to_away_den N Ω a c = ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a - first_component_normalized N c ⬝ᵥ second_component_normalized N c) *
      theta_series_with_shift_gaussian_theta_transformations_3 N Ω (affine_transform Ω a) c := by
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, gaussian_sum_decomposition_theta_function_gaussian_sum_identities h.1, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, alg_ev_map, gaussian_lattice_product, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals]
  have hper : affine_transform Ω (a + scaled_base_point c) = affine_transform Ω a + Ω *ᵥ first_component_normalized N c + second_component_normalized N c := by
    simp only [affine_transform, Prod.fst_add, Prod.snd_add, additive_complex_exponential_fundamentals, mulVec_add, first_proj_rounding_eq_normalized, second_proj_rounding_eq_normalized]; abel
  have hs : ((sym (scaled_base_point c) a : ℝ) : ℂ) = embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point (n := Fin g) c).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 - embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point (n := Fin g) c).2 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1 := by
    simp [sym, embed_real_to_complex_complex_exponential_fundamentals, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, additive_complex_exponential_fundamentals, first_proj_rounding_eq_normalized, second_proj_rounding_eq_normalized]
  set x := first_component_normalized N c
  set y := second_component_normalized N c
  simp only [affine_transform, add_dotProduct, dotProduct_add]
  rw [symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h.1 (embed_real_to_complex_complex_exponential_fundamentals a.1) x, dotProduct_comm (embed_real_to_complex_complex_exponential_fundamentals a.1) y]
  ring_nf

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities


noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms MvPolynomial

variable {g : ℕ}

theorem linear_map_surjective {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), affine_transform Ω a = z := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem theta_nonvanishing_theta_function_gaussian_sum_identities : theta_nonvanishing_gaussian_theta_transformations_5 := by
  intro g N τ z hN hN2 hτ
  have h : symmetric_positive_definite_imaginary τ := hτ
  obtain ⟨a, rfl⟩ := linear_map_surjective h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [theta_function_gaussian_theta_transformations_3, Pi.zero_apply] at e'
  rw [theta_lattice_translation_identity h, e', mul_zero, Pi.zero_apply]

theorem level_two_nonvanishing_theta_function_gaussian_sum_identities : level_two_nonvanishing_gaussian_theta_transformations := by
  intro g τ hτ z
  exact Function.ne_iff.1 (theta_nonvanishing_theta_function_gaussian_sum_identities g 2 τ z two_pos dvd_rfl hτ)

def scale_c_by_half_n {N : ℕ} (hN : 0 < N) (c : derivation_rank_kernel_structure g 2) : derivation_rank_kernel_structure g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem gaussian_sum_scale_invariance {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g 2) : theta_series_with_shift_gaussian_theta_transformations_3 N τ w (scale_c_by_half_n hN c) = theta_series_with_shift_gaussian_theta_transformations_3 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [theta_series_with_shift_gaussian_theta_transformations_3, scale_c_by_half_n, key]
  norm_num

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities


noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms MvPolynomial

variable {g : ℕ}

theorem theta_derivative_linear_independence_theta_function_gaussian_sum_identities : theta_derivative_linear_independence_gaussian_theta_transformations := by
  intro g N τ z hN hN2 hτ
  have h : symmetric_positive_definite_imaginary τ := hτ
  have monomial_weight : Differentiable ℂ (discrete_gaussian_lattice 2 τ) := differentiableOn_univ.1
    (analytic_on_mth_order_derivative (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : derivation_rank_kernel_structure g 2) (w : Fin g → ℂ), theta_series_with_shift_gaussian_theta_transformations_3 2 τ w c =
      ex (first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c) * discrete_gaussian_lattice 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [gaussian_sum_symmetry_identity h.1, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (discrete_gaussian_lattice 2 τ) ((2 : ℂ)⁻¹ • z) with hd_def
  have hd : ∀ (c : derivation_rank_kernel_structure g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 N τ w (scale_c_by_half_n hN c)) z v =
        ex (first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => theta_series_with_shift_gaussian_theta_transformations_3 N τ w (scale_c_by_half_n hN c)) = fun w =>
        ex (first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c) * discrete_gaussian_lattice 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [gaussian_sum_scale_invariance hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => discrete_gaussian_lattice 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (monomial_weight _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c) *
        discrete_gaussian_lattice 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have h_diff_det_2 : ∀ c : derivation_rank_kernel_structure g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : derivation_rank_kernel_structure g 2, l none * discrete_gaussian_lattice 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (scale_c_by_half_n hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      theta_function_gaussian_theta_transformations_3, Pi.zero_apply] at e
    rw [gaussian_sum_scale_invariance hN hN2, e2] at e
    simp only [hd] at e
    rw [h_diff_det_2]
    have kernel_nonzero := complex_exp_ne_zero_complex_exponential_fundamentals (first_component_normalized 2 c ⬝ᵥ second_component_normalized 2 c)
    apply mul_left_cancel₀ kernel_nonzero
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have h_singleton_seq : D t = (-l none) • discrete_gaussian_lattice 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.level2_theta_derivative_injective h_singleton_seq
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (theta_nonvanishing_theta_function_gaussian_sum_identities g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities


noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms MvPolynomial

variable {g : ℕ}

theorem eval_homogeneous_scalar_mul_gaussian_theta_transformations {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem linear_map_of_lattice_point (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l) = combined_index_map Ω M l.1 l.2 := by
  funext i
  simp [affine_transform, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, embed_real_to_complex_complex_exponential_fundamentals, combined_index_map, shift_vector, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem homogeneous_vanishing_on_special_points_theta_function_gaussian_sum_identities : homogeneous_vanishing_on_special_points_gaussian_theta_transformations := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG h_homogeneous_in_set z => ?_⟩
  have h : symmetric_positive_definite_imaginary τ := hτ
  by_contra hz
  set G' : MvPolynomial (derivation_rank_kernel_structure g N) ℂ :=
    bind₁ (fun c => C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c) G with bind_result
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (lift_to_away_den N τ a) G' =
      ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform τ a) ^ k * eval (theta_function_gaussian_theta_transformations_3 N τ (affine_transform τ a)) G := by
    intro a
    rw [← eval_homogeneous_scalar_mul_gaussian_theta_transformations hG, bind_result]
    change eval₂Hom (RingHom.id ℂ) (lift_to_away_den N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (lift_to_away_den N τ a)
      (C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, theta_function_gaussian_theta_transformations_3, theta_lattice_translation_identity h,
      ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := linear_map_surjective h z
  set H : MvPolynomial (Fin 1 × connected_decomposition_group_action (Fin g) N) ℂ := rename (fun c : derivation_rank_kernel_structure g N => ((0 : Fin 1), c)) G'
    with h_height_def_2
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × connected_decomposition_group_action (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_apply_10
      rw [Finset.mem_singleton] at h_apply_10
      subst h_apply_10
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_height_def_2, eval_rename]
      change eval (lift_to_away_den N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (complex_exp_ne_zero_complex_exponential_fundamentals _)) hz)
  have h_last_bound := hl H (Finset.mem_singleton_self _)
  rw [h_height_def_2, eval_rename] at h_last_bound
  change eval (lift_to_away_den N τ (scaled_lattice_vector_matrix_quadratic_forms_2 (N * k.factorial) (l 0))) G' ≠ 0 at h_last_bound
  rw [ev, linear_map_of_lattice_point, h_homogeneous_in_set, mul_zero] at h_last_bound
  exact h_last_bound rfl

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

