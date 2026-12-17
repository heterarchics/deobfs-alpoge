module
public import Proofs.symplectic_action_structure
public import Proofs.unimodular_approximation
public import Proofs.gaussian_theta_bounds_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem imaginary_part_conjugation_gaussian_theta_transformations {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = congruent_transform_matrix U (τ.map Complex.im) := by
  ext i j
  simp [congruent_transform_matrix, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem det_preserved_under_integer_conjugation {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (congruent_transform_matrix U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [congruent_transform_matrix, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem imaginary_part_invariant_under_real_shift {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem positive_definite_bound_implies {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {vec_to_int : ℝ} (h_extra_16 : 0 < vec_to_int)
    (left_kernel_of_one_minus_eps : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, satisfies_cholesky_decomposition Y →
      (∀ x : Fin (g + 1) → ℝ, vec_to_int * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → vec_to_int * Y i i ≤ Y j j) ∧ ∀ i j, vec_to_int * |Y i j| ≤ Y i i) :
    uniform_density_condition (g + 1) M (vec_to_int / 2) := by
  intro τ hτ
  have hbdd := symplectic_action_structure.symplectic_action_imaginary_det_bdd_above (M := M) hτ
  have kernel_nonzero : (Set.range fun Γ : symplectic_action_structure (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, symplectic_action_structure.Le_refl (g + 1) M, rfl⟩
  have hpos : 0 < (((symplectic_action_structure.Le_refl (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup kernel_nonzero (half_lt_self hs)
  have h_tau0_nonneg : symmetric_positive_definite_complex_matrix (Γ₀.act τ) := Γ₀.act_preserves_property hτ
  obtain ⟨U, hU, fractal_witness⟩ := unimodular_integer_approximation h_tau0_nonneg.2
  obtain ⟨Γ₁', h_rewritten⟩ := exists_symplectic_conjugation_by_unit hM h4 hU
  have hτ₁ : symmetric_positive_definite_complex_matrix ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).act_preserves_property hτ
  have pos_def_preserved : ((Γ₁'.comp Γ₀).act τ).map Complex.im = congruent_transform_matrix U ((Γ₀.act τ).map Complex.im) := by
    rw [symplectic_action_structure.comp_act_is_comp, h_rewritten _ h_tau0_nonneg, imaginary_part_conjugation_gaussian_theta_transformations]
  obtain ⟨h_symplectic_7, hrewritten⟩ := exists_symplectic_adds_to_zero_zero (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have h_comp_act_eq : ((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [symplectic_action_structure.comp_act_is_comp, hrewritten _ hτ₁]
  have hτ₂ : symmetric_positive_definite_complex_matrix ((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) := (h_symplectic_7.comp (Γ₁'.comp Γ₀)).act_preserves_property hτ
  have h_map_im_eq : ((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = congruent_transform_matrix U ((Γ₀.act τ).map Complex.im) := by
    rw [h_comp_act_eq, imaginary_part_invariant_under_real_shift, pos_def_preserved]
  have term_bmbiki : sSup (Set.range fun Γ : symplectic_action_structure (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [h_map_im_eq, det_preserved_under_integer_conjugation hU]
    exact h₀
  have hasFDeriv_re_of_hasDerivAt : |(((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [h_comp_act_eq]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := left_kernel_of_one_minus_eps _ (h_map_im_eq ▸ fractal_witness)
  by_cases half_r_s_eq : 1 / 2 ≤ (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(h_symplectic_7.comp (Γ₁'.comp Γ₀)).toautomorphism_data_structure, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self h_extra_16.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at half_r_s_eq
    obtain ⟨symplectic_preserves_det, h_symplectic_result⟩ := exists_symplectic_preserves_imaginary_det (g := g) hM h4
    have h3 := (h_symplectic_result _ hτ₂).2
    have hle : ((symplectic_preserves_det.act ((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : symplectic_action_structure (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨symplectic_preserves_det.comp (h_symplectic_7.comp (Γ₁'.comp Γ₀)), rfl⟩
    have hasFDeriv_im_of_hasDerivAt : 0 < (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have has_deriv_re := abs_le.mp hasFDeriv_re_of_hasDerivAt
    have hlt : ‖((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((symplectic_preserves_det.act ((h_symplectic_7.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem main_bound_with_explicit_constant (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : uniform_density_condition g M (1 / bound_expression g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨automorphism_data_structure.Le_refl 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (bound_expression (g + 1) : ℝ) = 2 * bounding_constant_formula (g + 1) := by
      have h : bound_expression (g + 1) = 2 * bounding_constant_formula (g + 1) := by
        simp only [bound_expression, bounding_constant_formula]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / bound_expression (g + 1) = 1 / bounding_constant_formula (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact positive_definite_bound_implies hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (bounding_constant_positive _)))
      fun _ left_kernel_of_one_minus_eps => left_kernel_of_one_minus_eps.cholesky_decomposition_bounds

theorem global_uniform_bound_consequence : global_uniform_bound_gaussian_theta_transformations := fun g =>
  ⟨1 / bound_expression g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold bound_expression; positivity)),
    fun _ hM h4 => main_bound_with_explicit_constant g hM h4⟩

end bounded_height_framework_2.gaussian_theta_transformations
