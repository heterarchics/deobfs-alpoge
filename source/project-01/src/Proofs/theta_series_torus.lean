import Proofs.theta_series_torus_fourier
import Proofs.unit_torus_fourier_analysis
import Proofs.period_matrix_transforms
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((mv_poly_zero_coeff n - y ∘ .inr) ⬝ᵥ τ *ᵥ (mv_poly_zero_coeff n - y ∘ .inr) / 2 + (mv_poly_zero_coeff n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def base_scale_factor (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℂ) : ℂ := ∑' n, term τ y n
def chi_extended (m : fin_g_coproduct g → ℤ) : ℂ := ex (mv_poly_zero_coeff (m ∘ .inl) ⬝ᵥ mv_poly_zero_coeff (m ∘ .inr) / 2)
def gaussian_term_torus_fourier_theta_series (τ : valuation_ring_structure g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (mv_poly_zero_coeff n ⬝ᵥ τ *ᵥ mv_poly_zero_coeff n / 2 + mv_poly_zero_coeff n ⬝ᵥ z)
theorem formula_submodule_weight_bounds (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℚ) : coefficient_true_branch τ y = base_scale_factor τ fun i => (y i : ℂ) := by
  unfold coefficient_true_branch base_scale_factor term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_vec_to_complex_entry, sub_eq_add_neg, neg_div]
theorem symplectic_form_on_fin_g (x y : fin_g_coproduct g → ℂ) : sigma_ratio (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [sigma_ratio, J, dotProduct, mulVec, int_matrix_to_complex_entry, one_apply]
theorem wittrig_evaluation_condition_instance : complex_structure_matrix (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem scalar_extension_of_symplectic_form : mem_iterated_kernel_iff (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, int_matrix_to_real_entry, one_apply]
theorem dot_product_preserves_integers {κ : Type} [Fintype κ] (a b : κ → ℤ) : mv_poly_zero_coeff a ⬝ᵥ mv_poly_zero_coeff b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, int_vec_to_complex_entry]
theorem symmetric_matrix_dot_product_torus_fourier_theta_series {τ : valuation_ring_structure g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem theta_shift_formula_torus_fourier_theta_series (τ : valuation_ring_structure g) (m : fin_g_coproduct g → ℤ) (y : fin_g_coproduct g → ℂ) :
    base_scale_factor τ (y + mv_poly_zero_coeff m) = chi_extended m * ex (sigma_ratio (J (Fin g) ℤ) (mv_poly_zero_coeff m) y / 2) * base_scale_factor τ y := by
  rw [base_scale_factor, base_scale_factor, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + mv_poly_zero_coeff m) ∘ .inl = y ∘ .inl + mv_poly_zero_coeff (m ∘ .inl) := rfl
  have e2 : (y + mv_poly_zero_coeff m) ∘ .inr = y ∘ .inr + mv_poly_zero_coeff (m ∘ .inr) := rfl
  have phi_preserves_sum_condition : (mv_poly_zero_coeff m) ∘ .inl = mv_poly_zero_coeff (m ∘ .inl) := rfl
  have bounded_rational_projection_from_linear_map : (mv_poly_zero_coeff m) ∘ .inr = mv_poly_zero_coeff (m ∘ .inr) := rfl
  simp only [term, chi_extended, ← ex_additive_law, Equiv.coe_addRight, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, map_add, add_sub_add_right_eq_sub, symplectic_form_on_fin_g]
  refine ex_periodic_mod_two (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← dot_product_preserves_integers]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (mv_poly_zero_coeff (m ∘ .inl))]
  ring
theorem theta_poisson_summation_torus_fourier_theta_series {τ : valuation_ring_structure g} (h : τ.IsSymm) (w : Fin g → ℂ) : stabilizer_of_fixed_point (J (Fin g) ℤ) (base_scale_factor τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [base_scale_factor, base_scale_factor, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← ex_additive_law, e1, e2, symplectic_form_on_fin_g, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize mv_poly_zero_coeff n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    symmetric_matrix_dot_product_torus_fourier_theta_series h w u]
  ring
theorem monomial_decompose_single {τ : valuation_ring_structure g} (h : τ.IsSymm) (y : fin_g_coproduct g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * gaussian_term_torus_fourier_theta_series τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, gaussian_term_torus_fourier_theta_series, ← ex_additive_law]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, symmetric_matrix_dot_product_torus_fourier_theta_series h (y ∘ .inr) (mv_poly_zero_coeff n)]
  ring
theorem summable_multidim_product {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem posdef_matrix_lower_bound_torus_fourier_theta_series {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def word_map_in_power (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem gaussian_decay_summable_torus_fourier_theta_series {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (word_map_in_power (g := g) c R) :=
  summable_multidim_product (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem theta_term_norm_bound_torus_fourier_theta_series {τ : valuation_ring_structure g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖gaussian_term_torus_fourier_theta_series τ z n‖ ≤ word_map_in_power c R n := by
  rw [gaussian_term_torus_fourier_theta_series, complex_exp_norm_torus_fourier_theta_series, word_map_in_power, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (mv_poly_zero_coeff n ⬝ᵥ τ *ᵥ mv_poly_zero_coeff n / 2 + mv_poly_zero_coeff n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, int_vec_to_complex_entry]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem theta_series_abs_summable_torus_fourier_theta_series {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (z : Fin g → ℂ) : Summable fun n => ‖gaussian_term_torus_fourier_theta_series τ z n‖ := by
  obtain ⟨c, hc, H⟩ := posdef_matrix_lower_bound_torus_fourier_theta_series h.2
  exact (gaussian_decay_summable_torus_fourier_theta_series hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (theta_term_norm_bound_torus_fourier_theta_series H le_rfl)
theorem term_series_abs_summable {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (y : fin_g_coproduct g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [monomial_decompose_single h.1, norm_mul]; exact (theta_series_abs_summable_torus_fourier_theta_series h _).mul_left _
theorem differentiable_implies_analytic_torus_fourier_theta_series {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : holomorphic_function f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem theta_series_analytic_torus_fourier_theta_series {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : holomorphic_function fun z => ∑' n, gaussian_term_torus_fourier_theta_series τ z n := by
  obtain ⟨c, hc, H⟩ := posdef_matrix_lower_bound_torus_fourier_theta_series h.2
  have ht : ∀ n, holomorphic_function fun z => gaussian_term_torus_fourier_theta_series τ z n := fun n => differentiable_implies_analytic_torus_fourier_theta_series (by unfold gaussian_term_torus_fourier_theta_series dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (gaussian_decay_summable_torus_fourier_theta_series hc _)
      fun n x hx => theta_term_norm_bound_torus_fourier_theta_series H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (gaussian_decay_summable_torus_fourier_theta_series hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => theta_term_norm_bound_torus_fourier_theta_series H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem theta_function_analytic {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : holomorphic_function (base_scale_factor τ) := by
  unfold base_scale_factor
  simp only [monomial_decompose_single h.1, tsum_mul_left]
  refine (differentiable_implies_analytic_torus_fourier_theta_series (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (theta_series_analytic_torus_fourier_theta_series h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → fin_g_coproduct g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem theta_function_nonzero {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : base_scale_factor τ ≠ 0 := by
  intro h0
  have := fourier_coefficient_uniqueness (theta_series_abs_summable_torus_fourier_theta_series h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (approximation_from_matrix_structure_homogeneous_approximation_4 t) 0))
    simp [base_scale_factor, term, gaussian_term_torus_fourier_theta_series, ex_additive_law]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [gaussian_term_torus_fourier_theta_series, ex_zero] at h2
theorem eigenvalue_characterization_torus_fourier_theta_series (l1 : inverse_sq_list) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℂ) :
    frobenius_power_apply (cast_to_complex τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, frobenius_power_apply (cast_to_complex τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun ratio_le_sum_cross => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : frobenius_power_apply (cast_to_complex τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, ratio_le_sum_cross, h1, smul_sub]
  have h3 : frobenius_power_apply (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [cast_to_complex, mulVec, dotProduct, real_matrix_to_complex_entry] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (frobenius_power_apply (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem lattice_polarization_property (l1 : inverse_sq_list) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : theta_structure_torus_fourier_theta_series (J (Fin g) ℤ) chi_extended (cast_to_complex τ) (base_scale_factor τ) := by
  have hH : base_scale_factor τ ∈ theta_submodule (J (Fin g) ℤ) (cast_to_complex τ) := ⟨theta_function_analytic h, fun v ratio_le_sum_cross => by
    obtain ⟨w, rfl⟩ := (eigenvalue_characterization_torus_fourier_theta_series l1 h v).1 ratio_le_sum_cross; exact theta_poisson_summation_torus_fourier_theta_series h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (mv_poly_zero_coeff m) (base_scale_factor τ) = chi_extended m • base_scale_factor τ := fun m => eigenvalue_shift_characterization.2 (theta_shift_formula_torus_fourier_theta_series τ m)
  have A : ∀ f ∈ theta_submodule (J (Fin g) ℤ) (cast_to_complex τ), (∀ m, L (J (Fin g) ℤ) (mv_poly_zero_coeff m) f = chi_extended m • f) →
      holomorphic_function (fun z => f (Sum.elim z 0)) ∧ equivariant_projection (fun z => f (Sum.elim z 0)) ∧
        (sum_adjugate_product_bound (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((eigenvalue_characterization_torus_fourier_theta_series l1 h _).2 ⟨w, rfl⟩)
    have a1 : holomorphic_function (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : valuation_ring_structure g) (0 : valuation_ring_structure g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : equivariant_projection (fun z => f (Sum.elim z 0)) := fun z m => by
      have := eigenvalue_shift_characterization.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : mv_poly_zero_coeff (Sum.elim m 0 : fin_g_coproduct g → ℤ) = Sum.elim (mv_poly_zero_coeff m) 0 := by ext (i | i) <;> simp [int_vec_to_complex_entry]
      rw [e, symplectic_form_on_fin_g] at this
      simpa [← Sum.elim_add_add, chi_extended, ex_zero] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := vanishing_by_fourier_coefficient a1 a2 (fun n => ⟨ex (mv_poly_zero_coeff n ⬝ᵥ τ *ᵥ mv_poly_zero_coeff n / 2), τ *ᵥ (-mv_poly_zero_coeff n), fun z => by
      have box_power := eigenvalue_shift_characterization.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : mv_poly_zero_coeff (Sum.elim 0 n : fin_g_coproduct g → ℤ) = Sum.elim (0 : Fin g → ℂ) (mv_poly_zero_coeff n) := by ext (i | i) <;> simp [int_vec_to_complex_entry]
      have box_scalar_multiple := hx (-mv_poly_zero_coeff n) (Sum.elim z (mv_poly_zero_coeff n))
      rw [e, symplectic_form_on_fin_g] at box_power
      rw [symplectic_form_on_fin_g] at box_scalar_multiple
      simp only [← Sum.elim_add_add, chi_extended, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, ex_zero, neg_zero, one_mul, add_neg_cancel] at box_power box_scalar_multiple
      rw [add_comm, box_scalar_multiple, box_power, ← mul_assoc, ← mul_assoc, ← ex_additive_law, ← ex_additive_law]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ mv_poly_zero_coeff n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨wittrig_evaluation_condition_instance, ((l1 g).1 τ h).1, by rw [scalar_extension_of_symplectic_form]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, theta_function_nonzero h,
    fun f hf hl => ?_⟩
  · rw [chi_extended, ← ex_additive_law, add_halves, dot_product_preserves_integers, exp_int_one]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨box_power, box_scalar_multiple, -⟩ := A f hf hl
    have h0 := fun h' => theta_function_nonzero h (a3 h')
    set c := sum_adjugate_product_bound (fun z => f (Sum.elim z 0)) 0 / sum_adjugate_product_bound (fun z => base_scale_factor τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (hat_integrable box_power.1 box_scalar_multiple 0) ((hat_integrable a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change sum_adjugate_product_bound _ 0 - c * sum_adjugate_product_bound _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end matrix_quadratic_form_bounds.torus_fourier_theta_series
