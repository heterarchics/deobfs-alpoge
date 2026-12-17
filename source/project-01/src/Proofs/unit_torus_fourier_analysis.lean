import Proofs.complex_exp_torus
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev bool_mul_definable (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def probability_x (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem torus_of_real_is_open_quotient : IsOpenQuotientMap (probability_x (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def torus_section (x : UnitAddTorus d) : d → ℝ := Function.surjInv torus_of_real_is_open_quotient.surjective x
theorem section_differs_by_integer (t : d → ℝ) : ∃ m : d → ℤ, approximation_from_matrix_structure_homogeneous_approximation_4 (torus_section (probability_x t)) = approximation_from_matrix_structure_homogeneous_approximation_4 t + mv_poly_zero_coeff m := by
  have h : probability_x (torus_section (probability_x t)) = probability_x t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, torus_section (probability_x t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [approximation_from_matrix_structure_homogeneous_approximation_4, hm, int_vec_to_complex_entry]⟩
theorem fourier_on_torus (n : d → ℤ) (t : d → ℝ) : mFourier n (probability_x t) = ex (mv_poly_zero_coeff n ⬝ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 t) := by
  simp only [mFourier, probability_x, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [int_vec_to_complex_entry, approximation_from_matrix_structure_homogeneous_approximation_4, mul_assoc]

def equivariant_projection (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + mv_poly_zero_coeff m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + approximation_from_matrix_structure_homogeneous_approximation_4 (torus_section x))
def sum_adjugate_product_bound (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂bool_mul_definable d
variable {G : (d → ℂ) → ℂ}
theorem hat_at_torus_point (hp : equivariant_projection G) (w : d → ℂ) (t : d → ℝ) : hat G w (probability_x t) = G (w + approximation_from_matrix_structure_homogeneous_approximation_4 t) := by
  obtain ⟨m, hm⟩ := section_differs_by_integer t
  rw [hat, hm, ← add_assoc, hp]
theorem hat_continuous (hc : Continuous G) (hp : equivariant_projection G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap torus_of_real_is_open_quotient).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, hat_at_torus_point hp]
  unfold approximation_from_matrix_structure_homogeneous_approximation_4; fun_prop
theorem hat_integrable (hc : Continuous G) (hp : equivariant_projection G) (w : d → ℂ) : Integrable (hat G w) (bool_mul_definable d) :=
  ((hat_continuous hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem torus_integral_shift_invariant (hp : equivariant_projection G) {w : d → ℂ} (hw : is_real_vector w) : sum_adjugate_product_bound G w = sum_adjugate_product_bound G 0 := by
  rw [sum_adjugate_product_bound, sum_adjugate_product_bound, ← integral_add_right_eq_self (hat G 0) (probability_x fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := torus_of_real_is_open_quotient.surjective x
  have : probability_x t + (probability_x fun i => (w i).re) = probability_x (t + fun i => (w i).re) := by ext i; simp [probability_x]
  rw [this, hat_at_torus_point hp, hat_at_torus_point hp]; congr 1
  ext i; apply Complex.ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4, hw i, add_comm]
theorem torus_integral_complex_differentiable (he : holomorphic_function G) (hp : equivariant_projection G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => sum_adjugate_product_bound G (p + ζ • q) := by
  intro h_q_4
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (hat_continuous he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + approximation_from_matrix_structure_homogeneous_approximation_4 (torus_section x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall h_q_4 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := bool_mul_definable d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds h_q_4 one_pos)
    (Eventually.of_forall fun ζ => (hat_integrable he.1 hp _).1) (hat_integrable he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ h_q_4
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem torus_integral_shift_invariant_general (he : holomorphic_function G) (hp : equivariant_projection G) (w : d → ℂ) : sum_adjugate_product_bound G w = sum_adjugate_product_bound G 0 := by
  have := weighted_cone_sum_zero_coeff ((torus_integral_complex_differentiable he hp (approximation_from_matrix_structure_homogeneous_approximation_4 fun i => (w i).re) (approximation_from_matrix_structure_homogeneous_approximation_4 fun i => (w i).im)).sub_const (sum_adjugate_product_bound G 0))
    (fun x => sub_eq_zero.2 (torus_integral_shift_invariant hp fun i => by simp [approximation_from_matrix_structure_homogeneous_approximation_4])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4]
theorem vanishing_by_fourier_coefficient (he : holomorphic_function G) (hp : equivariant_projection G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (mv_poly_zero_coeff n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : sum_adjugate_product_bound G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.poly_eq_zero_on_dense (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (hat_continuous he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂bool_mul_definable d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂bool_mul_definable d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := torus_of_real_is_open_quotient.surjective x
      rw [fourier_on_torus, hat_at_torus_point hp, hat_at_torus_point hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * sum_adjugate_product_bound G w = 0
    rw [torus_integral_shift_invariant_general he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (probability_x fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [hat_at_torus_point hp, zero_add, ← hy.eq] at this
theorem fourier_coefficient_uniqueness {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (mv_poly_zero_coeff (n ξ) ⬝ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := torus_of_real_is_open_quotient.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [fourier_on_torus] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (bool_mul_definable d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (bool_mul_definable d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end matrix_quadratic_form_bounds.torus_fourier_theta_series
