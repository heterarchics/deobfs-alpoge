import Proofs.galois_height_inequality
import Proofs.homogeneous_poly_scaling

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : abelian_data g q C ⊥} {ψ : Fin m →
    phase_space_pair (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def scaled_product_cubic_def (F G : phase_space_pair (Fin g) → ℂ) (x : phase_space_pair (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem scaled_product_transform_identity (F G : phase_space_pair (Fin g) → ℂ) (w : phase_space_pair (Fin g)) :
    gauss_kernel_twist 1 ((2 : ℝ) • w) (scaled_product_cubic_def F G) = scaled_product_cubic_def (gauss_kernel_twist 1 w F)
      (gauss_kernel_twist 1 w G) := by
  funext x
  have e : complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities ((2 : ℝ) • w) x) = complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul, bilinear_smul_left, bilinear_smul_right]
    congr 1
    push_cast
    ring
  simp only [gauss_kernel_twist, scaled_product_cubic_def, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem scaled_product_scalar_linearity (a b : ℂ) (F G : phase_space_pair (Fin g) → ℂ) :
    scaled_product_cubic_def (a • F) (b • G) = (a * b ^ 3) • scaled_product_cubic_def F G := by
  funext x
  simp only [scaled_product_cubic_def, Pi.smul_apply, smul_eq_mul]
  ring

private theorem theta_scaling_half {F : phase_space_pair (Fin g) → ℂ} (hF : oscillatory_integrand_class Ω 1 F) :
    oscillatory_integrand_class Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, complex_map_smul, bilinear_form_smul_gaussian_sum_identities, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem theta_function_product {k k' : ℝ} {F G : phase_space_pair (Fin g) → ℂ} (hF : oscillatory_integrand_class Ω k F)
    (hG : oscillatory_integrand_class Ω k' G) :
    oscillatory_integrand_class Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, is_additive_to_multiplicative]
  ring

private theorem theta_pair_nonvanishing (h : valid_kahler_potential Ω) (p u : phase_space_pair (Fin g)) :
    oscillatory_integrand_class Ω 1 (scaled_product_cubic_def (gauss_kernel_twist 1 p (gauss_sum_shifted Ω))
    (gauss_kernel_twist 1 u (gauss_sum_shifted Ω))) ∧
    scaled_product_cubic_def (gauss_kernel_twist 1 p (gauss_sum_shifted Ω)) (gauss_kernel_twist 1 u (gauss_sum_shifted Ω)) ≠ 0 := by
  have gaussians_is_gaussian (t) := theta_scaling_half (h.theta_analytic_one.gauss_kernel_twist h t)
  have ne (t) : (fun x => gauss_kernel_twist 1 t (gauss_sum_shifted Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.theta_nonzero_gaussian_sum_identities (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, gauss_kernel_twist, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (complex_exp_never_zero _))
  have h₂ := theta_function_product (gaussians_is_gaussian u) (gaussians_is_gaussian u)
  have h₃ := theta_function_product h₂ (gaussians_is_gaussian u)
  have e : scaled_product_cubic_def (gauss_kernel_twist 1 p (gauss_sum_shifted Ω)) (gauss_kernel_twist 1 u (gauss_sum_shifted Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (gauss_kernel_twist 1 p (gauss_sum_shifted Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (gauss_kernel_twist 1 u (gauss_sum_shifted Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using theta_function_product (gaussians_is_gaussian p) h₃,
    (gaussians_is_gaussian p).mul_T_ne_zero h h₃ (ne p) (h₂.mul_T_ne_zero h (gaussians_is_gaussian u) ((gaussians_is_gaussian u).mul_T_ne_zero h (gaussians_is_gaussian u) (ne u)
      (ne u)) (ne u))⟩

private theorem theta_lattice_translation (h : valid_kahler_potential Ω) (l)
    (p : phase_space_pair (Fin g)) :
    gauss_kernel_twist 1 (cast_integer_to_real_pair l) (gauss_kernel_twist 1 p (gauss_sum_shifted Ω)) =
    (complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities p (cast_integer_to_real_pair l)) * complex_exponential_factor (l.1 ⬝ᵥ l.2 : ℤ)) • gauss_kernel_twist 1 p
      (gauss_sum_shifted Ω) := by
  have e := gaussian_integral_composition 1 p (cast_integer_to_real_pair l) (gauss_sum_shifted Ω)
  rw [h.theta_shift_sign, translation_smul_compat,
    ← integer_power_neg_one] at e
  rw [mul_smul, e, gaussian_integral_composition, add_comm p, smul_smul, ← is_additive_to_multiplicative,
    bilinear_antisymmetric (cast_integer_to_real_pair l)]
  congr 2
  push_cast
  ring

private theorem theta_span_decomposition (h : valid_kahler_potential Ω) (t : phase_space_pair (Fin g)) :
    gauss_kernel_twist 1 t (gauss_sum_shifted Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    scaled_product_cubic_def (gauss_kernel_twist 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • cast_integer_to_real_pair l) (gauss_sum_shifted Ω))
      (gauss_kernel_twist 1 ((4 : ℝ)⁻¹ • cast_integer_to_real_pair l) (gauss_sum_shifted Ω))) := by
  obtain ⟨gaussians_is_gaussian, ne⟩ := theta_pair_nonvanishing h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using twisted_sum_is_scalar_times_transformed (m := 2) h even_two gaussians_is_gaussian fun l => by
    rw [Nat.cast_ofNat, scaled_product_transform_identity, theta_lattice_translation h,
      theta_lattice_translation h, scaled_product_scalar_linearity, pow_three',
      bilinear_smul_left,
      bilinear_smul_left]
    simp only [← is_additive_to_multiplicative]
    rw [periodic_mod_two (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), complex_exp_zero, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_twisted_cosets_equals_cardinality (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (gauss_kernel_twist 1 (t - scale_lattice_point b)) (hc b)
  rw [translation_smul_compat, gaussian_integral_composition, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (complex_exp_never_zero _)), twisted_sum_over_cosets, translation_sum_compat] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - scale_lattice_point b + cast_integer_to_real_pair (pair_nat_to_int_cast d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • cast_integer_to_real_pair ((2 : ℤ) • pair_nat_to_int_cast d + (-1 : ℤ) • pair_nat_to_int_cast b)) := by
    rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities,
      canonical_rep_formula]
    push_cast
    module
  rw [twisted_translation_def, translation_smul_compat, translation_smul_compat,
    gaussian_integral_composition, w, scaled_product_transform_identity, gaussian_integral_composition,
    gaussian_integral_composition, scaled_product_scalar_linearity]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • pair_nat_to_int_cast d + (-1 : ℤ) • pair_nat_to_int_cast b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aeval_eq_eval_matrix_quadratic_forms (Q : MvPolynomial (Fin m) ℂ) (x : phase_space_pair (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem abelian_data.theta_system.theta_homogeneous_submodule_membership (s : X.theta_system ψ) (j : ℕ)
    {t : phase_space_pair (Fin g)}
    (ht : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => gauss_kernel_twist 1 t (gauss_sum_shifted X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.linear_dependence_from_kernel ht
    have : (fun x => gauss_kernel_twist 1 t (gauss_sum_shifted X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (theta_span_decomposition X.symmetric_implies t)
    rintro _ ⟨l, rfl⟩
    have dual : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • cast_integer_to_real_pair l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [bilinear_smul_left, bilinear_smul_left, bilinear_smul_left,
        bilinear_on_lattice_components]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • cast_integer_to_real_pair l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [scaled_product_cubic_def, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem abelian_data.theta_system.theta_is_homogeneous_polynomial (s : X.theta_system ψ) (j : ℕ) {F : phase_space_pair (Fin g) →
    ℂ} (gaussians_is_gaussian : oscillatory_integrand_class X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → gauss_kernel_twist 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : phase_space_pair (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, sym_implies, -, hY⟩ := X.exists_scaled_action_preserving_map (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := span_membership_property_holds _ _ _ _ Y F ⟨sym_implies ▸ gaussians_is_gaussian, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold abelian_data.torsion_theta_value
      split_ifs with d
      · rw [sym_implies]
        refine s.theta_homogeneous_submodule_membership j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, bilinear_smul_left, bilinear_smul_right]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aeval_eq_eval_matrix_quadratic_forms]; exact (congrFun e x).symm⟩

theorem abelian_data.theta_system.coordinate_polynomials_exist (s : X.theta_system ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.theta_is_homogeneous_polynomial 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : covering_data_structure_matrix_quadratic_forms g q m C Γ} {Y' : covering_data_structure_matrix_quadratic_forms g q m' C' Γ}

private theorem theta_16_lattice_invariance {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : valid_kahler_potential Ω)
    (β : pair_of_fin_functions (Fin g) 2) (l) :
    gauss_kernel_twist 1 (16 • cast_integer_to_real_pair l) (gauss_kernel_twist 1 (scale_lattice_point β)
      (gauss_sum_shifted Ω)) = gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω) := by
  funext x
  obtain ⟨w, hw⟩ := canonical_rep_times_m_is_embedding β
  have e : 16 • cast_integer_to_real_pair l = cast_integer_to_real_pair ((16 : ℤ) • l) := by
    rw [lattice_map_smul_gaussian_sum_identities, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [gauss_kernel_twist, e, theta_shift_lattice_formula sym_implies, ← integer_power_neg_one,
    ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← mul_assoc, ← is_additive_to_multiplicative, ← bilinear_smul_left,
    show (2 : ℝ) • scale_lattice_point β = cast_integer_to_real_pair w from hw,
      bilinear_on_lattice_components]
  refine (congrArg (· * _)
    ((periodic_mod_two (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    complex_exp_zero)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem covering_data_structure_matrix_quadratic_forms.linear_map_compatibility_structure.theta_cover_construction {U W : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)}
    (h : Y.linear_map_compatibility_structure Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (sym_implies : valid_kahler_potential Ω) (linear : ∀ a,
      shifted_momentum Ω (W a) = T *ᵥ shifted_momentum Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = cast_integer_to_real_pair l) {j : ℕ}
    (form : ∀ a b, symplectic_form_gaussian_sum_identities (U a) (U b) + symplectic_form_gaussian_sum_identities (W a) (W b) = 4 ^ j * symplectic_form_gaussian_sum_identities
      a b) :
    ∃ G, Y.homogeneous_polynomial_relation Y' (4 ^ j) (Y.unit_graph_submodule Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 sym_implies even_two two_ne_zero 0)
  rw [equals_matrix_quadratic_forms sym_implies] at hβ
  replace hβ : gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have root_string_dot_product_identity (a b) :
    symplectic_form_gaussian_sum_identities (r • U a) (r • U b) + symplectic_form_gaussian_sum_identities (r • W a)
    (r • W b) = symplectic_form_gaussian_sum_identities a b := by
    simp only [bilinear_smul_left, bilinear_smul_right, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : phase_space_pair (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.span_implies_invariant.theta_is_homogeneous_polynomial j (F := fun x =>
      Y'.ψ i (r • U x) * gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have gaussians_is_gaussian := oscillatory_integrand_class.finset_prod_x (k := 1) Y.cover.symmetric_implies (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.symmetric_implies, sym_implies⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.span_implies_invariant.isTheta i).1,
          sym_implies.theta_analytic_one.gauss_kernel_twist sym_implies _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [bilinear_form_smul_gaussian_sum_identities, linear', smul_mulVec],
          fun a => by simp [bilinear_form_smul_gaussian_sum_identities, linear, smul_mulVec]⟩)
        fun a b => by simpa using root_string_dot_product_identity a b
      simpa using gaussians_is_gaussian
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.span_implies_invariant.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (theta_16_lattice_invariance sym_implies β l') (r • W x)
      rw [← p, ← p', gauss_kernel_twist, gaussian_sum_identities.gauss_kernel_twist.eq_1 1 (16 • U l),
        gaussian_sum_identities.gauss_kernel_twist.eq_1 1 (16 • cast_integer_to_real_pair l'), ← root_string_dot_product_identity, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, is_additive_to_multiplicative]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.psi_eval_dense_set_cover_map a) (Q i) = gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω)
    (W (16 • a)) * Y'.psi_eval_dense_set_cover_map (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.coordinate_nonzero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := cover_map_equality_characterization.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := cover_map_equality_characterization.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.psi_eval_dense_set_cover_map a = fun i => c * Y.psi_eval_dense_set_cover_map b i from funext hc,
      homogeneous_eval_scaling_matrix_quadratic_forms_3 (hQ i),
      value', hc']
    ring

end matrix_quadratic_forms

end
