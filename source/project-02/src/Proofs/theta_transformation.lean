import Proofs.periodic_torus_embedding
import Proofs.integer_lattice_symplectic

open multivariate_polynomial_homogeneous.analytic_divisibility_contour
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : phase_space_pair n → ℂ}

noncomputable def oscillatory_integral (k : ℝ) (F : phase_space_pair n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in unit_half_open_box 0,
    complex_exponential_factor (-(k * (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x) + 2 * (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x))) *
    F (a, x)

structure theta_transformation_props (k : ℝ) (F : phase_space_pair n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + int_to_real_embedding_gaussian_sum_identities m) = complex_exponential_factor (k * (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ int_to_complex_embedding_gaussian_sum_identities m)) * F (a, x)
  p₂ : ∀ x m, F (int_to_real_embedding_gaussian_sum_identities m, x) = complex_exponential_factor (-(k * (int_to_complex_embedding_gaussian_sum_identities m ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x))) * F (0, x)

omit [DecidableEq n] in
theorem dot_product_complex_cast (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ embed_real_to_complex_gaussian_sum_identities b := by simp [dotProduct, embed_real_to_complex_gaussian_sum_identities]

omit [DecidableEq n] in
theorem theta_transform_from_e {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, gauss_kernel_twist k (cast_integer_to_real_pair l) F = (-1 : ℂ) ^ e l • F) : theta_transformation_props k F := by
  have l1 (m : n → ℤ) : cast_integer_to_real_pair (0, m) = (0, int_to_real_embedding_gaussian_sum_identities m) := by
    ext i <;> simp [cast_integer_to_real_pair, int_to_real_embedding_gaussian_sum_identities]
  have q_times_H1_times_exp_le_H1_pi (m : n → ℤ) : cast_integer_to_real_pair (m, 0) = (int_to_real_embedding_gaussian_sum_identities m, 0) := by
    ext i <;> simp [cast_integer_to_real_pair, int_to_real_embedding_gaussian_sum_identities]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, gauss_kernel_twist, l1, symplectic_form_gaussian_sum_identities] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, dot_product_complex_cast, torus_map_int_to_real,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← is_additive_to_multiplicative, dotProduct_comm]
    simp [complex_exp_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, gauss_kernel_twist, q_times_H1_times_exp_le_H1_pi, symplectic_form_gaussian_sum_identities] at this
    simp only [zero_dotProduct, sub_zero, dot_product_complex_cast, torus_map_int_to_real,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← is_additive_to_multiplicative]
    simp [complex_exp_zero]

theorem theta_shift_decomposition_gaussian_sum_identities (h : valid_kahler_potential Ω) (hF : oscillatory_integrand_class Ω k F)
    (hi : theta_transformation_props k F) (a : n → ℝ) (l : n → ℤ) :
    oscillatory_integral k F a l = complex_exponential_factor (k * (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities a) + 2 *
      (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities a)) * oscillatory_integral k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have p (z : n → ℂ) (m : n → ℤ) : f (z + int_to_complex_embedding_gaussian_sum_identities m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, shifted_momentum, torus_map_additive, torus_map_int_to_real, ← add_assoc] at this
    rw [dotProduct_add _ _ (int_to_complex_embedding_gaussian_sum_identities m), mul_add, is_additive_to_multiplicative, mul_comm (complex_exponential_factor _),
      mul_assoc] at this
    simpa only [hP, shifted_momentum] using mul_left_cancel₀ (complex_exponential_factor_never_zero _)
      (mul_left_cancel₀ (complex_exponential_factor_never_zero _) this)
  have c := integral_periodic_shift_invariant (h := fun z =>
    complex_exponential_factor (-(2 * (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ z))) * f z)
    (differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ (Differentiable.differentiableOn (by
      refine (complex_exp_differentiable_gaussian_sum_identities.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, is_additive_to_multiplicative, ← mul_neg _ (_ ⬝ᵥ int_to_complex_embedding_gaussian_sum_identities m),
        ← dotProduct_neg, show -int_to_complex_embedding_gaussian_sum_identities m = int_to_complex_embedding_gaussian_sum_identities (-m) from funext fun i => by
          simp [int_to_complex_embedding_gaussian_sum_identities], dot_product_even, mul_one])
    (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities a)
  simp only [oscillatory_integral, e, shifted_momentum, torus_map_zero, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, complex_exp_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
  simp only [dotProduct_add]
  ring_nf

theorem theta_vanishing_implies_zero {k : ℕ} (hk : k ≠ 0) (h : valid_kahler_potential Ω)
    (hF : oscillatory_integrand_class Ω k F) (hi : theta_transformation_props k F)
    (h0 : ∀ r : n → Fin k, oscillatory_integral k F 0 (fun i => r i) = 0) : F = 0 := by
  have drop_first_var_aeval : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : oscillatory_integral k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) drop_first_var_aeval
      have := Int.emod_nonneg (l i) drop_first_var_aeval.ne'
      omega⟩
    have e : int_to_complex_embedding_gaussian_sum_identities l = int_to_complex_embedding_gaussian_sum_identities (fun i => r i) + (k : ℂ) • int_to_complex_embedding_gaussian_sum_identities fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) drop_first_var_aeval.ne'), Int.emod_add_mul_ediv]
      simp only [int_to_complex_embedding_gaussian_sum_identities, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := theta_shift_decomposition_gaussian_sum_identities h hF hi (int_to_real_embedding_gaussian_sum_identities fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, oscillatory_integral, oscillatory_integral]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← is_additive_to_multiplicative, e, torus_map_int_to_real, torus_map_zero]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.gaussian_integral_continuous
  have := uniqueness_fourier_coefficients (g := fun x =>
    complex_exponential_factor (-(k * (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, torus_map_additive, torus_map_int_to_real, dotProduct_add, ← mul_assoc,
      ← is_additive_to_multiplicative, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := theta_shift_decomposition_gaussian_sum_identities h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [oscillatory_integral, ← mul_assoc, ← is_additive_to_multiplicative, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (complex_exponential_factor_never_zero _)

omit [DecidableEq n] in
theorem theta_linear_in_sum {α : Type} [Fintype α] {F : α → phase_space_pair n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      oscillatory_integral k (∑ i, g i • F i) a l = ∑ i, g i * oscillatory_integral k (F i) a l := by
  simp only [oscillatory_integral, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => continuous_integrable_on_fundamental_domain_gaussian_sum_identities (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem theta_transformation_props.growth_bound_finset_sum {α : Type} [Fintype α] {F : α → phase_space_pair n → ℂ} (h : ∀ i,
    theta_transformation_props k (F i)) (g : α → ℂ) :
    theta_transformation_props k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem modular_condition_preserved_under_linear_combination {α : Type} [Fintype α] {F : α → phase_space_pair n → ℂ} (h : ∀ i,
    oscillatory_integrand_class Ω k (F i)) (g : α → ℂ) :
    oscillatory_integrand_class Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (oscillatory_integrand_class Ω k) (fun _ _ => oscillatory_integrand_class.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem theta_one_is_integral (h : valid_kahler_potential Ω) : theta_transformation_props 1 (gauss_sum_shifted Ω) :=
  theta_transform_from_e (fun _ => id) h.theta_shift_sign

theorem theta_one_shift_formula (h : valid_kahler_potential Ω) (a : n → ℝ) :
    oscillatory_integral 1 (gauss_sum_shifted Ω) a 0 = complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities a) := by
  have z : int_to_complex_embedding_gaussian_sum_identities (0 : n → ℤ) = 0 := funext fun i => by simp [int_to_complex_embedding_gaussian_sum_identities]
  have e (l : n → ℤ) (x : n → ℝ) :
    complex_exponential_factor (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ (Ω *ᵥ int_to_complex_embedding_gaussian_sum_identities l + 2 • embed_real_to_complex_gaussian_sum_identities x)) =
      complex_exponential_factor (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ Ω *ᵥ int_to_complex_embedding_gaussian_sum_identities l) * complex_exponential_factor
        (2 * (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x)) := by
    rw [dotProduct_add, is_additive_to_multiplicative, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖complex_exponential_factor (2 * (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x))‖ = 1 := by
    rw [← torus_map_int_to_real, ← dot_product_complex_cast, complex_exponential_factor, norm_exp]
    simp
  have shift_two_2 (l : n → ℤ) : ‖complex_exponential_factor (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ Ω *ᵥ int_to_complex_embedding_gaussian_sum_identities l)‖ =
      Real.exp (-(Real.pi * (int_to_real_embedding_gaussian_sum_identities l ⬝ᵥ Ω.map im *ᵥ int_to_real_embedding_gaussian_sum_identities l))) := by
    rw [complex_exponential_factor, norm_exp]
    simp [int_to_complex_embedding_gaussian_sum_identities, int_to_real_embedding_gaussian_sum_identities, dotProduct, mulVec]
  have h1 : oscillatory_integral 1 (gauss_sum_shifted Ω) 0 0 = 1 := by
    simp only [oscillatory_integral, gauss_sum_shifted, gauss_sum_theta, shifted_momentum, torus_map_zero, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, complex_exp_zero, one_mul]
    change ∫ x in unit_half_open_box 0, ∑' l :
      n → ℤ, complex_exponential_factor (int_to_complex_embedding_gaussian_sum_identities l ⬝ᵥ (Ω *ᵥ int_to_complex_embedding_gaussian_sum_identities l + 2 • embed_real_to_complex_gaussian_sum_identities x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => continuous_integrable_on_fundamental_domain_gaussian_sum_identities (by fun_prop)) (by
      simpa [n1, shift_two_2, measureReal_def, fundamental_domain_volume_one_gaussian_sum_identities] using summable_gaussian_on_lattice h.2)]
    simp only [integral_const_mul, fourier_orthogonality_gaussian_sum_identities]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, complex_exp_zero]
  rw [theta_shift_decomposition_gaussian_sum_identities h h.theta_analytic_one (theta_one_is_integral h),
    h1]
  simp [z]

theorem has_deriv_at_theta_composition {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => complex_exponential_factor (q u)) (Real.pi * I * q' * complex_exponential_factor (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem valid_kahler_potential.theta_nonzero_gaussian_sum_identities (h : valid_kahler_potential Ω) : gauss_sum_shifted Ω ≠ 0 := by
  intro e
  have := theta_one_shift_formula h 0
  rw [e] at this
  exact complex_exponential_factor_never_zero _ (this.symm.trans (by simp [oscillatory_integral]))

theorem valid_kahler_potential.linear_independent_theta_bound (h : valid_kahler_potential Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → phase_space_pair n → ℂ}
    (hF : ∀ i, oscillatory_integrand_class Ω k (F i))
    (hl : ∀ i l, gauss_kernel_twist k (cast_integer_to_real_pair l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have choice_I2_lower_bound := fun i => theta_transform_from_e (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => oscillatory_integral k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (theta_vanishing_implies_zero hk h (modular_condition_preserved_under_linear_combination hF g)
        (theta_transformation_props.growth_bound_finset_sum choice_I2_lower_bound g) fun r => by
        rw [theta_linear_in_sum fun i => (hF i).gaussian_integral_continuous]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem valid_kahler_potential.theta_one_span_characterization (h : valid_kahler_potential Ω) {F : phase_space_pair n →
    ℂ} (hF : oscillatory_integrand_class Ω 1 F)
    (hl : ∀ l, gauss_kernel_twist 1 (cast_integer_to_real_pair l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • gauss_sum_shifted Ω := by
  have h1 : ∀ i : Fin 2, oscillatory_integrand_class Ω 1 (![F, gauss_sum_shifted Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.theta_analytic_one⟩
  have h2 : ∀ i : Fin 2, theta_transformation_props 1 (![F, gauss_sum_shifted Ω] i) :=
    Fin.forall_fin_two.2 ⟨theta_transform_from_e (fun _ => id) hl,
      theta_one_is_integral h⟩
  have := theta_vanishing_implies_zero (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -oscillatory_integral 1 F 0 0] i • ![F, gauss_sum_shifted Ω] i)
    (by rw [Nat.cast_one]; exact modular_condition_preserved_under_linear_combination h1 _) (by
      rw [Nat.cast_one]; exact theta_transformation_props.growth_bound_finset_sum h2 _) fun r => by
      rw [Nat.cast_one, theta_linear_in_sum fun i => (h1 i).gaussian_integral_continuous,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [theta_one_shift_formula h, torus_map_zero, complex_exp_zero]
  exact ⟨oscillatory_integral 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem matrix_entry_deriv_vanishes {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      valid_kahler_potential (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, rational_phase_space_point a → deriv (fun u => gauss_sum_shifted (W u) a) τ = c * gauss_sum_shifted
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    complex_exponential_factor (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * gauss_sum_theta (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have derivation_pair_in_closure : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have and_of_pred : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour o (complex_exp_differentiable_gaussian_sum_identities.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 derivation_pair_in_closure j)))).mul (analytic_on_hermitian_positive_definite o w derivation_pair_in_closure fun z hz => h _ hz.1)
  have e1 : (fun a : phase_space_pair n => fderiv ℂ Φ (τ, embed_real_to_complex_gaussian_sum_identities a.1, embed_real_to_complex_gaussian_sum_identities a.2) (1,
    0)) = fun a => c * gauss_sum_shifted (W τ) a :=
    Continuous.ext_on dense_nonvanishing_set ((continuous_partial_derivative_analytic and_of_pred).comp_continuous
      (f := fun a : phase_space_pair n => (τ, embed_real_to_complex_gaussian_sum_identities a.1, embed_real_to_complex_gaussian_sum_identities a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).theta_analytic_one.gaussian_integral_continuous)
      fun a ha => (has_deriv_at_analytic_slice and_of_pred hτ (embed_real_to_complex_gaussian_sum_identities a.1,
        embed_real_to_complex_gaussian_sum_identities a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ D *ᵥ embed_real_to_complex_gaussian_sum_identities a) = c := by
    have d1 := differentiate_integral_analytic_gaussian_sum_identities hU and_of_pred (p := fun x => (embed_real_to_complex_gaussian_sum_identities a, embed_real_to_complex_gaussian_sum_identities x))
      (by fun_prop)
      (w := fun x =>
        complex_exponential_factor (-((1 : ℝ) * (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x) + 2 *
          (int_to_complex_embedding_gaussian_sum_identities 0 ⬝ᵥ embed_real_to_complex_gaussian_sum_identities x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ W u *ᵥ embed_real_to_complex_gaussian_sum_identities a)
      (embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ D *ᵥ embed_real_to_complex_gaussian_sum_identities a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_at_theta_composition d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => theta_one_shift_formula (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * oscillatory_integral 1 (gauss_sum_shifted (W τ)) a 0 = _ at d3
    rw [theta_one_shift_formula (h τ hτ)] at d3
    exact (mul_right_cancel₀ (complex_exponential_factor_never_zero _) d3).symm
  have c0 : c = 0 := by simpa [torus_map_zero] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (symmetric_matrix_vanishes_on_real_vectors s fun a => by simpa [c0] using e2 a) i) j

end multivariate_polynomial_homogeneous.gaussian_sum_identities
