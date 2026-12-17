import Proofs.finite_order_height_bounds
import Proofs.polarization_integrality

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h : ℕ}

def matrix_factorization_property_matrix_quadratic_forms (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * extend_matrix_with_unit_column Ω = extend_matrix_with_unit_column W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def integral_matrix_to_real_linear_map (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem integral_matrix_to_real_linear_map_eval (a : phase_space_pair (Fin g)) :
    Sum.elim (integral_matrix_to_real_linear_map Φ a).1 (integral_matrix_to_real_linear_map Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem integral_matrix_preserves_lattice_matrix_quadratic_forms (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', integral_matrix_to_real_linear_map Φ (cast_integer_to_real_pair l) = cast_integer_to_real_pair l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (integral_matrix_to_real_linear_map_eval Φ _) (.inl i)).trans (by simp [cast_integer_to_real_pair, mulVec, dotProduct])
  · exact (congrFun (integral_matrix_to_real_linear_map_eval Φ _) (.inr i)).trans (by simp [cast_integer_to_real_pair, mulVec, dotProduct])

private theorem eigenvalue_conjugate_action {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * extend_matrix_with_unit_column Ω = extend_matrix_with_unit_column W * Φ.map ((↑) : ℤ → ℂ))
    (a : phase_space_pair (Fin g)) : shifted_momentum W (integral_matrix_to_real_linear_map Φ a) = A *ᵥ shifted_momentum Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : phase_space_pair (Fin n)) :
      shifted_momentum X a = extend_matrix_with_unit_column X *ᵥ embed_real_to_complex_gaussian_sum_identities (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, integral_matrix_to_real_linear_map_eval, ← mulVec_mulVec]
  congr 1
  ext i
  simp [embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem bilinear_form_via_symplectic_matrix (a b : phase_space_pair (Fin g)) :
    symplectic_form_gaussian_sum_identities a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [symplectic_form_gaussian_sum_identities, neg_mulVec, sub_eq_neg_add]

private theorem sum_of_pairings_scales_by_k_squared {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : phase_space_pair (Fin g)) :
    ∑ i, symplectic_form_gaussian_sum_identities (integral_matrix_to_real_linear_map (Φ i) a) (integral_matrix_to_real_linear_map (Φ i) b) = k ^ 2 * symplectic_form_gaussian_sum_identities a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [bilinear_form_via_symplectic_matrix, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bilinear_form_via_symplectic_matrix, integral_matrix_to_real_linear_map_eval, integral_matrix_to_real_linear_map_eval, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem matrix_factorization_property_matrix_quadratic_forms.proportional_periods_existence (s : matrix_factorization_property_matrix_quadratic_forms Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (sym_implies : valid_kahler_potential Ω) (hW : valid_kahler_potential W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : pair_of_fin_functions (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      pair_of_fin_functions (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * eval_quadratic_form_on_lattice M Ω b = ∑ d, u d * ∏ i,
        eval_quadratic_form_on_lattice (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 hW even_two two_ne_zero 0)
  rw [equals_matrix_quadratic_forms hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • integral_matrix_to_real_linear_map (Φ i)
  have form (a b) : ∑ i, 1 * symplectic_form_gaussian_sum_identities (T i a) (T i b) = 1 * symplectic_form_gaussian_sum_identities a b := by
    simp only [T, LinearMap.smul_apply, bilinear_smul_left, bilinear_smul_right,
      ← Finset.mul_sum, sum_of_pairings_scales_by_k_squared hΦ]
    field_simp
  have gaussians_is_gaussian := oscillatory_integrand_class.finset_prod_x sym_implies (fun _ => hW) (fun _ =>
    hW.theta_analytic_one.gauss_kernel_twist hW (scale_lattice_point β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, bilinear_form_smul_gaussian_sum_identities, eigenvalue_conjugate_action _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using twisted_sum_is_scalar_times_transformed (m := 2 * k) sym_implies (even_two_mul k) gaussians_is_gaussian fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := canonical_rep_times_m_is_embedding β
    have shift (i) :
      gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted W)
      (T i (x + ((2 * k : ℕ) : ℝ) • cast_integer_to_real_pair l)) =
        complex_exponential_factor (-(1 * symplectic_form_gaussian_sum_identities (T i (((2 * k : ℕ) : ℝ) • cast_integer_to_real_pair l)) (T i x) : ℝ)) *
          gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted W) (T i x) := by
      obtain ⟨l', e⟩ := integral_matrix_preserves_lattice_matrix_quadratic_forms (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • cast_integer_to_real_pair l) = cast_integer_to_real_pair ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, lattice_map_smul_gaussian_sum_identities]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, theta_shift_lattice_formula hW, ← integer_power_neg_one,
        ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← bilinear_smul_left,
        show (2 : ℝ) • scale_lattice_point β = cast_integer_to_real_pair w from hw,
          bilinear_on_lattice_components, one_mul]
      congr 1
      refine periodic_mod_two (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [gauss_kernel_twist, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← complex_exp_sum_eq_prod, ← mul_assoc, ← is_additive_to_multiplicative,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        complex_exp_zero, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (sum_twisted_cosets_equals_cardinality (m := 2 * k) (F := fun a => ∏ i,
      gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : pair_of_fin_functions (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : pair_of_fin_functions (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      gauss_kernel_twist 1 (scale_lattice_point β) (gauss_sum_shifted W)
        (T i (scale_lattice_point b - scale_lattice_point e + cast_integer_to_real_pair (pair_nat_to_int_cast d))) = u *
        eval_quadratic_form_on_lattice (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      integral_matrix_preserves_lattice_matrix_quadratic_forms (Φ i) ((2 * k : ℤ) • pair_nat_to_int_cast b + (-M : ℤ) • pair_nat_to_int_cast e +
      (2 * M * k : ℤ) • pair_nat_to_int_cast d)
    convert linear_dependence_from_kernel hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, lattice_map_additive_gaussian_sum_identities,
      lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities,
      canonical_rep_formula, canonical_rep_formula]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : rational_phase_space_point (scale_lattice_point b - scale_lattice_point e) := by
    simpa [sub_eq_add_neg] using condition_additive (canonical_rep_satisfies_condition b)
      (condition_smul_closed (canonical_rep_satisfies_condition e) (-1))
  refine ⟨_, s, fun d =>
    (integer_combination_finite_order (canonical_rep_satisfies_condition e) rat (-1)).mul
    ((integer_combination_finite_order (canonical_rep_satisfies_condition e)
      (embedding_satisfies_condition (pair_nat_to_int_cast d)) (-2)).mul
      ((rational_element_finite_order ((pair_nat_to_int_cast d).1 ⬝ᵥ (pair_nat_to_int_cast d).2 : ℤ)).mul
      ((integer_combination_finite_order (embedding_satisfies_condition (pair_nat_to_int_cast d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (scale_lattice_point b - scale_lattice_point e)
  simp only [twisted_sum_over_cosets, twisted_translation_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    gaussian_sum_identities.gauss_kernel_twist.eq_1 1 (cast_integer_to_real_pair _),
    gaussian_sum_identities.gauss_kernel_twist.eq_1 1 (scale_lattice_point e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (complex_exponential_factor _), ← is_additive_to_multiplicative, neg_mul, neg_add_cancel, complex_exp_zero,
    one_mul, eval_quadratic_form_on_lattice]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module Height

theorem matrix_function_nonzero {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    eval_quadratic_form_on_lattice M Ω ≠ 0 := fun e => nonzero_matrix_quadratic_forms_3 h hM M₀ 0 (funext fun b => by
  rw [equals_matrix_quadratic_forms h, gauss_kernel_twist, zero_add, show gauss_sum_shifted _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem bounded_log_height_exists :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : height_data_structure_matrix_quadratic_forms g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → valid_kahler_potential W →
      theta_series_is_kappa_times_periodic n W → matrix_factorization_property_matrix_quadratic_forms z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.proportional_periods_existence k₀ hM z.symmetric_implies hW
  obtain ⟨μ, μ₀, hμ⟩ := z.polarization_condition_dual_rational_subgroup
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => matrix_function_nonzero hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [special_value_factorization hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_coefficient_data := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := combined_height_bound_matrix_quadratic_forms (δ := pair_of_fin_functions (Fin h) 2) (ε := pair_of_fin_functions (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • eval_quadratic_form_on_lattice (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_coefficient_data) (matrix_function_nonzero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := quartic_expansion_decomposition hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (pair_of_fin_functions (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end matrix_quadratic_forms

end
