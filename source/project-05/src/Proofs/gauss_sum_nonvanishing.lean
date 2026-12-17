import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Proofs.bilinear_form_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem nonzero_set_dense_gaussian_sum_identities (h : valid_kahler_potential Ω) {k : ℝ} {F : phase_space_pair n →
    ℂ} (hF : oscillatory_integrand_class Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨f, hf, e⟩ := hF
  have pair_zero_eq_encode_decode_state : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (zero_set_complement_dense hf pair_zero_eq_encode_decode_state).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, complex_exponential_factor_never_zero, hP]

theorem translated_nonzero_open (h : valid_kahler_potential Ω) (a : phase_space_pair n) :
    IsOpen {x | gauss_sum_shifted Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.theta_analytic_one.gaussian_integral_continuous.comp (by fun_prop)) continuous_const

theorem translated_nonzero_dense (h : valid_kahler_potential Ω) (a : phase_space_pair n) :
    Dense {x | gauss_sum_shifted Ω (a + x) ≠ 0} :=
  (nonzero_set_dense_gaussian_sum_identities h h.theta_analytic_one
    h.theta_nonzero_gaussian_sum_identities).preimage (Homeomorph.addLeft a).isOpenMap

theorem valid_kahler_potential.even_degree_nonvanishing (h : valid_kahler_potential Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : phase_space_pair n) : gauss_sum_eval_scaled m Ω a ≠ 0 := by
  intro boolean_component_weight
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, primrec_snd_unpair⟩ :=
    ((translated_nonzero_dense h y).inter_of_isOpen_left (translated_nonzero_dense h (-y))
    (translated_nonzero_open h y)).nonempty
  obtain ⟨e, he⟩ := theta_product_expansion_even h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [boolean_component_weight, ← hy] at this
  have witt_vector_generator_root_height_bounds_3_2 : gauss_sum_shifted Ω (y + -u) ≠ 0 := by
    rw [← theta_neg_eq, show -(y + -u) = -y + u by abel]
    exact primrec_snd_unpair
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) witt_vector_generator_root_height_bounds_3_2) witt_vector_generator_root_height_bounds_3_2 this.symm

omit [Fintype n] in
theorem lattice_map_first_basis_is_id (i : n) :
    cast_integer_to_real_pair (Pi.single i 1, 0) = ((Pi.single i 1, 0) : phase_space_pair n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [cast_integer_to_real_pair]
    · simp [cast_integer_to_real_pair, e]
  · simp [cast_integer_to_real_pair]

omit [Fintype n] in
theorem lattice_map_second_basis_is_id (i : n) :
    cast_integer_to_real_pair (0, Pi.single i 1) = ((0, Pi.single i 1) : phase_space_pair n) := by
  ext j
  · simp [cast_integer_to_real_pair]
  · by_cases e : j = i
    · subst e; simp [cast_integer_to_real_pair]
    · simp [cast_integer_to_real_pair, e]

theorem lattice_map_surjective_via_span {N : phase_space_pair n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (cast_integer_to_real_pair l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lattice_map_first_basis_is_id] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lattice_map_second_basis_is_id] using hN (0, Pi.single i 1)

theorem unit_character_norm_one_gaussian_sum_identities (r : ℝ) : ‖complex_exponential_factor r‖ = 1 := by
  rw [complex_exponential_factor, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem unit_character_implies_integer {r : ℝ} (h : complex_exponential_factor ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem theta_shift_lattice_formula (h : valid_kahler_potential Ω) (a w : phase_space_pair n) (l : (n →
    ℤ) × (n → ℤ)) :
    gauss_kernel_twist 1 a (gauss_sum_shifted Ω) (w + cast_integer_to_real_pair l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complex_exponential_factor
      (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) w : ℝ)) *
      complex_exponential_factor ((2 * symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair l) : ℝ) : ℂ) * gauss_kernel_twist 1 a
        (gauss_sum_shifted Ω) w := by
  simp only [gauss_kernel_twist, add_right_comm w (cast_integer_to_real_pair l), theta_shift_transformation_gaussian_sum_identities h]
  have e : complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities a (w + cast_integer_to_real_pair l)) * complex_exponential_factor
    (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) (w + a) : ℝ)) =
      complex_exponential_factor (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) w : ℝ)) * complex_exponential_factor
        ((2 * symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair l) : ℝ) : ℂ) * complex_exponential_factor
        ((1 : ℝ) * symplectic_form_gaussian_sum_identities a w) := by
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 1
    rw [bilinear_form_add_right_gaussian_sum_identities, bilinear_form_add_right_gaussian_sum_identities, bilinear_form_antisymmetric_gaussian_sum_identities_2 (cast_integer_to_real_pair l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * gauss_sum_shifted Ω (w + a)) * e

omit [DecidableEq n] in
theorem theta_product_identity_gaussian_sum_identities (a : phase_space_pair n) {x y z w : phase_space_pair n}
    (hs : x + y + z + w = 0) :
    gauss_kernel_twist 1 a (gauss_sum_shifted Ω) x * gauss_kernel_twist 1 a (gauss_sum_shifted Ω) y * gauss_kernel_twist 1 a
      (gauss_sum_shifted Ω) z * gauss_kernel_twist 1 a (gauss_sum_shifted Ω) w =
      gauss_sum_shifted Ω (a + x) * gauss_sum_shifted Ω (a + y) * gauss_sum_shifted Ω (a + z) * gauss_sum_shifted Ω (a + w) := by
  have e : complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities a x) * complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities a y) * complex_exponential_factor
    ((1 : ℝ) * symplectic_form_gaussian_sum_identities a z) *
      complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← bilinear_form_add_right_gaussian_sum_identities, ← bilinear_form_add_right_gaussian_sum_identities, ← bilinear_form_add_right_gaussian_sum_identities, hs, bilinear_form_zero_right_gaussian_sum_identities]
    simp [complex_exp_zero]
  simp only [gauss_kernel_twist, add_comm _ a]
  linear_combination (gauss_sum_shifted Ω (a + x) * gauss_sum_shifted Ω (a + y) * gauss_sum_shifted Ω (a + z) * gauss_sum_shifted Ω
    (a + w)) * e

theorem valid_kahler_potential.scalar_eq_implies_lattice_shift (h : valid_kahler_potential Ω)
    {a a' : phase_space_pair n} {c : ℂ} (k : gauss_sum_eval_scaled 2 Ω a = c • gauss_sum_eval_scaled 2 Ω a') :
    ∃ l, a = a' + cast_integer_to_real_pair l := by
  classical
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.even_degree_nonvanishing even_two two_ne_zero a (by simpa using k)
  set F := gauss_kernel_twist 1 a (gauss_sum_shifted Ω) with hF
  set G := gauss_kernel_twist 1 a' (gauss_sum_shifted Ω) with hG
  set S : Set (phase_space_pair n) :=
    {x | gauss_sum_shifted Ω (a + x) ≠ 0} ∩ {x | gauss_sum_shifted Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (translated_nonzero_open h a).inter (translated_nonzero_open h a')
  have hd : Dense S :=
    (translated_nonzero_dense h a).inter_of_isOpen_left (translated_nonzero_dense h a')
    (translated_nonzero_open h a)
  have ackermann_13 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_exponential_factor_never_zero _) (by rw [add_comm]; exact hx.1)
  have quaternion_complex_linear_matrix : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_exponential_factor_never_zero _) (by rw [add_comm]; exact hx.2)
  let r : phase_space_pair n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (ackermann_13 x hx) (quaternion_complex_linear_matrix x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    four_term_functional_equation_extension ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := theta_product_expansion_even h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← theta_product_identity_gaussian_sum_identities _ hs] at e1 e2
    have eval_rename_sum_inr_eq_aeval_map : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := quaternion_complex_linear_matrix x hx
    have := quaternion_complex_linear_matrix y hy
    have := quaternion_complex_linear_matrix z hz
    have := quaternion_complex_linear_matrix w hw
    field_simp
    linear_combination eval_rename_sum_inr_eq_aeval_map)
  let X : phase_space_pair n → ℂ := fun x => χ x
  have schwarz_form_and_metric_smoothness : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have shifted_basis_vector : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have almost_complex_lattice_automorphic : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have matrix_modular_reduction_p_adic : X 0 = 1 := by
    have := shifted_basis_vector 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (schwarz_form_and_metric_smoothness 0)
  obtain ⟨f, hf, eval_shifted⟩ := h.theta_analytic_one.gauss_kernel_twist h a
  obtain ⟨g, hg, eg⟩ := h.theta_analytic_one.gauss_kernel_twist h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have g_at_base : g (P w) ≠ 0 := by
      have := quaternion_complex_linear_matrix w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv g_at_base)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [almost_complex_lattice_automorphic _ hz, hF, hG, eval_shifted, eg, mul_div_mul_left _ _ (complex_exponential_factor_never_zero _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← shifted_basis_vector, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have continuous_x : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have doubly_stoch_matrix_field : ∀ l,
    X (cast_integer_to_real_pair l) = complex_exponential_factor ((2 * symplectic_form_gaussian_sum_identities (a - a') (cast_integer_to_real_pair l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, primrec_snd_unpair⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (cast_integer_to_real_pair l)).isOpenMap) ho).nonempty
    have e1 := almost_complex_lattice_automorphic _ primrec_snd_unpair
    simp only [Homeomorph.coe_addRight] at e1
    rw [shifted_basis_vector, almost_complex_lattice_automorphic _ u1, hF, hG, theta_shift_lattice_formula h, theta_shift_lattice_formula h,
      ← hF, ← hG] at e1
    have e2 : complex_exponential_factor ((2 * symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair l) : ℝ) : ℂ) =
        complex_exponential_factor ((2 * symplectic_form_gaussian_sum_identities (a - a') (cast_integer_to_real_pair l) : ℝ) : ℂ) * complex_exponential_factor
          ((2 * symplectic_form_gaussian_sum_identities a' (cast_integer_to_real_pair l) : ℝ) : ℂ) := by
      rw [← is_additive_to_multiplicative, ← ofReal_add, ← mul_add, ← bilinear_form_add_left_gaussian_sum_identities_2, sub_add_cancel]
    rw [e2] at e1
    have := ackermann_13 u u1
    have := quaternion_complex_linear_matrix u u1
    have := C.ne_zero
    have := complex_exponential_factor_never_zero (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) u : ℝ))
    have := complex_exponential_factor_never_zero ((2 * symplectic_form_gaussian_sum_identities a' (cast_integer_to_real_pair l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : phase_space_pair n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [shifted_basis_vector, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (schwarz_form_and_metric_smoothness x)) (norm_ne_zero_iff.2 (schwarz_form_and_metric_smoothness y))]
  have star_direction_dichotomy : Continuous N := continuous_x.norm.log fun x => norm_ne_zero_iff.2 (schwarz_form_and_metric_smoothness x)
  have valuation_bound_submodule := lattice_map_surjective_via_span (N := (N.toRealLinearMap star_direction_dichotomy : phase_space_pair n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (cast_integer_to_real_pair l)‖ = 0
    rw [doubly_stoch_matrix_field, unit_character_norm_one_gaussian_sum_identities, Real.log_one]
  have C_times_X_plus_n2 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun valuation_bound_submodule x
    rw [← Real.exp_log (norm_pos_iff.2 (schwarz_form_and_metric_smoothness x)), this, Real.exp_zero]
  have st_decompose : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [C_times_X_plus_n2])) (P x) (P 0)
    simpa [matrix_modular_reduction_p_adic] using this
  have I : ∀ l, ∃ k : ℤ, symplectic_form_gaussian_sum_identities (a - a') (cast_integer_to_real_pair l) = k :=
    fun l => unit_character_implies_integer (by rw [← doubly_stoch_matrix_field, st_decompose])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [lattice_map_second_basis_is_id] at this
    simp [symplectic_form_gaussian_sum_identities] at this
    simp only [cast_integer_to_real_pair, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [lattice_map_first_basis_is_id] at this
    simp [symplectic_form_gaussian_sum_identities] at this
    simp only [cast_integer_to_real_pair, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem is_analytic (h : valid_kahler_potential Ω) :
    AnalyticOnNhd ℂ (gauss_sum_theta Ω) Set.univ :=
  analytic_on_hermitian_positive_definite (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem product_of_is_linear_combination (h : valid_kahler_potential Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : pair_of_fin_functions n 2 → ℂ, ∀ z, ∑ i, e i * gauss_sum_full_term 2 Ω z i =
      gauss_sum_theta Ω (z + a) * gauss_sum_theta Ω (z + b) * gauss_sum_theta Ω (z + c) * gauss_sum_theta Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := theta_product_expansion_even h even_two two_ne_zero hs'
  set K := complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ P a + embed_real_to_complex_gaussian_sum_identities b.1 ⬝ᵥ P b + embed_real_to_complex_gaussian_sum_identities c.1 ⬝ᵥ P c +
    embed_real_to_complex_gaussian_sum_identities d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := complex_exponential_factor_never_zero _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.gaussian_expansion, gauss_sum_shifted, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    complex_map_additive] at e1
  have e2 : complex_exponential_factor ((embed_real_to_complex_gaussian_sum_identities x.1 + embed_real_to_complex_gaussian_sum_identities a.1) ⬝ᵥ (P x + P a)) * complex_exponential_factor
    ((embed_real_to_complex_gaussian_sum_identities x.1 + embed_real_to_complex_gaussian_sum_identities b.1) ⬝ᵥ (P x + P b)) *
      complex_exponential_factor ((embed_real_to_complex_gaussian_sum_identities x.1 + embed_real_to_complex_gaussian_sum_identities c.1) ⬝ᵥ (P x + P c)) * complex_exponential_factor
        ((embed_real_to_complex_gaussian_sum_identities x.1 + embed_real_to_complex_gaussian_sum_identities d.1) ⬝ᵥ (P x + P d)) =
      complex_exponential_factor (2 ^ 2 * (embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 1
    have s1 : embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P a + embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P b + embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P c +
      embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ P x + embed_real_to_complex_gaussian_sum_identities b.1 ⬝ᵥ P x + embed_real_to_complex_gaussian_sum_identities c.1 ⬝ᵥ P x +
      embed_real_to_complex_gaussian_sum_identities d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← complex_map_additive,
        ← complex_map_additive,
        ← complex_map_additive, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [embed_real_to_complex_gaussian_sum_identities, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have schwarz_lemma_monotonicity := complex_exponential_factor_never_zero (2 ^ 2 * (embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero schwarz_lemma_monotonicity K0)
  have eval_rename_sum_inr_eq_aeval_map : complex_exponential_factor (2 ^ 2 * (embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * gauss_sum_full_term 2 Ω (P x) i =
      ∑ i, e i * (complex_exponential_factor (2 ^ 2 * (embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P x)) * gauss_sum_full_term 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [eval_rename_sum_inr_eq_aeval_map, e1, ← e2]
  ring

theorem quasi_periodicity_gaussian_sum_identities (h : valid_kahler_potential Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    gauss_sum_theta Ω (z + shifted_momentum Ω (cast_integer_to_real_pair l)) = κ * complex_exponential_factor
      (-2 * (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ z)) * gauss_sum_theta Ω z := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ P
    (cast_integer_to_real_pair l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (complex_exponential_factor_never_zero _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := theta_shift_transformation_gaussian_sum_identities h l x
  generalize cast_integer_to_real_pair l = y at e1 ⊢
  simp only [gauss_sum_shifted, ← hP, map_add, Prod.fst_add, complex_map_additive] at e1
  have s : embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P y = embed_real_to_complex_gaussian_sum_identities y.1 ⬝ᵥ P x - (symplectic_form_gaussian_sum_identities y x : ℝ) := by
    have : embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities y.1 = embed_real_to_complex_gaussian_sum_identities y.1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, embed_real_to_complex_gaussian_sum_identities u ⬝ᵥ embed_real_to_complex_gaussian_sum_identities v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [embed_real_to_complex_gaussian_sum_identities, dotProduct]
    simp only [hP, shifted_momentum, dotProduct_add, this, c1, symplectic_form_gaussian_sum_identities]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : complex_exponential_factor ((embed_real_to_complex_gaussian_sum_identities x.1 + embed_real_to_complex_gaussian_sum_identities y.1) ⬝ᵥ (P x + P y)) * complex_exponential_factor
    (-(embed_real_to_complex_gaussian_sum_identities y.1 ⬝ᵥ P y)) *
      complex_exponential_factor (-2 * (embed_real_to_complex_gaussian_sum_identities y.1 ⬝ᵥ P x)) = complex_exponential_factor (-(symplectic_form_gaussian_sum_identities y x : ℝ)) * complex_exponential_factor
        (embed_real_to_complex_gaussian_sum_identities x.1 ⬝ᵥ P x) := by
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (complex_exponential_factor_never_zero ((embed_real_to_complex_gaussian_sum_identities x.1 + embed_real_to_complex_gaussian_sum_identities y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * gauss_sum_theta Ω (P x)) * e2

omit [DecidableEq n] in
theorem has_deriv_at_complex_shift_gaussian_sum_identities {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem valid_kahler_potential.fderiv_proportionality_implies_zero_direction (h : valid_kahler_potential Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (gauss_sum_full_term 2 Ω) z t = c • gauss_sum_full_term 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have and_of_pred := is_analytic h
  have h_total_degree_4 : Differentiable ℂ (gauss_sum_theta Ω) := differentiableOn_univ.1 and_of_pred.differentiableOn
  have monomial_weight : Differentiable ℂ (gauss_sum_full_term 2 Ω) := differentiableOn_univ.1
    (analytic_on_power_hermitian (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (gauss_sum_theta Ω) w t
  have lifted_derivation : Differentiable ℂ D :=
    (differentiableOn_univ.1 and_of_pred.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have theta_nonvanishing_teichmuller_lift_congruence : gauss_sum_theta Ω ≠ 0 :=
    fun e => h.theta_nonzero_gaussian_sum_identities (funext fun a => by simp [gauss_sum_shifted, e])
  have hd := zero_set_complement_dense h_total_degree_4 theta_nonvanishing_teichmuller_lift_congruence
  have ho : IsOpen {w | gauss_sum_theta Ω w ≠ 0} := isOpen_ne_fun h_total_degree_4.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := four_term_functional_equation_extension ho hd
    (h := fun w => Multiplicative.ofAdd (D w / gauss_sum_theta Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      product_of_is_linear_combination h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((has_deriv_at_complex_shift_gaussian_sum_identities h_total_degree_4 z (x - z) t).fun_mul (has_deriv_at_complex_shift_gaussian_sum_identities h_total_degree_4 z
      (y - z) t)).fun_mul
      (has_deriv_at_complex_shift_gaussian_sum_identities h_total_degree_4 z (u - z) t)).fun_mul (has_deriv_at_complex_shift_gaussian_sum_identities h_total_degree_4 z (w - z) t)
    have q_times_H1_times_exp_le_H1_pi := has_deriv_at_complex_shift_gaussian_sum_identities monomial_weight z 0 t
    simp only [add_zero, k] at q_times_H1_times_exp_le_H1_pi
    have H1_pi_plus_terms_le_exp_T := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 q_times_H1_times_exp_le_H1_pi i).const_mul (e i)
    simp only [he] at H1_pi_plus_terms_le_exp_T
    have cp_log_q_times_H1_pi_le_q_times := l1.unique H1_pi_plus_terms_le_exp_T
    have counting_function_upper_bound_choice_cardinality_bounds : ∑ i, e i * (c • gauss_sum_full_term 2 Ω z) i = c * ∑ i,
      e i * gauss_sum_full_term 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [counting_function_upper_bound_choice_cardinality_bounds, he] at cp_log_q_times_H1_pi_le_q_times
    simp only [zero_smul, add_zero, add_sub_cancel] at cp_log_q_times_H1_pi_le_q_times
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : gauss_sum_theta Ω x ≠ 0 := hx
    have hy' : gauss_sum_theta Ω y ≠ 0 := hy
    have hu' : gauss_sum_theta Ω u ≠ 0 := hu
    have hw' : gauss_sum_theta Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination cp_log_q_times_H1_pi_le_q_times)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have efficient_domain_existence : ∀ w, gauss_sum_theta Ω w ≠ 0 → N w = D w / gauss_sum_theta Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (gauss_sum_theta Ω w)⁻¹ - C.toAdd) w :=
      ((lifted_derivation _).mul ((h_total_degree_4 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [efficient_domain_existence x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have commute_p_n_p_l : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have nilpotent_triple : ∀ l, N (shifted_momentum Ω (cast_integer_to_real_pair l)) = Real.pi * I *
    (-2 * (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, kappa_witness_2, hκ⟩ := quasi_periodicity_gaussian_sum_identities h l
    have l1 := has_deriv_at_complex_shift_gaussian_sum_identities h_total_degree_4 w (shifted_momentum Ω (cast_integer_to_real_pair l)) t
    have q_times_H1_times_exp_le_H1_pi := has_deriv_at_complex_shift_gaussian_sum_identities h_total_degree_4 w 0 t
    simp only [add_zero] at q_times_H1_times_exp_le_H1_pi
    have H1_pi_plus_terms_le_exp_T : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ t)).const_add
        (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have cp_log_q_times_H1_pi_le_q_times := (H1_pi_plus_terms_le_exp_T.cexp.const_mul κ).fun_mul q_times_H1_times_exp_le_H1_pi
    simp only [hκ, complex_exponential_factor] at l1
    have counting_function_upper_bound_choice_cardinality_bounds := l1.unique cp_log_q_times_H1_pi_le_q_times
    simp only [zero_smul, add_zero] at counting_function_upper_bound_choice_cardinality_bounds
    have hw' : gauss_sum_theta Ω w ≠ 0 := hw
    have exists_lift_with_decomposition : gauss_sum_theta Ω (w + shifted_momentum Ω (cast_integer_to_real_pair l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero kappa_witness_2 (complex_exponential_factor_never_zero _)) hw'
    have e1 := efficient_domain_existence _ exists_lift_with_decomposition
    rw [map_add, efficient_domain_existence _ hw', hκ] at e1
    simp only [D, counting_function_upper_bound_choice_cardinality_bounds, complex_exponential_factor] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_zero_smul : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := nilpotent_triple (0, Pi.single i 1)
    have e : shifted_momentum Ω (cast_integer_to_real_pair (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [lattice_map_second_basis_is_id]
      funext j
      by_cases e : j = i
      · subst e; simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]
      · simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, e]
    rw [e, commute_p_n_p_l, lattice_map_second_basis_is_id] at this
    simpa [embed_real_to_complex_gaussian_sum_identities, dotProduct] using this
  funext i
  have := nilpotent_triple (Pi.single i 1, 0)
  rw [commute_p_n_p_l, h_zero_smul, lattice_map_first_basis_is_id] at this
  have e : embed_real_to_complex_gaussian_sum_identities (Pi.single i 1) ⬝ᵥ t = t i := by
    have : embed_real_to_complex_gaussian_sum_identities (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [embed_real_to_complex_gaussian_sum_identities]
      · simp [embed_real_to_complex_gaussian_sum_identities, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end multivariate_polynomial_homogeneous.gaussian_sum_identities
