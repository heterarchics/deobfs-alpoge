import Proofs.complex_exp_symmetry_2
import Proofs.complex_exp_symmetry

namespace ring_automorphism_lifting.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem nonzero_set_dense_complex_exponential_fundamentals (h : symmetric_positive_definite_imaginary Ω) {k : ℝ} {F : V n → ℂ} (hF : structure_differentiable_at_zero Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨f, hf, e⟩ := hF
  have pair_zero_eq_encode_decode_state : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (nonzero_set_dense_for_nonvanishing_holomorphic hf pair_zero_eq_encode_decode_state).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, complex_exp_nonzero, hP]

theorem translated_nonzero_set_open (h : symmetric_positive_definite_imaginary Ω) (a : V n) : IsOpen {x | gaussian_lattice_product Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.gaussians_is_gaussian.continuous_2.comp (by fun_prop)) continuous_const

theorem dense_nonzero_theta_shift (h : symmetric_positive_definite_imaginary Ω) (a : V n) : Dense {x | gaussian_lattice_product Ω (a + x) ≠ 0} :=
  (nonzero_set_dense_complex_exponential_fundamentals h h.gaussians_is_gaussian h.nonzero_complex_exponential_fundamentals).preimage (Homeomorph.addLeft a).isOpenMap

theorem symmetric_positive_definite_imaginary.even_index_theta_nonzero (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : one_point_coords m Ω a ≠ 0 := by
  intro boolean_component_weight
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, primrec_snd_unpair⟩ := ((dense_nonzero_theta_shift h y).inter_of_isOpen_left (dense_nonzero_theta_shift h (-y))
    (translated_nonzero_set_open h y)).nonempty
  obtain ⟨e, he⟩ := four_gaussian_even_decomposition h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [boolean_component_weight, ← hy] at this
  have witt_vector_generator_root_height_bounds_3_2 : gaussian_lattice_product Ω (y + -u) ≠ 0 := by
    rw [← gaussian_even_symmetry, show -(y + -u) = -y + u by abel]
    exact primrec_snd_unpair
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) witt_vector_generator_root_height_bounds_3_2) witt_vector_generator_root_height_bounds_3_2 this.symm

omit [Fintype n] in
theorem embedding_first_component (i : n) : energy_vector (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [energy_vector]
    · simp [energy_vector, e]
  · simp [energy_vector]

omit [Fintype n] in
theorem embedding_second_component (i : n) : energy_vector (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [energy_vector]
  · by_cases e : j = i
    · subst e; simp [energy_vector]
    · simp [energy_vector, e]

theorem linear_form_vanishes_on_embedding {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (energy_vector l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [embedding_first_component] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [embedding_second_component] using hN (0, Pi.single i 1)

theorem ex_norm_one_complex_exponential_fundamentals (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ex_eq_one_implies_integer_complex_exponential_fundamentals {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem theta_quasi_periodicity_complex_exponential_fundamentals (h : symmetric_positive_definite_imaginary Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    alg_ev_map 1 a (gaussian_lattice_product Ω) (w + energy_vector l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (energy_vector l) w : ℝ)) *
      ex ((2 * sym a (energy_vector l) : ℝ) : ℂ) * alg_ev_map 1 a (gaussian_lattice_product Ω) w := by
  simp only [alg_ev_map, add_right_comm w (energy_vector l), gaussian_shift_identity_complex_exponential_fundamentals h]
  have e : ex ((1 : ℝ) * sym a (w + energy_vector l)) * ex (-(sym (energy_vector l) (w + a) : ℝ)) =
      ex (-(sym (energy_vector l) w : ℝ)) * ex ((2 * sym a (energy_vector l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative]
    congr 1
    rw [sym_add_right_complex_exponential_fundamentals_2, sym_add_right_complex_exponential_fundamentals_2, sym_antisymm (energy_vector l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * gaussian_lattice_product Ω (w + a)) * e

omit [DecidableEq n] in
theorem theta_four_point_identity (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    alg_ev_map 1 a (gaussian_lattice_product Ω) x * alg_ev_map 1 a (gaussian_lattice_product Ω) y * alg_ev_map 1 a (gaussian_lattice_product Ω) z * alg_ev_map 1 a (gaussian_lattice_product Ω) w =
      gaussian_lattice_product Ω (a + x) * gaussian_lattice_product Ω (a + y) * gaussian_lattice_product Ω (a + z) * gaussian_lattice_product Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_right_complex_exponential_fundamentals_2, ← sym_add_right_complex_exponential_fundamentals_2, ← sym_add_right_complex_exponential_fundamentals_2, hs, sym_zero_right]
    simp [complex_exp_at_zero]
  simp only [alg_ev_map, add_comm _ a]
  linear_combination (gaussian_lattice_product Ω (a + x) * gaussian_lattice_product Ω (a + y) * gaussian_lattice_product Ω (a + z) * gaussian_lattice_product Ω (a + w)) * e

theorem symmetric_positive_definite_imaginary.theta_level2_proportional_lattice (h : symmetric_positive_definite_imaginary Ω) {a a' : V n} {c : ℂ} (k : one_point_coords 2 Ω a = c • one_point_coords 2 Ω a') :
    ∃ l, a = a' + energy_vector l := by
  classical
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.even_index_theta_nonzero even_two two_ne_zero a (by simpa using k)
  set F := alg_ev_map 1 a (gaussian_lattice_product Ω) with hF
  set G := alg_ev_map 1 a' (gaussian_lattice_product Ω) with hG
  set S : Set (V n) := {x | gaussian_lattice_product Ω (a + x) ≠ 0} ∩ {x | gaussian_lattice_product Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (translated_nonzero_set_open h a).inter (translated_nonzero_set_open h a')
  have hd : Dense S := (dense_nonzero_theta_shift h a).inter_of_isOpen_left (dense_nonzero_theta_shift h a')
    (translated_nonzero_set_open h a)
  have ackermann_13 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_exp_nonzero _) (by rw [add_comm]; exact hx.1)
  have quaternion_complex_linear_matrix : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (complex_exp_nonzero _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (ackermann_13 x hx) (quaternion_complex_linear_matrix x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := fractal_function_is_character_on_dense_open ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := four_gaussian_even_decomposition h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← theta_four_point_identity _ hs] at e1 e2
    have eval_rename_sum_inr_eq_aeval_map : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := quaternion_complex_linear_matrix x hx
    have := quaternion_complex_linear_matrix y hy
    have := quaternion_complex_linear_matrix z hz
    have := quaternion_complex_linear_matrix w hw
    field_simp
    linear_combination eval_rename_sum_inr_eq_aeval_map)
  let X : V n → ℂ := fun x => χ x
  have schwarz_form_and_metric_smoothness : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have shifted_basis_vector : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have almost_complex_lattice_automorphic : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have matrix_modular_reduction_p_adic : X 0 = 1 := by
    have := shifted_basis_vector 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (schwarz_form_and_metric_smoothness 0)
  obtain ⟨f, hf, eval_shifted⟩ := h.gaussians_is_gaussian.alg_ev_map h a
  obtain ⟨g, hg, eg⟩ := h.gaussians_is_gaussian.alg_ev_map h a'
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
    rw [almost_complex_lattice_automorphic _ hz, hF, hG, eval_shifted, eg, mul_div_mul_left _ _ (complex_exp_nonzero _), ← hP, P.apply_symm_apply,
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
  have doubly_stoch_matrix_field : ∀ l, X (energy_vector l) = ex ((2 * sym (a - a') (energy_vector l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, primrec_snd_unpair⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (energy_vector l)).isOpenMap) ho).nonempty
    have e1 := almost_complex_lattice_automorphic _ primrec_snd_unpair
    simp only [Homeomorph.coe_addRight] at e1
    rw [shifted_basis_vector, almost_complex_lattice_automorphic _ u1, hF, hG, theta_quasi_periodicity_complex_exponential_fundamentals h, theta_quasi_periodicity_complex_exponential_fundamentals h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (energy_vector l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (energy_vector l) : ℝ) : ℂ) * ex ((2 * sym a' (energy_vector l) : ℝ) : ℂ) := by
      rw [← complex_exp_additive_to_multiplicative, ← ofReal_add, ← mul_add, ← sym_add_left_complex_exponential_fundamentals_2, sub_add_cancel]
    rw [e2] at e1
    have := ackermann_13 u u1
    have := quaternion_complex_linear_matrix u u1
    have := C.ne_zero
    have := complex_exp_nonzero (-(sym (energy_vector l) u : ℝ))
    have := complex_exp_nonzero ((2 * sym a' (energy_vector l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [shifted_basis_vector, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (schwarz_form_and_metric_smoothness x)) (norm_ne_zero_iff.2 (schwarz_form_and_metric_smoothness y))]
  have star_direction_dichotomy : Continuous N := continuous_x.norm.log fun x => norm_ne_zero_iff.2 (schwarz_form_and_metric_smoothness x)
  have valuation_bound_submodule := linear_form_vanishes_on_embedding (N := (N.toRealLinearMap star_direction_dichotomy : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (energy_vector l)‖ = 0
    rw [doubly_stoch_matrix_field, ex_norm_one_complex_exponential_fundamentals, Real.log_one]
  have C_times_X_plus_n2 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun valuation_bound_submodule x
    rw [← Real.exp_log (norm_pos_iff.2 (schwarz_form_and_metric_smoothness x)), this, Real.exp_zero]
  have st_decompose : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [C_times_X_plus_n2])) (P x) (P 0)
    simpa [matrix_modular_reduction_p_adic] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (energy_vector l) = k := fun l => ex_eq_one_implies_integer_complex_exponential_fundamentals (by rw [← doubly_stoch_matrix_field, st_decompose])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [embedding_second_component] at this
    simp [sym] at this
    simp only [energy_vector, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [embedding_first_component] at this
    simp [sym] at this
    simp only [energy_vector, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem additive_complex_exponential_fundamentals (a b : n → ℝ) : embed_real_to_complex_complex_exponential_fundamentals (a + b) = embed_real_to_complex_complex_exponential_fundamentals a + embed_real_to_complex_complex_exponential_fundamentals b := by
  funext i; simp [embed_real_to_complex_complex_exponential_fundamentals]

theorem analytic (h : symmetric_positive_definite_imaginary Ω) : AnalyticOnNhd ℂ (scaled_width_nnreal Ω) Set.univ :=
  analytic_on_holomorphic_function_solution (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem theta_product_decomposition_complex_exponential_fundamentals (h : symmetric_positive_definite_imaginary Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : connected_decomposition_group_action n 2 → ℂ, ∀ z, ∑ i, e i * discrete_gaussian_lattice 2 Ω z i =
      scaled_width_nnreal Ω (z + a) * scaled_width_nnreal Ω (z + b) * scaled_width_nnreal Ω (z + c) * scaled_width_nnreal Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := four_gaussian_even_decomposition h even_two two_ne_zero hs'
  set K := ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ P a + embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ P b + embed_real_to_complex_complex_exponential_fundamentals c.1 ⬝ᵥ P c + embed_real_to_complex_complex_exponential_fundamentals d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := complex_exp_nonzero _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.gaussian_power_formula, gaussian_lattice_product, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    additive_complex_exponential_fundamentals] at e1
  have e2 : ex ((embed_real_to_complex_complex_exponential_fundamentals x.1 + embed_real_to_complex_complex_exponential_fundamentals a.1) ⬝ᵥ (P x + P a)) * ex ((embed_real_to_complex_complex_exponential_fundamentals x.1 + embed_real_to_complex_complex_exponential_fundamentals b.1) ⬝ᵥ (P x + P b)) *
      ex ((embed_real_to_complex_complex_exponential_fundamentals x.1 + embed_real_to_complex_complex_exponential_fundamentals c.1) ⬝ᵥ (P x + P c)) * ex ((embed_real_to_complex_complex_exponential_fundamentals x.1 + embed_real_to_complex_complex_exponential_fundamentals d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative]
    congr 1
    have s1 : embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P a + embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P b + embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P c + embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ P x + embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ P x + embed_real_to_complex_complex_exponential_fundamentals c.1 ⬝ᵥ P x + embed_real_to_complex_complex_exponential_fundamentals d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← additive_complex_exponential_fundamentals, ← additive_complex_exponential_fundamentals,
        ← additive_complex_exponential_fundamentals, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [embed_real_to_complex_complex_exponential_fundamentals, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have schwarz_lemma_monotonicity := complex_exp_nonzero (2 ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero schwarz_lemma_monotonicity K0)
  have eval_rename_sum_inr_eq_aeval_map : ex (2 ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * discrete_gaussian_lattice 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P x)) * discrete_gaussian_lattice 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [eval_rename_sum_inr_eq_aeval_map, e1, ← e2]
  ring

theorem lattice_shift_phase (h : symmetric_positive_definite_imaginary Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    scaled_width_nnreal Ω (z + affine_transform Ω (energy_vector l)) = κ * ex (-2 * (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ z)) * scaled_width_nnreal Ω z := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ P (energy_vector l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (complex_exp_nonzero _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := gaussian_shift_identity_complex_exponential_fundamentals h l x
  generalize energy_vector l = y at e1 ⊢
  simp only [gaussian_lattice_product, ← hP, map_add, Prod.fst_add, additive_complex_exponential_fundamentals] at e1
  have s : embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P y = embed_real_to_complex_complex_exponential_fundamentals y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals y.1 = embed_real_to_complex_complex_exponential_fundamentals y.1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, embed_real_to_complex_complex_exponential_fundamentals u ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [embed_real_to_complex_complex_exponential_fundamentals, dotProduct]
    simp only [hP, affine_transform, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((embed_real_to_complex_complex_exponential_fundamentals x.1 + embed_real_to_complex_complex_exponential_fundamentals y.1) ⬝ᵥ (P x + P y)) * ex (-(embed_real_to_complex_complex_exponential_fundamentals y.1 ⬝ᵥ P y)) *
      ex (-2 * (embed_real_to_complex_complex_exponential_fundamentals y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (embed_real_to_complex_complex_exponential_fundamentals x.1 ⬝ᵥ P x) := by
    rw [← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (complex_exp_nonzero ((embed_real_to_complex_complex_exponential_fundamentals x.1 + embed_real_to_complex_complex_exponential_fundamentals y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * scaled_width_nnreal Ω (P x)) * e2

omit [DecidableEq n] in
theorem has_deriv_at_complex_shift_complex_exponential_fundamentals {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem symmetric_positive_definite_imaginary.level2_theta_derivative_injective (h : symmetric_positive_definite_imaginary Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (discrete_gaussian_lattice 2 Ω) z t = c • discrete_gaussian_lattice 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have cone_eval_polynomial_analytic := analytic h
  have h_total_degree_4 : Differentiable ℂ (scaled_width_nnreal Ω) := differentiableOn_univ.1 cone_eval_polynomial_analytic.differentiableOn
  have monomial_weight : Differentiable ℂ (discrete_gaussian_lattice 2 Ω) := differentiableOn_univ.1
    (analytic_on_mth_order_derivative (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (scaled_width_nnreal Ω) w t
  have lifted_derivation : Differentiable ℂ D :=
    (differentiableOn_univ.1 cone_eval_polynomial_analytic.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have theta_nonvanishing_teichmuller_lift_congruence : scaled_width_nnreal Ω ≠ 0 := fun e => h.nonzero_complex_exponential_fundamentals (funext fun a => by simp [gaussian_lattice_product, e])
  have hd := nonzero_set_dense_for_nonvanishing_holomorphic h_total_degree_4 theta_nonvanishing_teichmuller_lift_congruence
  have ho : IsOpen {w | scaled_width_nnreal Ω w ≠ 0} := isOpen_ne_fun h_total_degree_4.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := fractal_function_is_character_on_dense_open ho hd
    (h := fun w => Multiplicative.ofAdd (D w / scaled_width_nnreal Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := theta_product_decomposition_complex_exponential_fundamentals h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((has_deriv_at_complex_shift_complex_exponential_fundamentals h_total_degree_4 z (x - z) t).fun_mul (has_deriv_at_complex_shift_complex_exponential_fundamentals h_total_degree_4 z (y - z) t)).fun_mul
      (has_deriv_at_complex_shift_complex_exponential_fundamentals h_total_degree_4 z (u - z) t)).fun_mul (has_deriv_at_complex_shift_complex_exponential_fundamentals h_total_degree_4 z (w - z) t)
    have q_times_H1_times_exp_le_H1_pi := has_deriv_at_complex_shift_complex_exponential_fundamentals monomial_weight z 0 t
    simp only [add_zero, k] at q_times_H1_times_exp_le_H1_pi
    have H1_pi_plus_terms_le_exp_T := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 q_times_H1_times_exp_le_H1_pi i).const_mul (e i)
    simp only [he] at H1_pi_plus_terms_le_exp_T
    have cp_log_q_times_H1_pi_le_q_times := l1.unique H1_pi_plus_terms_le_exp_T
    have counting_function_upper_bound_choice_cardinality_bounds : ∑ i, e i * (c • discrete_gaussian_lattice 2 Ω z) i = c * ∑ i, e i * discrete_gaussian_lattice 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [counting_function_upper_bound_choice_cardinality_bounds, he] at cp_log_q_times_H1_pi_le_q_times
    simp only [zero_smul, add_zero, add_sub_cancel] at cp_log_q_times_H1_pi_le_q_times
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : scaled_width_nnreal Ω x ≠ 0 := hx
    have hy' : scaled_width_nnreal Ω y ≠ 0 := hy
    have hu' : scaled_width_nnreal Ω u ≠ 0 := hu
    have hw' : scaled_width_nnreal Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination cp_log_q_times_H1_pi_le_q_times)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have efficient_domain_existence : ∀ w, scaled_width_nnreal Ω w ≠ 0 → N w = D w / scaled_width_nnreal Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (scaled_width_nnreal Ω w)⁻¹ - C.toAdd) w :=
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
  have nilpotent_triple : ∀ l, N (affine_transform Ω (energy_vector l)) = Real.pi * I * (-2 * (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, kappa_witness_2, hκ⟩ := lattice_shift_phase h l
    have l1 := has_deriv_at_complex_shift_complex_exponential_fundamentals h_total_degree_4 w (affine_transform Ω (energy_vector l)) t
    have q_times_H1_times_exp_le_H1_pi := has_deriv_at_complex_shift_complex_exponential_fundamentals h_total_degree_4 w 0 t
    simp only [add_zero] at q_times_H1_times_exp_le_H1_pi
    have H1_pi_plus_terms_le_exp_T : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ t)).const_add
        (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have cp_log_q_times_H1_pi_le_q_times := (H1_pi_plus_terms_le_exp_T.cexp.const_mul κ).fun_mul q_times_H1_times_exp_le_H1_pi
    simp only [hκ, ex] at l1
    have counting_function_upper_bound_choice_cardinality_bounds := l1.unique cp_log_q_times_H1_pi_le_q_times
    simp only [zero_smul, add_zero] at counting_function_upper_bound_choice_cardinality_bounds
    have hw' : scaled_width_nnreal Ω w ≠ 0 := hw
    have exists_lift_with_decomposition : scaled_width_nnreal Ω (w + affine_transform Ω (energy_vector l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero kappa_witness_2 (complex_exp_nonzero _)) hw'
    have e1 := efficient_domain_existence _ exists_lift_with_decomposition
    rw [map_add, efficient_domain_existence _ hw', hκ] at e1
    simp only [D, counting_function_upper_bound_choice_cardinality_bounds, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have h_zero_smul : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := nilpotent_triple (0, Pi.single i 1)
    have e : affine_transform Ω (energy_vector (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [embedding_second_component]
      funext j
      by_cases e : j = i
      · subst e; simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct]
      · simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct, e]
    rw [e, commute_p_n_p_l, embedding_second_component] at this
    simpa [embed_real_to_complex_complex_exponential_fundamentals, dotProduct] using this
  funext i
  have := nilpotent_triple (Pi.single i 1, 0)
  rw [commute_p_n_p_l, h_zero_smul, embedding_first_component] at this
  have e : embed_real_to_complex_complex_exponential_fundamentals (Pi.single i 1) ⬝ᵥ t = t i := by
    have : embed_real_to_complex_complex_exponential_fundamentals (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [embed_real_to_complex_complex_exponential_fundamentals]
      · simp [embed_real_to_complex_complex_exponential_fundamentals, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ring_automorphism_lifting.K
