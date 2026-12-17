import Proofs.eval_pairing_quadratic_forms
import Proofs.periodic_invariant_nonvanishing

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (pair_of_rational_vectors (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ τ : Γ} {a a' t t' : pair_of_rational_vectors (Fin g)}

def lattice_rationality_condition (L : AddSubgroup (pair_of_rational_vectors (Fin g))) (q : ℕ) (t : pair_of_rational_vectors (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * alternating_dot_product t l = z

def eigenvalue_eigenspace_submodule (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (pair_of_rational_vectors (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | is_periodic_function_matrix_quadratic_forms Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem is_periodic_function_matrix_quadratic_forms.mul (h : is_periodic_function_matrix_quadratic_forms Ω L q F) (h' : is_periodic_function_matrix_quadratic_forms Ω L q' G) : is_periodic_function_matrix_quadratic_forms Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [alg_ev_map, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier]
    ring

theorem is_periodic_function_matrix_quadratic_forms.eigenvalue_translation_invariance (sym_implies : symmetric_positive_definite_imaginary Ω) (h : is_periodic_function_matrix_quadratic_forms Ω L q F) (ht : lattice_rationality_condition L q t) :
    is_periodic_function_matrix_quadratic_forms Ω L q (alg_ev_map q (replace_form t) F) := by
  refine ⟨h.1.alg_ev_map sym_implies _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [gaussian_shift_composition, gaussian_shift_composition, add_comm, sym_via_eval, sym_via_eval, pairing_antisymm_matrix_quadratic_forms_2 l]
  refine congrArg (· • _) (approximation_hypotheses_valuation_definitions.ex_periodic_mod_two z ?_)
  have : (q : ℂ) * (alternating_dot_product t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 (sym_implies : symmetric_positive_definite_imaginary Ω) {c : ℝ} (h : structure_differentiable_at_zero Ω c F) (z : ∀ a, F (replace_form a) = 0) : F = 0 := by
  exact h.continuous_2.ext_on rational_points_dense_complex_exponential_fundamentals continuous_zero fun x hx => (rational_element_has_preimage_matrix_quadratic_forms hx).elim fun a e => e ▸ z a

theorem theta_nonvanishing_matrix_quadratic_forms_2 (sym_implies : symmetric_positive_definite_imaginary Ω) (r₀ : r ≠ 0) (t : pair_of_rational_vectors (Fin g)) : embed_option_sigma Ω r t ≠ 0 := by
  refine fun e => sym_implies.nonzero_complex_exponential_fundamentals (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - replace_form t))
  rw [embed_option_sigma, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), alg_ev_map, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (complex_exp_ne_zero_complex_exponential_fundamentals _)

theorem growth_bound_scaling {c : ℝ} (h : structure_differentiable_at_zero Ω c F) (s : ℝ) : structure_differentiable_at_zero Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : embed_real_to_complex_complex_exponential_fundamentals (s • v) = (s : ℂ) • embed_real_to_complex_complex_exponential_fundamentals v := funext fun i => by simp [embed_real_to_complex_complex_exponential_fundamentals]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : affine_transform Ω (s • x) = (s : ℂ) • affine_transform Ω x := by simp only [affine_transform, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem operator_scaling_compatibility (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (alg_ev_map (s ^ 2 * c) b fun x => F (s • x)) = fun x => alg_ev_map c (s • b) F (s • x) := by
  funext x
  rw [alg_ev_map, alg_ev_map, smul_add, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry]
  congr 2
  push_cast
  ring

theorem operator_integer_scaling_identity (a : pair_of_rational_vectors (Fin g)) (G : V (Fin g) → ℂ) :
    (alg_ev_map (r ^ 2 : ℕ) (replace_form a) fun x => G ((r : ℝ) • x)) = fun x => alg_ev_map 1 (replace_form (r • a)) G ((r : ℝ) • x) := by
  rw [eval_smul_nat, ← operator_scaling_compatibility, mul_one, Nat.cast_pow]

theorem factor_through_scaling (r₀ : r ≠ 0) (h : structure_differentiable_at_zero Ω (r ^ 2 : ℕ) F) : ∃ G, structure_differentiable_at_zero Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using growth_bound_scaling h (r : ℝ)⁻¹

theorem cancel_scaling_injection (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem operator_theta_evaluation_formula (a t : pair_of_rational_vectors (Fin g)) : alg_ev_map (r ^ 2 : ℕ) (replace_form a) (embed_option_sigma Ω r t) =
    ex (alternating_dot_product t (r • a) : ℚ) • embed_option_sigma Ω r (r • a + t) := by
  refine (operator_integer_scaling_identity a _).trans (funext fun x => ?_)
  simp [gaussian_shift_composition, sym_via_eval, embed_option_sigma, eval_additive_on_positive_definite_manifold]

theorem eigenfunction_is_theta_scalar (sym_implies : symmetric_positive_definite_imaginary Ω) (r₀ : r ≠ 0) (h : structure_differentiable_at_zero Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ →
    alg_ev_map (r ^ 2 : ℕ) (replace_form a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • embed_option_sigma Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := factor_through_scaling r₀ h
  refine (sym_implies.unique_2 hG fun l => cancel_scaling_injection r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, embed_option_sigma, alg_ev_map, eval_zero_matrix_quadratic_forms, sym, ex]
  have := e ((r : ℚ)⁻¹ • pair_to_element_conversion l) ((smul_inv_smul_2 r₀ _).symm ▸ pair_maps_into_lattice l)
  rw [operator_integer_scaling_identity, smul_inv_smul_2 r₀, eval_pair_to_element] at this
  rw [this, ← approximation_hypotheses_valuation_definitions.ex_two_mul_int_eq_one]
  exact congrArg (ex · • _) (by simp [pair_to_element_conversion, dotProduct])

theorem theta_series_scaled_inner_product (sym_implies : symmetric_positive_definite_imaginary Ω) (ha : r • a ∈ integer_lattice_vanishing_ideal_cone_geometry _) (t : pair_of_rational_vectors (Fin g)) : alg_ev_map (r ^ 2 : ℕ) (replace_form a) (embed_option_sigma Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * alternating_dot_product t (r • a) : ℚ) • embed_option_sigma Ω r t := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_pair.1 ha
  have := gaussian_shift_composition 1 (replace_form t) (replace_form (pair_to_element_conversion l)) (gaussian_lattice_product Ω)
  rw [eval_pair_to_element, sym_implies.gaussian_shift_on_base, ← eval_pair_to_element, approximation_hypotheses_valuation_definitions.smul_compat_theta_exponential_symmetry, ← approximation_hypotheses_valuation_definitions.ex_two_mul_int_eq_one, add_comm, ← eval_additive_on_positive_definite_manifold, sym_via_eval, pairing_antisymm_matrix_quadratic_forms_2] at this
  rw [operator_theta_evaluation_formula, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, embed_option_sigma] at e ⊢
  rw [Rat.cast_add, approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, show (((pair_to_element_conversion l).1 ⬝ᵥ (pair_to_element_conversion l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [pair_to_element_conversion, dotProduct], mul_right_comm, e, mul_right_comm, ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier]
  congr 2
  push_cast
  ring

theorem theta_series_even_rank_simplification (sym_implies : symmetric_positive_definite_imaginary Ω) (hr : Even r) (ha : a ∈ integer_lattice_vanishing_ideal_cone_geometry _) (t : pair_of_rational_vectors (Fin g)) :
    alg_ev_map (r ^ 2 : ℕ) (replace_form a) (embed_option_sigma Ω r t) = ex ((2 * (r * alternating_dot_product t a : ℚ) : ℝ) : ℂ) • embed_option_sigma Ω r t := by
  rw [theta_series_scaled_inner_product sym_implies (nsmul_mem ha r), pairing_smul_right_nat]
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_pair.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((pair_to_element_conversion l).1 ⬝ᵥ (pair_to_element_conversion l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [pair_to_element_conversion, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace shimura_data_matrix_quadratic_forms

theorem lattice_function_congruence_even (hr : Even r) (ht : lattice_rationality_condition X.lattice r t) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) (embed_option_sigma X.Ω r t) := by
  have := growth_bound_scaling (X.symm_implies.gaussians_is_gaussian.alg_ev_map X.symm_implies (replace_form t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [theta_series_even_rank_simplification X.symm_implies hr (X.le hl), hz, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) z (by simp)]
  simp [ex]

theorem theta_series_trivial_exponent (r₀ : r ≠ 0) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    alg_ev_map 1 (((r * k : ℕ) : ℝ) • energy_vector l) G = G := cancel_scaling_injection r₀ (by
  rw [← h.2 _ (X.exponent _ (pair_maps_into_lattice l)), operator_integer_scaling_identity, smul_smul, eval_smul_nat, eval_pair_to_element])

theorem kernel_span_coefficient_lift (r₀ : r ≠ 0) (hr : Even r) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F) :
    ∃ c : connected_decomposition_group_action (Fin g) (r * k) → ℂ, (∀ b, ¬ lattice_rationality_condition X.lattice r (scaled_rational_vector_pair b) → c b = 0) ∧
      F = ∑ b, c b • embed_option_sigma X.Ω r (scaled_rational_vector_pair b) ∧ ∀ b, ∃ u : connected_decomposition_group_action (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        embed_option_sigma X.Ω r (scaled_rational_vector_pair b) = ∑ l, ex (u l) • alg_ev_map (r ^ 2 : ℕ) (replace_form (k • scaled_rational_vector_pair l)) F := by
  obtain ⟨G, hG, rfl⟩ := factor_through_scaling r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using approximation_hypotheses_valuation_definitions.theta_projection_eigenvalue X.symm_implies (hr.mul_right k) hG (theta_series_trivial_exponent r₀ h)
  have card : Fintype.card (connected_decomposition_group_action (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : connected_decomposition_group_action (Fin g) (r * k)) : r • k • scaled_rational_vector_pair l = pair_to_element_conversion (approximation_hypotheses_valuation_definitions.up l) := is_injective_matrix_quadratic_forms (by
    rw [smul_smul, eval_smul_nat, eval_inclusion, approximation_hypotheses_valuation_definitions.eq_scaled_up, smul_inv_smul₀ (NeZero.ne _), eval_pair_to_element])
  have part (b) : ∃ u : connected_decomposition_group_action (Fin g) (r * k) → ℚ, c b • embed_option_sigma X.Ω r (scaled_rational_vector_pair b) =
      ∑ l, ex (u l) • alg_ev_map (r ^ 2 : ℕ) (replace_form (k • scaled_rational_vector_pair l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * alternating_dot_product (scaled_rational_vector_pair b) (pair_to_element_conversion (approximation_hypotheses_valuation_definitions.up l)) + ((approximation_hypotheses_valuation_definitions.up l).1 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up l).2 : ℤ), funext fun x =>
      (eval_inclusion b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [approximation_hypotheses_valuation_definitions.P, approximation_hypotheses_valuation_definitions.S, operator_integer_scaling_identity, vector, ← eval_pair_to_element, ← eval_inclusion, sym_via_eval, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, Rat.cast_intCast, approximation_hypotheses_valuation_definitions.ex_two_mul_int_eq_one, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : embed_option_sigma X.Ω r (scaled_rational_vector_pair b) ∈ eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.eigenvalue_translation_invariance X.symm_implies fun y hy => by
        obtain ⟨z, hz⟩ := matrix_quadratic_forms.pairing_is_integer_on_lattice_matrix_quadratic_forms (pair_maps_into_lattice (approximation_hypotheses_valuation_definitions.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, pairing_smul_left_nat r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (smul_left_injective ℂ (theta_nonvanishing_matrix_quadratic_forms_2 X.symm_implies r₀ (scaled_rational_vector_pair b))
      (((theta_series_even_rank_simplification X.symm_implies hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (approximation_hypotheses_valuation_definitions.theta_projection_sum_identity (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embed_option_sigma, eval_inclusion, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem vanishing_from_theta_galois_modular (r₀ : r ≠ 0) (hr : Even r) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (replace_form a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := factor_through_scaling r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := periodic_eigenform_structure.nonvanishing_at_lattice_point (k := 1) ⟨by simpa using hG, by simpa using theta_series_trivial_exponent r₀ h⟩
      X.symm_implies (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • pair_to_element_conversion l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, smul_inv_smul_2 r₀, smul_inv_smul_2 m₀]
      exact X.exponent _ (pair_maps_into_lattice l))
    beta_reduce at this
    rw [← eval_smul_nat, smul_inv_smul_2 r₀, eval_smul_rat, eval_pair_to_element, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end shimura_data_matrix_quadratic_forms

end matrix_quadratic_forms
