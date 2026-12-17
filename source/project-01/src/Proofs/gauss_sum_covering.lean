import Proofs.lattice_shift_level_scaling
import Proofs.gauss_sum_bilinear_form
import Proofs.periodic_poly_vanishing
import Proofs.closed_cone_continuity
import Proofs.theta_function_smoothness
import Proofs.modular_form_existence

namespace matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec CategoryTheory

open private additive_product from Proofs.theta_function_smoothness

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}

private theorem gauss_sum_negation_invariant {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : structure_differentiable_at_zero Ω r F) :
    structure_differentiable_at_zero Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : cast_to_complex (-x) = -cast_to_complex x := funext fun i => by simp [cast_to_complex]
  have hp : affine_transform Ω (-a) = -affine_transform Ω a := by simp [affine_transform, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem gauss_sum_constant_one {Ω : Matrix (Fin g) (Fin g) ℂ} : structure_differentiable_at_zero Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem gauss_sum_power_rule {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : structure_differentiable_at_zero Ω r F) (n : ℕ) :
    structure_differentiable_at_zero Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using gauss_sum_constant_one
  | succ n ih =>
    convert additive_product ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem gauss_sum_of_z_component (Z : abelian_cover_data c u k) (i : message_space_type g m) : structure_differentiable_at_zero Z.Ω 256 fun a => encoding_function Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.complex_analytic_subalgebra_discriminant_fiber_algebra j
    have h2 (j : Fin m) := gauss_sum_negation_invariant (Z.complex_analytic_subalgebra_discriminant_fiber_algebra j)
    have hp (i : Fin 4 → Fin m) : structure_differentiable_at_zero Z.Ω 4 fun a => Z.quartic_form_product i a := by
      have := additive_product (additive_product (h1 (i 0)) (h2 (i 1))) (additive_product (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := additive_product (hp p) (gauss_sum_power_rule (hp q) 63)
    norm_num at this
    exact this
  · exact level_4_to_256 Z.symm_implies b

theorem z_component_cover_translation (Z : abelian_cover_data c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    encoding_function Z (a + l) = ex (256 * sym a l) • encoding_function Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [encoding_function, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, multi_form_translation_formula Z hl, mul_pow, ← complex_exp_mul_nat]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (lattice_span l') : ℂ)) = 252 * sym a (lattice_span l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (lattice_span l') = 4 * sym a (lattice_span l') + 252 * sym a (lattice_span l') by ring, complex_exp_add_complex_exponential_fundamentals]
    ring
  · exact congrFun (scaling_by_four_lattice_shift Z.symm_implies a l') b

theorem z_component_nonvanishing (Z : abelian_cover_data c u k) (a : V (Fin g)) : ∃ p, encoding_function Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := multi_form_nonvanishing Z a
  exact ⟨(i, i), by simpa [encoding_function] using hi⟩

theorem cover_eq_of_scalar_periodic (Z : abelian_cover_data c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, encoding_function Z a (.inl p) = μ * encoding_function Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := multi_form_nonvanishing Z b
  have a_sq_le_j : Z.quartic_form_product J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := multi_form_nonvanishing Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [encoding_function, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left left_kernel_of_one_minus_eps)) left_kernel_of_one_minus_eps
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine cover_equal_if_multi_forms_proportional Z (μ := μ * Z.quartic_form_product J b ^ 63 / Z.quartic_form_product J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [encoding_function, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem ring_aut_periodic_scalar (Z : abelian_cover_data c u k) {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))}
    (mor : ∀ σ P, (φ σ P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, generic_point_structure.J.galois_orbit_integer_forms.projection_fixes_span hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (encoding_function Z a (.inl p)) = μ * encoding_function Z a' (.inl p) := by
  have existence_of_bilinear_forms {x x'} (h : φ ⟨σ, generic_point_structure.J.galois_orbit_integer_forms.projection_fixes_span hσ⟩ (Z.cover x) = Z.cover x') : Z.row_op_closed_property σ x x' :=
    (congrArg valuation_ring_structure.additive_spec_hom_left_component h).symm.trans (mor _ _)
  have hn : φ ⟨σ, generic_point_structure.J.galois_orbit_integer_forms.projection_fixes_span hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := ring_aut_form_scaling Z (existence_of_bilinear_forms h)
  obtain ⟨κ', scaling_factor, hκ'⟩ := ring_aut_form_scaling Z (existence_of_bilinear_forms hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero infinite_place_coefficient_data scaling_factor), fun p => ?_⟩
  simp only [encoding_function, Sum.elim_inl, abelian_cover_data.quartic_form_product, map_mul, map_pow, hκ, hκ']
  ring

theorem finsupp_agree_on_finset (Z : abelian_cover_data c u k)
    {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))} (ga : generic_point_structure.J.galois_module_structure_galois_lattice_decomposition Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, generic_point_structure.J.galois_orbit_integer_forms.projection_fixes_span hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (to_int_finsupp 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) := ⟨σ, generic_point_structure.J.galois_orbit_integer_forms.projection_fixes_span hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (generic_point_structure.J.galois_orbit_integer_forms.orbit_surjectivity_galois_orbit_integer_forms ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => ring_aut_periodic_scalar Z mor hσ (ha₀ a')
  let J : V (Fin g) → message_space_type g m → ℂ := fun a' i => (μ a')⁻¹ * σ (encoding_function Z (a₀ a') i)
  have h_val_eq_3 (a' p) : J a' (.inl p) = encoding_function Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (encoding_function Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact generic_point_structure.J.galois_orbit_integer_forms.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (complex_exp_ne_zero_complex_exponential_fundamentals _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (z_component_cover_translation Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have j_shift_cover (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (encoding_function Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := z_component_nonvanishing Z a'
    have e₂ := e₁ (.inl p)
    rw [h_val_eq_3, h_val_eq_3, congrFun (z_component_cover_translation Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (message_space_type g m → ℂ) := ⋂ (P : MvPolynomial (message_space_type g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • encoding_function Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : message_space_type g m → ℂ) (P : MvPolynomial (message_space_type g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have kernel_in_ideal (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * encoding_function Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro ratio_le_sum_cross
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := periodic_multivariate_polynomial_vanishing Z (fun l hl a => z_component_cover_translation Z hl a) (gauss_sum_of_z_component Z)
        (fun a z => (z_component_nonvanishing Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [ratio_le_sum_cross P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * encoding_function Z x i)) = fun i => σ ((d • encoding_function Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => encoding_function Z a' (.inl p)
  let W : V (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (h_val_eq_3 a' p).symm
    · rfl
  have cont : Continuous W := by
    refine closed_cone_continuity closed (fun v ratio_le_sum_cross d => ?_) (continuous_pi fun p => (gauss_sum_of_z_component Z (.inl p)).continuous_2)
      (fun a' => ?_) (fun v ratio_le_sum_cross z => ?_) (fun a' v ratio_le_sum_cross => ?_)
    · obtain ⟨x, d', rfl⟩ := (kernel_in_ideal v).1 ratio_le_sum_cross
      exact (kernel_in_ideal _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, kernel_in_ideal]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (kernel_in_ideal v).1 ratio_le_sum_cross
      obtain ⟨p, hp⟩ := z_component_nonvanishing Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (kernel_in_ideal _).1 ratio_le_sum_cross
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := ring_aut_periodic_scalar Z mor hσ hx'.symm
      have equiv_centers : Z.cover a' = Z.cover x' := cover_eq_of_scalar_periodic Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans equiv_centers.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := z_component_nonvanishing Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, h_val_eq_3] at this
        exact mul_right_cancel₀ hp (by linear_combination this.symm)
      funext b
      have := congrFun hx (.inr b)
      simp only [Sum.elim_inr, map_mul, hν] at this
      rw [this, ← mul_assoc, one, one_mul]
  refine ⟨fun x => W ((4 : ℝ)⁻¹ • x), cont.comp (continuous_const_smul _), fun l hl a => ?_, fun a a' h => ?_⟩
  · have e : (4 : ℝ)⁻¹ • (a + 4 • l) = (4 : ℝ)⁻¹ • a + l := by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have s : (256 : ℂ) * sym ((4 : ℝ)⁻¹ • a) l = 16 * sym a (4 • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left_complex_exponential_fundamentals_3, sym_smul_right_complex_exponential_fundamentals_3]
      push_cast
      ring
    funext b
    simp only [W, e, j_shift_cover l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map
