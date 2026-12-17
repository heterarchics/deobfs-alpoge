import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.homogeneous_vanishing_height_3

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms

namespace witness_structure_properties

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} (Z : abelian_cover_data c u k)

def coeff_in_W_of_sum_mem (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem exists_nonzero_form (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.variable_inclusion_map_substitution_polynomial_construction a
  exact ⟨j, hj.ne_zero⟩

theorem ring_aut_form_scaling {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.row_op_closed_property σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (coeff_in_W_of_sum_mem c).tale_point_data (spec_map_of_ring_hom_abelian_variety_classification (σ : ℂ →+* ℂ) ≫ (Z.cover x).additive_spec_hom_left_component) fun i => σ (Z.form i x) :=
    vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map (coeff_in_W_of_sum_mem c) (σ : ℂ →+* ℂ) (Z.variable_inclusion_map_substitution_polynomial_construction x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (coeff_in_W_of_sum_mem c) (Z.variable_inclusion_map_substitution_polynomial_construction x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem proportional_forms_implies_equivalence {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.row_op_closed_property σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) = e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := valuation_ring_structure.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).additive_spec_hom_left_component := rfl
  have h₁ : (coeff_in_W_of_sum_mem c).tale_point_data Q.additive_spec_hom_left_component fun i => σ.1 (Z.form i x) :=
    hQ ▸ vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map (coeff_in_W_of_sum_mem c) (σ.1 : ℂ →+* ℂ) (Z.variable_inclusion_map_substitution_polynomial_construction x)
  have h₂ : (coeff_in_W_of_sum_mem c).tale_point_data Q.additive_spec_hom_left_component (Z.form · x') :=
    (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (coeff_in_W_of_sum_mem c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext (coeff_in_W_of_sum_mem c) h₂ (Z.variable_inclusion_map_substitution_polynomial_construction x')
  show (Z.cover x').additive_spec_hom_left_component = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem ex_mul_four (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem additive_product {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : structure_differentiable_at_zero Ω d F) (hG : structure_differentiable_at_zero Ω d' G) :
    structure_differentiable_at_zero Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem gauss_sum_negation_invariant {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : structure_differentiable_at_zero Ω d F) :
    structure_differentiable_at_zero Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : cast_to_complex (-x) = -cast_to_complex x := funext fun i => by simp [cast_to_complex]
  have hp (a : V (Fin g)) : affine_transform Ω (-a) = -affine_transform Ω a := by simp [affine_transform, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem unnamed_analytic_frame_proportionality_and_wronskian (i : Fin 4 → Fin m) : structure_differentiable_at_zero Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.quartic_form_product i) := by
  have h := additive_product (additive_product (Z.complex_analytic_subalgebra_discriminant_fiber_algebra (i 0)) (gauss_sum_negation_invariant (Z.complex_analytic_subalgebra_discriminant_fiber_algebra (i 1))))
    (additive_product (Z.complex_analytic_subalgebra_discriminant_fiber_algebra (i 2)) (gauss_sum_negation_invariant (Z.complex_analytic_subalgebra_discriminant_fiber_algebra (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem sq_is_identity_on_covered {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    sqrt_eight_lambda_eta ((2 ^ 2 : ℕ) : ℝ) b (Z.quartic_form_product i) = Z.quartic_form_product i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [sqrt_eight_lambda_eta] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [sqrt_eight_lambda_eta, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := exists_nonzero_form Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [sqrt_eight_lambda_eta, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [sqrt_eight_lambda_eta, abelian_cover_data.quartic_form_product]
  rw [ex_mul_four]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem holds_for_sq {X : shimura_data_matrix_quadratic_forms g k (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} (hX : Z.quotient_structure_theta_galois_modular_2 X) (i : Fin 4 → Fin m) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (2 ^ 2) (Z.quartic_form_product i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast unnamed_analytic_frame_proportionality_and_wronskian Z i, fun l hl => ?_⟩
  have : replace_form l ∈ X.lattice_from_period_matrix_abelian_variety_classification := (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast sq_is_identity_on_covered Z ((hX.periods _).1 this) i

theorem nonzero_exists (a : V (Fin g)) : ∃ i, Z.quartic_form_product i a ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_nonzero_form Z a
  obtain ⟨j', hj'⟩ := exists_nonzero_form Z (-a)
  exact ⟨![j, j', j, j'], by simp [abelian_cover_data.quartic_form_product, hj, hj']⟩

theorem proportional_factorization_complex {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (infinite_place_coefficient_data : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, sieve_bound⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero infinite_place_coefficient_data (mul_ne_zero (mul_ne_zero hi₀ sieve_bound) (mul_ne_zero hi₀ sieve_bound)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero infinite_place_coefficient_data (mul_ne_zero (mul_ne_zero hi₀ sieve_bound) sieve_bound)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem neg_odd (b : pair_of_rational_vectors (Fin g)) : replace_form (-b) = -replace_form b := by ext <;> simp [replace_form]

theorem action_scales {X : shimura_data_matrix_quadratic_forms g k (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} (hX : Z.quotient_structure_theta_galois_modular_2 X) (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))
    {a a' : pair_of_rational_vectors (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.quartic_form_product i (replace_form a)) = w * Z.quartic_form_product i (replace_form a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [neg_odd, neg_odd] at h₂
  obtain ⟨w, -, hw⟩ := ring_aut_form_scaling Z h₁
  obtain ⟨w', -, hw'⟩ := ring_aut_form_scaling Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [abelian_cover_data.quartic_form_product, map_mul, hw, hw']
  ring

theorem modular_form_even_weight {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) : periodic_eigenform_structure (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : pair_of_rational_vectors (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • lattice_span l = replace_form (2 • k • m) := by
    ext <;> simp [replace_form, lattice_span, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem lift_preserves {X : shimura_data_matrix_quadratic_forms g k (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} (hX : Z.quotient_structure_theta_galois_modular_2 X) (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (Z.quartic_form_product i) (d • Z.quartic_form_product i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (2 ^ 2) F' ∧
      conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (Z.quartic_form_product i) F' :=
    image_decomposition_any_s σ two_ne_zero even_two (holds_for_sq Z hX i)
  choose P' hP' h_comm_result using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.quartic_form_product i' x = P' i' x * Z.quartic_form_product i x := by
    obtain ⟨a', rfl⟩ := torsion_element_lifts_theta_galois_modular_2 hx
    obtain ⟨n, n₀, hn⟩ := X.bounded_element_in_closure a'
    obtain ⟨a, ha, hd⟩ := action_relation_lattice_preservation (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [row_op_closed_property] using shimura_data_matrix_quadratic_forms.row_op_closed_property.val_aeval_dvd (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := action_scales Z hX σ act
    rw [← equivariance_from_automorphic (hP' i) (h_comm_result i) n₀ (hd n hn) ha, ← equivariance_from_automorphic (hP' i') (h_comm_result i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := periodic_eigenform_structure.proportional_evaluation_maps X.symm_implies (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => modular_form_even_weight (holds_for_sq Z hX i)) (fun i => modular_form_even_weight (hP' i)) (nonzero_exists Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := nonzero_exists Z 0
    have z := zero_set_equiv_under_action_theta_series_lattice_action_2 (hP' i) (h_comm_result i) (a := 0) (a' := 0) (by simp)
    rw [eval_zero_element, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := h_comm_result i
    rwa [hd, Pi.smul_apply] at this

theorem implies_analytic_frame_proportionality_and_wronskian_3 {X : shimura_data_matrix_quadratic_forms g k (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} (hX : Z.quotient_structure_theta_galois_modular_2 X) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)}
    {a a' : V (Fin g)} (h : X.equivariant_ratio_condition σ a a') : Z.row_op_closed_property σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := lift_preserves Z hX σ
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.quartic_form_product i a) = κ * d * Z.quartic_form_product i a' := by
    rw [hκ _ _ (holds_for_sq Z hX i)
      ((eigenvalue_eigenspace_submodule X.Ω X.lattice (2 ^ 2)).smul_mem d (holds_for_sq Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := proportional_factorization_complex (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero infinite_place_coefficient_data d₀) (exists_nonzero_form Z a')
    (exists_nonzero_form Z (-a')) fun i j i' j' => by
      simpa [abelian_cover_data.quartic_form_product, map_mul] using e₁ ![i, j, i', j']
  exact proportional_forms_implies_equivalence Z w₀ hw

end witness_structure_properties

open witness_structure_properties in
theorem main_theorem_implication_height_approximation_main : has_finite_rank_span_condition → action_total_on_pairs → lattice_action_equivariance → witness_structure_properties := by
  intro _ hex h_product_bound_5 K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, holds_for_sq Z hX, ⊤, by simp, fun σ _ => lift_preserves Z hX σ⟩,
    nonzero_exists Z, fun σ a a' => ⟨implies_analytic_frame_proportionality_and_wronskian_3 Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((h_product_bound_5 _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact valuation_ring_structure.ext (h.trans (implies_analytic_frame_proportionality_and_wronskian_3 Z hX h'').symm)

end matrix_quadratic_forms_2.height_approximation_main
