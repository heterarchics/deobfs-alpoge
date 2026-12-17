import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.homogeneous_vanishing_analytic
import Proofs.polynomial_vanishing_density
import Proofs.lattice_norm_geometry

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms MvPolynomial
open scoped Pointwise

namespace periodic_function_vanishing

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (pair_of_rational_vectors (Fin g))} {q : ℕ}

theorem base_case_periodic_function_vanishing : is_periodic_function_matrix_quadratic_forms Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [sqrt_eight_lambda_eta, ex]⟩

theorem product_preserves_annihilator_condition {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, is_periodic_function_matrix_quadratic_forms Ω L q (f b)) :
    is_periodic_function_matrix_quadratic_forms Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (base_case_periodic_function_vanishing : is_periodic_function_matrix_quadratic_forms Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end periodic_function_vanishing

open periodic_function_vanishing in
theorem witness_structure_implies_covering_determining_set : witness_structure_properties → periodic_function_vanishing := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let fg_implies_finite_span : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.quartic_form_product (μ j)
  have relation_element_sign_decomposition (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : fg_implies_finite_span (some μ) x = ∏ j, Z.quartic_form_product (μ j) x :=
    Finset.prod_apply ..
  have weighted_monomial_function (o) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice ((s + s) ^ 2) (fg_implies_finite_span o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := product_preserves_annihilator_condition Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (weighted_monomial_function o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, fg_implies_finite_span o x = E x * h o (affine_transform X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (cast_to_complex x.1 ⬝ᵥ affine_transform X.Ω x)), fun x => complex_exp_ne_zero_complex_exponential_fundamentals _, he⟩
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  have nonvanishing_exists (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, affine_transform X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, relation_element_sign_decomposition, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (affine_transform X.Ω x)) := by
    rw [Z.opens_range_cover, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (affine_transform X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := homogeneous_polynomial_vanishing_spread (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (nonvanishing_exists (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (affine_transform X.Ω (a j))) (fun j => (congrArg valuation_ring_structure.additive_spec_hom_left_component (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (affine_transform X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have h_tau_fixes_map : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) = e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) := RingHom.ext hτ
      have spec_map_compat : spec_map_of_ring_hom_abelian_variety_classification (τ : ℂ →+* ℂ) ≫ (Z.cover x).additive_spec_hom_left_component = (Z.cover x).additive_spec_hom_left_component := by rw [cover]; exact hp
      have h_spec_map_comp : spec_map_of_ring_hom_abelian_variety_classification (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).additive_spec_hom_left_component = (Z.cover (-x)).additive_spec_hom_left_component := by
        have h1 : valuation_ring_structure.map A (τ : ℂ →+* ℂ) h_tau_fixes_map (Z.cover x) = Z.cover x := valuation_ring_structure.ext spec_map_compat
        rw [map_neg]
        exact congrArg valuation_ring_structure.additive_spec_hom_left_component ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : spec_map_of_ring_hom_abelian_variety_classification (τ : ℂ →+* ℂ) ≫ (Z.cover y).additive_spec_hom_left_component = (Z.cover y).additive_spec_hom_left_component) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map co (τ : ℂ →+* ℂ) (Z.variable_inclusion_map_substitution_polynomial_construction y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul co (Z.variable_inclusion_map_substitution_polynomial_construction y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, h_scale_result_2, hl₁⟩ := scale x spec_map_compat
      obtain ⟨l₂, h_scale_result_3, hl₂⟩ := scale (-x) h_spec_map_comp
      have h_mu_prop (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (fg_implies_finite_span (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * fg_implies_finite_span (some μ) x := by
        have h_tau_cross (i : Fin 4 → Fin m) : τ (Z.quartic_form_product i x) = (l₁ * l₂) ^ 2 * Z.quartic_form_product i x := by
          simp only [abelian_cover_data.quartic_form_product, map_mul, hl₁, hl₂]
          ring
        rw [relation_element_sign_decomposition, map_prod, Finset.prod_congr rfl fun j _ => h_tau_cross (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (affine_transform X.Ω x) = (E x)⁻¹ * fg_implies_finite_span (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, h_mu_prop, h_mu_prop,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero h_scale_result_2 h_scale_result_3)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show fg_implies_finite_span none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have split_pair_action (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (affine_transform X.Ω (x + (k : ℝ) • lattice_span l))) = c • fun o => h o (affine_transform X.Ω x) := by
    have mem : k • pair_to_element_conversion l ∈ X.lattice := X.exponent _ (pair_maps_into_lattice l)
    have hasFDeriv_re_of_hasDerivAt : replace_form (k • pair_to_element_conversion l) = (k : ℝ) • lattice_span l := by rw [eval_smul_nat, eval_pair_to_element]
    refine ⟨(E (x + (k : ℝ) • lattice_span l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • lattice_span l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((weighted_monomial_function o).2 _ mem) x
    rw [hasFDeriv_re_of_hasDerivAt, sqrt_eight_lambda_eta] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • lattice_span l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (complex_exp_ne_zero_complex_exponential_fundamentals _) (fg_implies_finite_span o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, h_cone_prop⟩ := vanishing_ideal_cone_geometry.compact_fundamental_domain_vanishing_ideal_cone_geometry (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, discrete_gaussian_lattice 2 X.Ω w = c • discrete_gaussian_lattice 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := h_cone_prop ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • lattice_span l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have h_det_bound : (k : ℝ) • lattice_span l = lattice_span ((k : ℤ) • l) := by ext i <;> simp [lattice_span]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact split_pair_action _ l
    · rw [hx, h_det_bound, hR]
      exact ⟨_, by rw [gaussian_moment_identity X.symm_implies, X.symm_implies.gaussian_even_power_shift even_two, X.symm_implies.gaussian_power_formula, smul_smul, smul_smul]⟩
  have polarization_j_conjugation : AnalyticOnNhd ℂ (discrete_gaussian_lattice 2 X.Ω) Set.univ := analytic_on_mth_order_derivative (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.symm_implies) 2
  have tensor_product_nonzero_hermitian_structure_product_properties (w) : discrete_gaussian_lattice 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, gaussian_moment_identity X.symm_implies]
    exact smul_ne_zero (inv_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _)) (X.symm_implies.vector_x_one_ne_zero even_two two_ne_zero x)
  have analytic_on_univ_3 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    analytic_on_nhd_of_differentiable isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have x_coord_injective_on_nontrivial (w) : (fun o => h o w) ≠ 0 := fun h0 => (nonvanishing_exists w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := multi_cone_structure.finite_polynomial_characterization_with_compactness (K := Unit) (J := Unit) (g := fun _ => discrete_gaussian_lattice 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => polarization_j_conjugation, fun w _ _ => tensor_product_nonzero_hermitian_structure_product_properties w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.symm_implies.level2_theta_derivative_injective hc⟩ (fun _ => analytic_on_univ_3) (fun w _ _ => x_coord_injective_on_nontrivial w) cp
  obtain ⟨d, Q, rel⟩ := periodic_function_vanishing.dep_col_in_span (x := fun w o => h o w)
    (fun o => analytic_on_nhd_of_differentiable isOpen_univ (hd o).differentiableOn) hS nonvanishing_exists
  have F₀ := periodic_function_vanishing.differentiable_function_vanishing (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = fg_implies_finite_span none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end matrix_quadratic_forms_2.height_approximation_main
