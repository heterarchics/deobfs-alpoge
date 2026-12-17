module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Height Module height_bound_roth_theorem

private def implicit_function_data_gaussian_theta_transformations.scale_by_polynomial {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)
    (D : MvPolynomial ι ℤ) : implicit_function_data_gaussian_theta_transformations ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  det_divides_delta := V.det_divides_delta.mul_right D

private theorem eval_bound_total_degree {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, bounded_height_framework.negation_vector (z l) ≤ B) :
    bounded_height_framework.negation_vector (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_e_def_2
  have fourier_parity : 1 ≤ E := Real.one_le_exp hB
  have h_z_bounded : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold bounded_height_framework.negation_vector at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_nat_degree_bound_3 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_z_bounded i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ fourier_parity (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_nat_degree_bound_3 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_one_le_pow_5 : 1 ≤ E ^ D := one_le_pow₀ fourier_parity
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold bounded_height_framework.negation_vector
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_e_def_2, Real.log_exp]
        ring

private theorem norm_set_mul {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : computable_with_exp_bound K dep} (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hG : G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') :
    F * G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') := by
  classical
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : field_extension_degree p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : field_extension_degree p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change field_extension_degree p ω (m₁ + m₂) ≤ γ + γ'
  simp only [field_extension_degree, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem norm_set_monotone_root_height_bounds_3 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : computable_with_exp_bound K dep} (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show field_extension_degree p ω m ≤ γ from hF hm).trans h

private theorem exists_X_coeff_zero_eq {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : tree_node_tree_pullback_submodule (fun _ : ι => 2), v.1 = (l, 0) ∧
      (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0 = (X v : computable_with_exp_bound K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [teichm_ller_lift, WittVector.coeff_mk]⟩

private theorem variable_in_unit_interval_ball {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    map_stab p (fun _ : ι => 2) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, boolean_component_weight, hu⟩ := exists_X_coeff_zero_eq (p := p) (K := K) l
  rw [map_stab, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, weight_le_submodule_graded_ideal_witt_constructions_2,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change field_extension_degree p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [field_extension_degree, monomial_weight, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), boolean_component_weight, nsmul_eq_mul]
  field_simp
  simp

private theorem norm_set_weight_scaling_norm_set_witt_bounds {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : computable_with_exp_bound K dep} (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c * γ) := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : field_extension_degree p 1 m ≤ γ := hF hm
  have h₂ : field_extension_degree p ω m = c * field_extension_degree p 1 m := by
    simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, boolean_component_weight⟩))]
    simp only [Pi.one_apply]
    ring
  change field_extension_degree p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem aeval_witt_eval {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (int_to_witt_vector p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, int_to_witt_vector]

private theorem witt_int_coeff_zero {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem ev_X_coeff_zero_pow_p {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : tree_truncation_data p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (map_stab p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, boolean_component_weight, hu⟩ := exists_X_coeff_zero_eq (p := p) (K := K) l
  rw [map_stab, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, boolean_component_weight]

private theorem cone_polynomial_existence {𝒞 : Cone} {g e b : ℕ} (cone_witt_cond : 𝒞.affine_section_type g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ j, 𝒞.cone_good_point (x j)) →
        ∃ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P ∧
          ∀ j, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := cone_witt_cond d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem divisibility_constant_term_unit {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : tree_truncation_data p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem cone_main_construction {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (height_bound_roth_theorem 𝒞 d₀ d')] (V : implicit_function_data_gaussian_theta_transformations (height_bound_roth_theorem 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : root_factorization_over_alg_closed) (h_cone_admissibility : cone_admissibility_from_vanishing_gaussian_theta_transformations_3) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ j, 𝒞.cone_good_point (x j)) →
        ∃ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P ∧
          ∀ j, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P →
        ∀ c : Bool, ∃ R, factorization_property_gaussian_theta_transformations (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
      ∀ R R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'),
        factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R → factorization_property_gaussian_theta_transformations p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
          (∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 1)) * R) =
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'), factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R →
      ∀ (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (ρ : Fin d' → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
        (∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (monic_polynomial_degree_dprime true).map (eval_ring_hom_to_witt x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_evaluation true x (ρ σ)) (P f) ≠ 0) →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x R ≠ 0)
    (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : height_bound_roth_theorem 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, matches_bool_top true l → τ l = τ₀) (h_tau0_nonneg : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : height_bound_roth_theorem 𝒞 d₀ d' => 2),
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (a' * τ₀) ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
        (V.scale_by_polynomial (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).cone_good_point x →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 2)) * R) := by
  classical
  set x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ζ with hx
  have h_aeval_eq_zero : ∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aeval_witt_eval, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aeval_witt_eval, witt_int_coeff_zero, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).mp h)
  have h_x_dvd : (X (den true) : base_ring_multivariate_polynomial 𝒞 d₀ d') ∣
      discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold discriminant_element
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have lift_gaussian_theta : lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (evaluation_pair true) (𝒞.Δ α))) ∣ discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold discriminant_element
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := divisibility_constant_term_unit h_x_dvd x hunit
    rwa [aeval_X] at this
  have hΔ := divisibility_constant_term_unit lift_gaussian_theta x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x hunit
  have bounded_integral_power_and_root : ∀ σ, ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.cone_good_point (mapped_evaluation true x (ρ σ)) := fun σ =>
    h_cone_admissibility 𝒞 d₀ d' g α p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x (ρ σ) (fun i => h_aeval_eq_zero (Sum.inl (true, i))) hden hΔ
      (bounded_integral_power_and_root σ)
  obtain ⟨P, poly_degree_bound_4, h_mapped_evaluation⟩ := hp₁ p (by omega) (fun σ => mapped_evaluation true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P poly_degree_bound_4 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P poly_degree_bound_4 false
  have a_prime_plus_two_le_k : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, map_stab p _ _ (X (inject_fin_six 4)) * map_stab p _ _ (X (inject_fin_six 3)) * R' +
    map_stab p _ _ (X (inject_fin_six 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact norm_set_monotone_root_height_bounds_3 (by linarith) hR.1
  · have h4 := variable_in_unit_interval_ball (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inject_fin_six 4 : height_bound_roth_theorem 𝒞 d₀ d')
    have h3 := variable_in_unit_interval_ball (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inject_fin_six 3 : height_bound_roth_theorem 𝒞 d₀ d')
    have h5 := variable_in_unit_interval_ball (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inject_fin_six 5 : height_bound_roth_theorem 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact norm_set_monotone_root_height_bounds_3 (by linarith) (norm_set_mul (norm_set_mul h4 h3) hR'.1)
    · exact norm_set_monotone_root_height_bounds_3 (by linarith) (norm_set_mul h5 hR.1)
  · rw [mul_comm]
    exact norm_set_weight_scaling_norm_set_witt_bounds hR.1 hR.2.1 hτ h_tau0_nonneg
  · exact hp₄ p (by omega) hab' P poly_degree_bound_4 R hR x ρ h_aeval_eq_zero hunit hρ h_mapped_evaluation
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have h_aeval_ne_zero_5 : aeval y V.Δ ≠ 0 := by
      intro h0
      have := divisibility_constant_term_unit (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := divisibility_constant_term_unit (dvd_mul_left _ V.Δ) y hu'
    have aeval_vanishes : ∀ j, aeval y (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_aeval_ne_zero_5
    have fiber_product_construction := hp₃ p (by omega) hab' P poly_degree_bound_4 R R' hR hR' S y aeval_vanishes hUy
    have h1 := aeval_vanishes (Sum.inr (Sum.inr 1))
    have h2 := aeval_vanishes (Sum.inr (Sum.inr 2))
    simp only [all_generators_lifted, relation_family, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_coeff_eq_9 : (y (inject_fin_six 0)).coeff 0 = (y (inject_fin_six 2)).coeff 0 * (y (inject_fin_six 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (inject_fin_six 4)).coeff 0 * (y (inject_fin_six 1)).coeff 0 +
        (y (inject_fin_six 5)).coeff 0 * (y (inject_fin_six 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_coeff_product : ((y (inject_fin_six 4)).coeff 0) ^ p * ((y (inject_fin_six 1)).coeff 0) ^ p +
        ((y (inject_fin_six 5)).coeff 0) ^ p * ((y (inject_fin_six 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (inject_fin_six 0)).coeff 0) ^ p =
        ((y (inject_fin_six 2)).coeff 0) ^ p * ((y (inject_fin_six 3)).coeff 0) ^ p := by
      rw [h_coeff_eq_9, mul_pow]
    simp only [map_mul, map_add, ev_X_coeff_zero_pow_p] at fiber_product_construction ⊢
    linear_combination (-(ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y R)) * h_coeff_product +
      ((y (inject_fin_six 4)).coeff 0) ^ p * fiber_product_construction +
      ((y (inject_fin_six 4)).coeff 0) ^ p * (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y R') * h0p

private theorem aeval_eq_eval_coe {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ bounded_height_framework.negation_vector x := Real.log_nonneg (le_max_left _ _)

private theorem log_bound_eq_real_log {x : ℤ} (hx : 0 < x) : bounded_height_framework.negation_vector x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold bounded_height_framework.negation_vector
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem height_inequality_main_gaussian_theta_transformations (hL : diophantine_approximation_statement_gaussian_theta_transformations) (hS : effective_nullstellensatz_gaussian_theta_transformations_3) (hsplit : root_factorization_over_alg_closed)
    (hnorm : existence_of_factorization_gaussian_theta_transformations) (fiber_product_construction : congruence_between_factorizations) (hnz : nonvanishing_under_factorization_gaussian_theta_transformations_3)
    (h_cone_admissibility : cone_admissibility_from_vanishing_gaussian_theta_transformations_3) (h_fiber_product : main_height_inequality_gaussian_theta_transformations) (hcone : cone_height_bound_gaussian_theta_transformations_2)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (cone_witt_cond : 𝒞.affine_section_type g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ algebraic_height_bounds_3 : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) → aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + algebraic_height_bounds_3) := by
  classical
  obtain ⟨a₁, ha₁⟩ := h_fiber_product 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with a_norm_sq
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := fiber_product_construction 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := cone_polynomial_existence cone_witt_cond d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, hs_witness, h_roth_bound⟩ := hS (height_bound_roth_theorem 𝒞 d₀ d') (index_type_combined 𝒞 d')
    (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set natural_params_struct : ℝ := max C 1
  have one_le_params : 1 ≤ natural_params_struct := le_max_right _ _
  have c_le_params : C ≤ natural_params_struct := le_max_left _ _
  set V' : Fin m → implicit_function_data_gaussian_theta_transformations (height_bound_roth_theorem 𝒞 d₀ d') :=
    fun s => (V s).scale_by_polynomial (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have transition_matrix_existence : 0 < k := by omega
  set η : ℝ := ε * a / (32 * natural_params_struct) with eta_def
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (height_bound_roth_theorem 𝒞 d₀ d') (V' s) k transition_matrix_existence η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * natural_params_struct / (ε * a) + 1 with hJ₁
  have sum_abs_nonneg : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ l_pos h_distance hd' t y hadj hrel hα ht
  have h_finrank_pos_2 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have j_squared_eq_neg_one : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_finrank_pos_2.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_finrank_pos_2.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases left_kernel_of_one_minus_eps : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have h_k1_nonneg : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) j_squared_eq_neg_one
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at left_kernel_of_one_minus_eps
    by_contra h_zero_condition
    push Not at h_zero_condition
    have boolean_component_weight : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / d') := by
      rw [← l_pos, ← h_distance]
      rw [mul_div_assoc, mul_div_assoc] at h_zero_condition
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, h_zeta_prop_2, h_remainder_6, h_bound_30, h_zeta_cond, h_prop_5, h_last_component_7⟩ :=
      hC L L' l_pos h_distance hd' t y hadj hrel hα ht boolean_component_weight
    rw [l_pos] at left_kernel_of_one_minus_eps j_squared_eq_neg_one
    set J : ℝ := logHeight t / d₀ with def_j_eq
    obtain ⟨s, det_equals, h_det_result⟩ := h_roth_bound ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [aeval_eq_eval_coe, h_zeta_prop_2 j, Int.cast_zero])
    have h_eval_eqn_zero : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := det_equals i; rw [aeval_eq_eval_coe] at this; exact_mod_cast this
    have delta_nonzero : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply h_det_result; rw [aeval_eq_eval_coe, h, Int.cast_zero]
    set J' : ℝ := 8 * natural_params_struct * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have h_nonneg_prod_3 : natural_params_struct ≤ natural_params_struct * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have j_plus_one_le : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h_j_prime_bound : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left h_nonneg_prod_3 (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (bounded_height_framework.negation_vector (ζ (den true)) + natural_params_struct) / J' with h_tau0_nonneg
    have h_tau_mul_j_eq : τ₀ * J' = bounded_height_framework.negation_vector (ζ (den true)) + natural_params_struct := div_mul_cancel₀ _ (by linarith)
    have h_valuation_nonneg := valuation_nonneg_witt_vector_weight_filtration (ζ (den true))
    have h_tau_nonneg : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : height_bound_roth_theorem 𝒞 d₀ d' → ℝ := fun l => if matches_bool_top true l then τ₀ else 1 / 4 with hτ
    have negation_vector_bound_4 : ∀ l, bounded_height_framework.negation_vector (ζ l) ≤ natural_params_struct * (J + 1) := fun l =>
      (h_zeta_cond l).trans (mul_le_mul_of_nonneg_right c_le_params (by linarith))
    have v_le_bound_expr := hJ₀ s J' ζ τ (inject_fin_six 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ h_bound_30
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [log_bound_eq_real_log h_bound_30] at v_le_bound_expr
      have h_eta_j : η * J' = ε * a * (J + 1) / 4 := by
        rw [eta_def, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (bounded_height_framework.negation_vector (ζ (den true)) + natural_params_struct) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, h_tau_mul_j_eq, h_eta_j]
      rw [h1] at v_le_bound_expr
      have h_pos_product_3 : 0 < ε * a := by positivity
      have h2 : 4 * a' * natural_params_struct / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ h_pos_product_3] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * natural_params_struct / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : matches_bool_top true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, h_tau_nonneg, ?_⟩
        · rw [h_tau_mul_j_eq]; linarith [h_prop_5 l hl, c_le_params]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [negation_vector_bound_4 (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [negation_vector_bound_4 l]
    · intro i; exact h_eval_eqn_zero i
    · change eval ζ ((V s).Δ * discriminant_element a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero delta_nonzero h_remainder_6
    · have hB : 0 ≤ natural_params_struct * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have ring_equiv_mul_div_identity := eval_bound_total_degree (V' s).Δ ζ _ hB negation_vector_bound_4
      have total_coeff_degree : ((V' s).Δ.totalDegree : ℝ) +
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤ k := by
        have h1 := Finset.single_le_sum (f := fun s => (V' s).Δ.totalDegree +
          ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := Nat.le_ceil (Real.log (1 + ∑ n ∈ (V' s).Δ.support,
          |(((V' s).Δ.coeff n : ℤ) : ℝ)|))
        have h3 : (V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ ≤ k := by
          omega
        have h4 : (((V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
        push_cast at h4
        linarith
      have hs0 : 0 ≤ ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)| :=
        Finset.sum_nonneg (fun n _ => abs_nonneg _)
      have h_log_nonneg_20 : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have total_degree_nonneg : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have h_bound_cj : natural_params_struct * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left h_bound_cj total_degree_nonneg
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right h_log_nonneg_20 (by linarith)
      have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right total_coeff_degree (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp h_mem_filter_snd
      exact cone_main_construction (V s) (hs_witness s) hsplit h_cone_admissibility hp₁ hp₂ hp₃ hp₄ ζ h_zeta_prop_2 τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) h_tau_nonneg (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp h_mem_filter_snd

theorem main_theorem_chain_gaussian_theta_transformations_3 : main_theorem_chain_gaussian_theta_transformations_2 := by
  intro hL hS hsplit hnorm fiber_product_construction hnz h_cone_admissibility h_fiber_product hgen hcone 𝒞 g e b hg cone_witt_cond d ε hε
  have key := height_inequality_main_gaussian_theta_transformations hL hS hsplit hnorm fiber_product_construction hnz h_cone_admissibility h_fiber_product hcone 𝒞 g e b hg cone_witt_cond d ε hε
  choose algebraic_height_bounds_3 hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |algebraic_height_bounds_3 i.1 i.2.1 i.2.2.1 i.2.2.2|,
    hgen 𝒞 g e d ε _ ?_⟩
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  have hd₀ : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h1 := hCs (finrank ℚ L) (finrank ℚ L') a₀ α L L' rfl rfl hd' t y hadj hrel hα ha₀
  refine h1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |algebraic_height_bounds_3 i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end bounded_height_framework.gaussian_theta_transformations
