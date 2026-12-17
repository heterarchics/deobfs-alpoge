import Proofs.nonvanishing_homogeneous_eval

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_data g k C Γ}
  {F F' F'' G G' : phase_space_pair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem abelian_data.theta_system.auxiliary_height_bound_existence_matrix_quadratic_forms [Fintype ι] [DecidableEq ι] (s : X.theta_system ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.bounded_orbit_point M B ω) (low : ∀ i,
      X.algebraic_and_bounded_theta M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous r) (zero : ∀ x, eval (fun i => ψ i x) Q = 0)
      {y : ι → ℂ}
    (ne : eval y Q ≠ 0) : ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∑ μ, e (v μ) * ∏ j, y (μ j) ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (filtration_product_bound_instance B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨w, rfl⟩ := homogeneous_vanishing_height.homogeneous_polynomial_coefficient_expansion r Q hQ
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
  obtain ⟨n, hn, a, ha⟩ := galois_module_invariant_span h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := abelian_data.equivariant_lift_exists σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.symmetry_of_relation_under_sigma _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.symmetry_of_relation_under_sigma σ _).equivariant_relation_on_torsion M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have h_bounded_height_action : ∀ l μ, bounded_log_height (filtration_product_bound_instance B (r * B')) (t l μ) := fun l μ =>
    bounded_log_height.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ bounded_log_height.finset_prod_x fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (h_bounded_height_action l μ).extension_is_algebraic fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := homogeneous_vanishing_height.rational_null_vector_existence e ρ (by positivity)
    (fun l => vector_logHeight_bound (i := e) fun μ => hρ l μ ▸ h_bounded_height_action l μ) (fun μ => ∏ j,
      y (μ j)) w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := periodic_function_structure.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).lattice_function_even_multiple) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (abelian_data.vanishing_modular_form_theta_galois_modular sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open Height Module

theorem tower_exponent_bound_monotone_in_first_argument {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) :
    tower_exponent_bound_matrix_quadratic_forms g N ≤ tower_exponent_bound_matrix_quadratic_forms b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K]

theorem fixed_element_in_composed_range (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : fixing_subgroup_galois_scheme_definitions (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)).range := by
  obtain ⟨w, rfl⟩ := galois_automorphisms_alg_closure.algebraic_element_in_image_of_e e hz
  refine ⟨⟨w, galois_invariant_implies_in_base_field fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := extend_ring_aut_to_complex e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem abelian_var_structure.is_abelelian_condition.main_height_bound_under_covering_and_galois_conditions (frames : main_conjecture_statement_matrix_quadratic_forms_6) (linear : isomorphism_criterion)
    {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}
    {g k b n B : ℕ} {F : abelian_var_structure A e g} {X : abelian_data g k _ _} (cover : F.is_abelelian_condition X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.bounded_orbit_point (bound_b_k g k) B ω)
    (low : ∀ b, X.algebraic_and_bounded_theta (bound_b_k g k) B (c • X.torsion_theta_value b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (bound_b_k g k • x) = 0 → σ (c * X.torsion_theta_value b x) = c * X.torsion_theta_value b x) :
    bounded_chart_characterization (height_bound_formula_matrix_quadratic_forms_3 b n k B) (logHeight₁ · ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : bound_b_k g k ≠ 0 := by
    unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    abelian_data.bounded_family_with M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existence_of_independence_data
  obtain ⟨A', ch, iso, origin, points⟩ :=
    exists_tate_curve_reduced frames linear cover s model fun i => (hψ i).instance_construction_discriminant_height_main
  have zero : X.map (bound_b_k g k • 0) = 0 := by simp
  choose o ho using fun i =>
    fixed_element_in_composed_range (K := K) e ((hψ i).low 0 zero).extension_is_algebraic fun σ => by
    simpa using s.symmetry_of_relation_under_sigma σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := tower_exponent_bound_monotone_in_first_argument (N := 16 * k) (by omega) hg
  have value (v : (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → K) (y : Fin m → algebraic_closure_Q_galois_scheme_definitions) :
      e (∑ μ, (v μ : algebraic_closure_Q_galois_scheme_definitions) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions) (v μ) * ∏ j,
        (e ∘ y) (μ j) := by simp
  refine bounded_chart_characterization.membership_sub_abelian_group ⟨m, by unfold height_bound_formula_matrix_quadratic_forms_3; omega, tower_exponent_bound_matrix_quadratic_forms g (16 * k),
    by unfold height_bound_formula_matrix_quadratic_forms_3; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions) (v μ) * ∏ j,
      ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B}, origin _ (funext ho), fun i => ?_, fun _ boolean_component_weight =>
        boolean_component_weight.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off =>
      ?_⟩)⟩ iso
  · refine (bounded_log_height.log_height_bound_by_growth (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (filtration_product_bound_instance B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, height_bound_formula_matrix_quadratic_forms_3]
    omega
  · rintro ⟨z, a, hz⟩ v boolean_component_weight
    obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, boolean_component_weight.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.zmodq_module_extension s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a
        hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, boolean_component_weight⟩ := s.auxiliary_height_bound_existence_matrix_quadratic_forms M₀ dvd_rfl h hψ (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
      (fun _ => fixed_element_in_composed_range e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ =>
      (boolean_component_weight μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, height_bound_formula_matrix_quadratic_forms_3, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold filtration_product_bound_instance
      gcongr

end matrix_quadratic_forms

end
