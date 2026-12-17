import Proofs.abelian_smooth_model
import Proofs.lattice_norm_geometry
import Proofs.integer_valued_lattice_forms
import Proofs.torsion_subgroup_estimate
import Proofs.padic_roots_of_unity_norm
import Proofs.coprime_multiple_divisibility
import Proofs.forcing_amm_lemma
import Proofs.exponential_lattice_decomp
import Proofs.rational_lift_complex
import Proofs.field_embedding_automorphism

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K vanishing_ideal_cone_geometry

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem padic_galois_equiv_existence {p : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} (L : field_structure_def)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : stabilizer_of_intermediate_field L), (∀ z, σ (e z) = e (s.1 z)) → p_adic_power_condition ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := fixed_point_in_subfield 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := group_action_lifting.T.algebraic_closure_countable_theta_function_analytic_lattice
  refine ⟨y, hy, galois_stabilizer_arithmetic.padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := embeddings_differ_by_ring_aut e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem shimura_data_matrix_quadratic_forms.period_ratio_galois_fixed (X : shimura_data_matrix_quadratic_forms g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : pair_of_rational_vectors (Fin g)} (ha : m • a ∈ growth_condition_transcendence_degree_bounds_6 _)
    (hb : m • b ∈ growth_condition_transcendence_degree_bounds_6 _) : σ.1 (relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) / relation_data_fast_growing_bounds_algebraic X.Ω (replace_form b)) = relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) / relation_data_fast_growing_bounds_algebraic X.Ω (replace_form b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : lattice_rationality_condition X.lattice 2 0 := fun _ _ => ⟨0, by simp [cross_term_matrix]⟩
  obtain ⟨d, d₀, hd⟩ := theta_series_eigenvalue_existence (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : pair_of_rational_vectors (Fin g)} (ha : m • a ∈ growth_condition_transcendence_degree_bounds_6 _) : σ.1 (relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a)) = d * relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) := by
    obtain ⟨c, rfl⟩ := generic_point_structure.divisibility_existence two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := divisor_preserves_lattice_membership_matrix_quadratic_forms (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [embed_option_sigma, sqrt_eight_lambda_eta, sym, eval_zero_element, approximation_hypotheses_valuation_definitions.ex_zero, eval_smul_nat, -nsmul_eq_mul] using equivariance_from_automorphic (a' := c)
      ((eigenvalue_eigenspace_submodule _ _ _).smul_mem d (lattice_function_congruence_even even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          smul_inv_smul_2 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem endomorphism_fixed_by_torsion {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := group_action_lifting.T.coprime_power_divisibility.index_var (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem r_at_least_two_instance (hr : 2 ≤ r) : existence_of_integrality_multiplier r := fun K _ e g k X p _ ι nd galois_fixed_matrix_entries cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies X.symm_implies.c_prime_is_valid) fun z =>
    theta_nonvanishing_matrix_quadratic_forms_2 X.symm_implies one_ne_zero 0 (funext fun a => by simp [embed_option_sigma, sqrt_eight_lambda_eta, z]))
  obtain ⟨m, m₀, hm⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_2 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : field_structure_def) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ growth_condition_transcendence_degree_bounds_6 _ →
      ∃ y, e y = relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) / relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : field_structure_def) := ⟨⟩
    refine ⟨_, this, fun a j ha => padic_galois_equiv_existence ι _ fun σ s h f => X.period_ratio_galois_fixed (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => endomorphism_fixed_by_torsion A₀ (fix _ fun z hz => ?_) (galois_fixed_matrix_entries _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (divisor_preserves_lattice_membership_matrix_quadratic_forms ha (dvd_mul_left _ _)) (divisor_preserves_lattice_membership_matrix_quadratic_forms hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) / relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a₀) by
    obtain ⟨N, N₀, hN⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_2 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) = relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  have left_mult_conjugation : theta_function_axiomatization r (fun t => ι (E t)) fun a => ι (θ a) :=
    theta_function_axiomatization.independence_descend e.injective ι c₀ (by simpa only [hE, ← value] using linear_form_preservation X.symm_implies r₀)
  obtain ⟨a₁, z₁, top⟩ := left_mult_conjugation.support_function_set hr (generic_point_structure.padic_norm_of_coprime nd) (multiplicative_function_from_gaussian X.symm_implies hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (integral_lattice_valuation.field_sum_sq_bound ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a₁))⁻¹ * relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(relation_data_fast_growing_bounds_algebraic X.Ω (replace_form a₁))⁻¹, ⟨(r : algebraic_closure_Q_galois_stabilizer_arithmetic)⁻¹, padic_integral_closure_membership.2 (by simp [generic_point_structure.padic_norm_of_coprime nd]), by simp⟩,
    fun t => ⟨E t, padic_integral_closure_membership.2 (torsion_subgroup_estimates.unit_norm_of_embedding left_mult_conjugation t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, padic_integral_closure_membership.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := integer_valued_sequences.exists_representative_decomposition r₀ hb
  have := congrArg norm (left_mult_conjugation.affine_transform (a + project_to_tail c) _ hc)
  rw [add_add_sub_cancel, norm_mul, torsion_subgroup_estimates.unit_norm_of_embedding left_mult_conjugation, one_mul, eq] at this
  have one : ‖ι (θ (a + project_to_tail c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + project_to_tail c) / θ a₁)⁻¹, padic_integral_closure_membership.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end matrix_quadratic_forms_2
