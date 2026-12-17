import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism

namespace matrix_quadratic_forms_2.height_approximation_main.lattice_action_equivariance

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem omega_linear (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : affine_transform Ω (x - y) = affine_transform Ω x - affine_transform Ω y := by
  have c (u v : Fin g → ℝ) : cast_to_complex (u - v) = cast_to_complex u - cast_to_complex v := funext fun i => by simp [cast_to_complex]
  simp only [affine_transform, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem equivariance_under_lattice_translation (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) {l : pair_of_rational_vectors (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + replace_form l) = (ex ((q : ℝ) * sym (replace_form l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, sqrt_eight_lambda_eta, inv_mul_cancel_left₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)]

theorem inverse_action_symmetry (r₀ : r ≠ 0) (hr : Even r) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F)
    (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F') (c : conjugation_compatibility_matrix_quadratic_forms (σ⁻¹).1 (X.action σ⁻¹) F F') :
    conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := image_decomposition_any_s σ r₀ hr h'
  have t := equivariance_composition h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [equivariant_target_uniqueness_theta_series_lattice_action_3 h'' h t (identity_equivariance h)] at c'

theorem equivariant_lift_on_kernel (r₀ : r ≠ 0) (hr : Even r) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F') :
    ∃ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F ∧ conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := image_decomposition_any_s σ⁻¹ r₀ hr h
  exact ⟨F, hF, inverse_action_symmetry r₀ hr h hF c⟩

theorem action_respects_lattice_shift {a a' p p' : V (Fin g)} (h : X.equivariant_ratio_condition σ a a') (hp : p ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    (hp' : p' ∈ X.lattice_from_period_matrix_abelian_variety_classification) : X.equivariant_ratio_condition σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 hp
  obtain ⟨l', hl', rfl⟩ := matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 hp'
  intro r r₀ hr
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (replace_form l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (replace_form l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _))) infinite_place_coefficient_data) (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _),
    fun F F' hF hF' c => ?_⟩
  rw [equivariance_under_lattice_translation hF hl, equivariance_under_lattice_translation hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), mul_assoc]

theorem difference_in_lattice_lattice_action_equivariance (hE : has_finite_rank_span_condition) {b a' b' : V (Fin g)} (h : X.equivariant_ratio_condition σ b a') (h' : X.equivariant_ratio_condition σ b b') :
    b' - a' ∈ X.lattice_from_period_matrix_abelian_variety_classification := by
  obtain ⟨m, ψ, f, Λ, span, emb, h_span_condition, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := equivariant_lift_on_kernel (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, w_measure, hν⟩ := hψ a'
  obtain ⟨ν', h_nu_prime, hν'⟩ := hψ b'
  have fib : affine_transform X.Ω a' - affine_transform X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ w_measure]⟩
  rw [← omega_linear, h_span_condition] at fib
  simpa using neg_mem fib

theorem evaluation_of_sl2_at_point {a a' : pair_of_rational_vectors (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F' → conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F' → σ.1 (F (replace_form a)) = c * F' (replace_form a') := by
  obtain ⟨n, n₀, hn⟩ := X.bounded_element_in_closure a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := exists_equiv_data (X := X) σ m₁ a
  have h₁ := row_op_closed_property.val_aeval_dvd m₁ (one_dvd _) h
  rw [row_op_closed_property, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (replace_form l) (replace_form a')))⁻¹, inv_ne_zero (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), fun F F' h' c => ?_⟩
  rw [equivariance_from_automorphic h' c n₀ hn h, eval_additive_on_positive_definite_manifold, equivariance_under_lattice_translation h' hl]

end matrix_quadratic_forms_2.height_approximation_main.lattice_action_equivariance

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K shimura_data_matrix_quadratic_forms lattice_action_equivariance

theorem implies_main_property_height_approximation_main : has_finite_rank_span_condition → lattice_action_equivariance := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := action_respects_lattice_shift h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact difference_in_lattice_lattice_action_equivariance hE s h'
  · have s := action_respects_lattice_shift h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := evaluation_of_sl2_at_point (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' conjugate_clm => hc F F' h' conjugate_clm⟩
  · obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero infinite_place_coefficient_data), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (inverse_action_symmetry r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ infinite_place_coefficient_data]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end matrix_quadratic_forms_2.height_approximation_main
