import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace integrality_closure_properties

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ}
  (C : integral_data F K n)

theorem rho_smul_compat (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (a : dual_algebraic_closure_Q) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.aeval_intertwining]

theorem closed_under_smul {φ : K} (z : F) (h : C.is_fixed F φ) : C.is_fixed F (up z • φ) := by
  intro γ hγ
  rw [rho_smul_compat, hγ, h γ hγ]

theorem closed_under_mul_integrality_closure_properties {a b : K} (ha : C.is_fixed F a) (hb : C.is_fixed F b) : C.is_fixed F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem integral_sub_integrality_closure_properties {a b : K} (ha : C.is_fixed F a) (hb : C.is_fixed F b) : C.is_fixed F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem integral_finset_sum_integrality_closure_properties {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.is_fixed F (f i)) :
    C.is_fixed F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem absval_le_one_of_finite_place_le_one [NumberField F] {v : AbsoluteValue dual_algebraic_closure_Q ℝ} {l : FinitePlace F} (frame_derivative_formula : weighted_homogeneous_support_condition v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := frame_derivative_formula
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end integrality_closure_properties

theorem integrality_closure_properties : integrality_conditional := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx frame_derivative_formula hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, h_lift_solution⟩ := hη
  have hw : ∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (G w j) := hG
  have h_weights_transform : ∀ i, C.is_fixed F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [weight_set]) i'
  have r_expression : ∀ j, C.is_fixed F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [weight_set])
  have h2 := h_lift_solution
  choose M d φ hφ hsum using h2
  have aeval_mem : ∀ j k, C.is_fixed F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [weight_set])
      have hD' : ∀ a, C.is_fixed F a → C.is_fixed F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact integrality_closure_properties.closed_under_mul_integrality_closure_properties C (integrality_closure_properties.integral_sub_integrality_closure_properties C
        (integrality_closure_properties.closed_under_mul_integrality_closure_properties C (h0 i) (hD' _ (h0 i')))
        (integrality_closure_properties.closed_under_mul_integrality_closure_properties C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [weight_set]) l')
    · exact integrality_closure_properties.closed_under_mul_integrality_closure_properties C (hw 2 (by simp [weight_set]) i) (r_expression l')
    · exact integrality_closure_properties.closed_under_smul C q (hw _ (by simp [weight_set]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → dual_algebraic_closure_Q :=
    Sum.elim c fun product_weight => d product_weight.1 product_weight.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hxs⟩ := hP.flat F v l frame_derivative_formula _ x hx1
  have bound_monotone_exponent : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => integrality_closure_properties.absval_le_one_of_finite_place_le_one frame_derivative_formula ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have h_eta_nonneg : ∀ r, C.is_fixed F (η' r) := fun r =>
    integrality_closure_properties.integral_finset_sum_integrality_closure_properties C _ _ fun i _ => integrality_closure_properties.closed_under_smul C _ (h_weights_transform i)
  have h_shift_invariance : ∀ r j, C.is_fixed F (χ r j) := fun r j =>
    integrality_closure_properties.integral_finset_sum_integrality_closure_properties C _ _ fun k _ => integrality_closure_properties.closed_under_smul C _ (aeval_mem j k)
  have eta_eq_indicator : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have h_apply_25 : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← h_apply_25 j, eta_eq_indicator, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => integrality_closure_properties.integral_sub_integrality_closure_properties C
      (integrality_closure_properties.closed_under_mul_integrality_closure_properties C (h_eta_nonneg r) (r_expression j)) (h_shift_invariance r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, bound_monotone_exponent r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    h_eta_nonneg r⟩, (homogeneous_poly_eval_bound_galois_valuation_analytic_structure r).1⟩, eta_eq_indicator⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, bound_monotone_exponent r (.inr ⟨j, k⟩)⟩, house_zero_eq_zero_house_function_and_theta_polynomials j r⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
