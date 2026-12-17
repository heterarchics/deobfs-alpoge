module
public import Proofs.vanishing_lift_ideals

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem degree_integral_element_uniqueness {d e : ℕ} {x : fraction_ring_of_integral_domain g} (hd : is_d_integral_element d x)
    (he : is_d_integral_element e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), is_d_integral_element k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.degree_pred_scalar_mul (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := is_d_integral_element.degree_independent_sum_zero hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem iterate_growth_lower_bound_simultaneous_vanishing_lift {G : ℕ → ℕ} (hG : good_basis_data G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem coeff_bound_variable_coefficient_bound_shift {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : bounded_height_number_field_conditions b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (b : ℕ) : bounded_height_number_field_conditions b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem weighted_homogeneous_decomposition_simultaneous_vanishing_lift_2 {P : structure_weighted_generators g M} {d n : ℕ} (hn : 0 < n) {F : localized_ring_gaussian_theta_transformations g}
    (hF : is_polynomial_of_degree d F) {y : P.η} (hy : P.gen y = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F) :
    ∃ W : MvPolynomial P.witt_eval2_map_commute ℤ, W.IsWeightedHomogeneous P.action_2 d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction W = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F := by
  by_cases h0 : algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : fraction_ring_of_integral_domain g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (fraction_ring_of_integral_domain g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have kernel_nonzero : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : is_d_integral_element d (P.gen y) := by
      rw [hy]
      exact_mod_cast (algebra_map_preserves_degree_gaussian_theta_transformations hF).degree_pred_scalar_mul n
    have hwt : P.wt y = d := degree_integral_element_uniqueness (P.wt_d_integral y) hfr kernel_nonzero
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.action_2 (Sum.inr y : P.witt_eval2_map_commute)
    rwa [show P.action_2 (Sum.inr y) = d from hwt] at h

theorem frame_polynomial_existence {G : ℕ → ℕ} (hG : good_basis_data G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M} {s : ℕ}
    (hP : problem_structure P s) (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.witt_eval2_map_commute ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.action_2 (dimension_formula_g g) ∧ bounded_height_number_field_conditions (G^[2] s) (W f)) ∧
      (∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f)) ∧
      ∃ D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_eval2_map_commute ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.action_2 (g + 2) ∧ bounded_height_number_field_conditions (G^[2] s) (D E)) ∧
        ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.triple_from_pair
  choose height_bound_from_derivations_weight_support_and_adic_conditions hyf using hf
  choose im_norm_product_bound h_y_witness_2 using hE
  choose W hW using fun f => weighted_homogeneous_decomposition_simultaneous_vanishing_lift_2 hn (frame_element_has_degree_bound M f) (hyf f)
  choose D hD using fun E => weighted_homogeneous_decomposition_simultaneous_vanishing_lift_2 hn (degree_of_relation_element M E) (h_y_witness_2 E)
  obtain ⟨h1, hs⟩ := iterate_growth_lower_bound_simultaneous_vanishing_lift hG s
  have hb : ∀ (V : MvPolynomial P.witt_eval2_map_commute ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → bounded_height_number_field_conditions (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact coeff_bound_zero_coefficient_bound_shift _
    · exact coeff_bound_variable_coefficient_bound_shift h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
