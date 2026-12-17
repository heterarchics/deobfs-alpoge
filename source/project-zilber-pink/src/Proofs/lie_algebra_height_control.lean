import Proofs.symplectic_commutator_decomposition
import Proofs.theta_series_local_chart
import Proofs.lie_algebra_trace_bounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem diag_self (l1 : inverse_sq_list) (m_divisible_by_three : matrix_quadratic_form_bounds.pade_approximation_main) (le_H_plus_one_times_pi : gram_matrix_determinant) (choice_H_plus_one_le_2_b : block_matrix_decomposition_2) (choice_b_le_T : transfer_data_structure_lie_adjugation_intertwining) (not_dvd_eight : saturation_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) : spec_condition_a := by
  intro g 𝔫
  by_cases h : ∃ τ, matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (le_H_plus_one_times_pi g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.sum_deriv_f_eval l1 m_divisible_by_three le_H_plus_one_times_pi choice_H_plus_one_le_2_b choice_b_le_T not_dvd_eight galois_gl_finite_fiber_3 g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem base_case_zero_power : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (J (Fin g) ℚ) := ⟨_, J_matrix_entry_bound, integral_span_base_change ℚ⟩
theorem height_product_bound_bounded_integer_lifts_and_rational_submodules {X Y : ℕ} {x y : is_product_function g r ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule X x) (h' : bounded_rational_matrix_lie_algebra_height_and_submodule Y y) :
    bounded_rational_matrix_lie_algebra_height_and_submodule (2 * (Fintype.card (fin_g_coproduct g) ^ 2 * (X * Y))) (make_tuple x y) :=
  (((h'.transpose_2.mul base_case_zero_power).mul h).sub_2 ((h.transpose_2.mul base_case_zero_power).mul h')).mono (le_of_eq (by ring))
theorem height_linear_combination_bound_bounded_integer_lifts_and_rational_submodules {X k : ℕ} {a : matrix_over g ℚ} {v : is_product_function g r ℚ} {S : neighborhood_structure r ℚ} (hk : k ≤ X) (ha : bounded_rational_matrix_lie_algebra_height_and_submodule X a) (boolean_component_weight : bounded_rational_matrix_lie_algebra_height_and_submodule X v)
    (hS : bounded_rational_matrix_lie_algebra_height_and_submodule X S) : bounded_rational_matrix_lie_algebra_height_and_submodule (X + Fintype.card (fin_g_coproduct g) * (X * 1)) (submodule_of_sub (k : ℚ) a v S) := bounded_integer_lift_iff_entrywise.2 fun i j => by
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (fin_g_coproduct g) * (X * 1))
  have h1 : bounded_rational_matrix_lie_algebra_height_and_submodule _ ((k : ℚ) • (1 : neighborhood_structure r ℚ)) := (bounded_integer_lift_one.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (fin_g_coproduct g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [submodule_of_sub, fromBlocks_decomp, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [bounded_integer_lift_iff_entrywise.1 (ha.mono le) x y, h0, bounded_integer_lift_iff_entrywise.1 (boolean_component_weight.mono le) x y,
    bounded_integer_lift_iff_entrywise.1 ((boolean_component_weight.transpose_2.mul base_case_zero_power).neg_2.mono (Nat.le_add_left _ _)) x y, bounded_integer_lift_iff_entrywise.1 h1.neg_2 x y, bounded_integer_lift_iff_entrywise.1 (hS.mono le) x y,
    h0, h0, bounded_integer_lift_iff_entrywise.1 h1 x y]

theorem polynomial_height_control (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : is_product_function g r ℚ)
    (W : neighborhood_structure r ℚ), principal_element_conditions 𝔥 B L → 0 < q → q ≤ X → bounded_rational_matrix_lie_algebra_height_and_submodule X V → bounded_rational_matrix_lie_algebra_height_and_submodule X W → W.IsSymm →
      compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → bounded_rational_submodule 𝔥.toSubmodule X → bounded_rational_submodule B X → bounded_rational_submodule L X →
      bounded_rational_submodule 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (fin_g_coproduct g))
  have inv_gamma_mul_eq_one := Poly.identity_is_polynomial_growth.mul .identity_is_polynomial_growth
  have iterate_three_eq_compose := (Poly.const 2).mul .identity_is_polynomial_growth
  have iterate_four_eq_compose := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.identity_is_polynomial_growth.mul h))
  have P := (((((iterate_three_eq_compose.mul .identity_is_polynomial_growth).mul .identity_is_polynomial_growth).add (iterate_three_eq_compose.mul (n0.mul inv_gamma_mul_eq_one))).add (iterate_three_eq_compose.mul (iterate_four_eq_compose .identity_is_polynomial_growth))).add (iterate_four_eq_compose (n0.mul inv_gamma_mul_eq_one))).add
    (iterate_three_eq_compose.mul iterate_three_eq_compose)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 q_bracket_bound hV hW hs matrix_conjugate s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have pm_identity := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have span_of_bilinear_pair : 1 ≤ X := q0.trans_le q_bracket_bound
  beta_reduce
  generalize one_point_weighted_sum_probabilistic_independence_bounds : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | bounded_rational_matrix_lie_algebra_height_and_submodule (Z + Fintype.card (fin_g_coproduct g) * (Z * 1)) A}
  let Φ := intersection_of_conjugated_subalgebras (six_zero_instance 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ tuple_to_linear_map ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, bounded_rational_matrix_lie_algebra_height_and_submodule X a → bounded_rational_matrix_lie_algebra_height_and_submodule X v → bounded_rational_matrix_lie_algebra_height_and_submodule X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v boolean_component_weight S hS ia inv_apply_2 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((matrix_conjugate _).1 ((hm _).2 ⟨k, hε, a, ha, v, boolean_component_weight, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = submodule_of_sub ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • make_tuple V v - make_tuple V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (conjugation_transform_law double_poly_map (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [tuple_smul _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, bilinear_map_equality, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have bound_iterated : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have k_leq_R_bound : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have card_le_two_pow_T : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have block_matrix_assembly : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have le_two_pow_T : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) block_matrix_assembly
    have bounded_integrality_implies_subring := bounded_rational_matrix_lie_algebra_height_and_submodule.mul (m := fin_g_coproduct g) ia hV
    rw [e]
    exact height_linear_combination_bound_bounded_integer_lifts_and_rational_submodules (by omega) ((ia.smul _).mono (by omega))
      (((((inv_apply_2.smul _).mono bound_iterated).sub_2 ((bounded_integrality_implies_subring.smul _).mono (card_le_two_pow_T _))).add ((hV.smul _).mono le_two_pow_T)).mono (by omega))
      ((((((is.smul _).mono bound_iterated).add (((height_product_bound_bounded_integer_lifts_and_rational_submodules hV inv_apply_2).smul _).mono (card_le_two_pow_T _))).sub_2 (height_product_bound_bounded_integer_lifts_and_rational_submodules hV bounded_integrality_implies_subring)).add
        ((hW.smul _).mono block_matrix_assembly)).mono (by omega))
  rw [← conjugation_involutive_bounded_integer_lifts_and_rational_submodules hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, e⟩ := (hm _).1 ((matrix_conjugate _).2 hA)
  have kappa_injective := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem bounded_integer_lift_zero bounded_integer_lift_zero bounded_integer_lift_zero)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => kappa_injective _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ bounded_integer_lift_zero bounded_integer_lift_zero) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => kappa_injective 0 𝔥.zero_mem _ h2 0 L.zero_mem bounded_integer_lift_zero ⟨Z, h1, rfl⟩ bounded_integer_lift_zero) v boolean_component_weight)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => kappa_injective 0 𝔥.zero_mem 0 B.zero_mem _ h2 bounded_integer_lift_zero bounded_integer_lift_zero ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem mobius_transform_inv_is_identity (choice_q_H_pi_bound : symplectic_action_axiom) (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    mobius_transform_matrix_quadratic_form_bounds α (mobius_transform_matrix_quadratic_form_bounds α⁻¹ T) = T := by
  rw [← ((galois_division_valuation g r T hT).2.2.2 _ (galois_analytic_div g r α h).1).2.2 α h, mul_nonsing_inv _ (positive_definite_implies_invertible_det h), ((choice_q_H_pi_bound _).2.2.1 T).1]
theorem element_in_normalizer_bounded_integer_lifts_and_rational_submodules (m1 : seminorm_axioms) {𝔥 : Lie g} {B : Submodule ℚ (is_product_function g r ℚ)} {L : Sub r} (t : principal_element_conditions 𝔥 B L) (ε : Bool) :
    central_element g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, boolean_component_weight, S, hS, rfl⟩ := (hm _).1 hA
  rw [central_element, bracket_formula _ _ _ _ _ _ m1 (t.1 a ha) zero_is_central]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, boolean_component_weight, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, bracket_right_zero, one_smul, mul_one]

theorem double_map_cancel (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → spectral_gap_data 𝔩 N → compatible_tau_lie 𝔩 T → (good_sequence_properties 𝔩 T → bounded_rational_submodule 𝔩.toSubmodule (f N)) ∧
      ∃ coset_elem : Lie (g + r), bounded_rational_submodule coset_elem.toSubmodule (f N) ∧ coset_elem ≤ 𝔩 ∧ compatible_tau_lie coset_elem T ∧ shifted_set coset_elem T = shifted_set 𝔩 T ∧
        ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔩 → pair_well_formed g 𝔲 ≤ coset_elem := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := polynomial_height_control m1 double_poly_map g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, q_bracket_bound, hs, boolean_component_weight, hs', matrix_conjugate, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have of_symm_c := block_matrix_property double_poly_map (one_mem _) ((q : ℚ)⁻¹ • conditional_vector_map ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := positive_definite_implies_invertible_det of_symm_c
  obtain ⟨pq', main_result_final, -, reduction_coordinate_height_dichotomy⟩ := galois_analytic_div g r _ of_symm_c
  have n1 := (((galois_analytic_div g r _ pq').2.2.2 _ _ (divisibility_symmetry hu matrix_conjugate)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := stabilizer_axioms g r _ n1.1
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨shift_two, w_of_EE_identity, -⟩ := opaque_implication_3 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 q_bracket_bound ⟨v, by exact_mod_cast boolean_component_weight, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨coset_elem, c2⟩ := lie_correspondence_total hu (mk false (zeta_eval_pair 𝔨) (poly_q_is 𝔨) (p_ne_two_jet_integral_uniqueness 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have w_of_WEx_identity := ((a3 _ shift_two.2.1 (element_in_normalizer_bounded_integer_lifts_and_rational_submodules m1 t1 false)).2.2.2 shift_two).2.1
  rw [e0, e1, e2, ← w_of_EE_identity] at w_of_WEx_identity
  have bound_iterated := (reduction_coordinate_height_dichotomy _ _ c2).2.2 _ n1.1
  have k_leq_R_bound := ((reduction_coordinate_height_dichotomy _ _ matrix_conjugate).2.2 _ n1.1).2.2.1
  rw [mobius_transform_inv_is_identity choice_q_H_pi_bound galois_division_valuation galois_analytic_div of_symm_c hT.1] at bound_iterated k_leq_R_bound
  refine ⟨fun h => key true 𝔩 (sum_bounded_by_next_growth (hA h) ▸ matrix_conjugate :), coset_elem, key false coset_elem c2, (lie_correspondence_preserves_order hu c2 matrix_conjugate).1 t2, bound_iterated.1 shift_two,
    by rw [← bound_iterated.2.2.1, w_of_WEx_identity, k_leq_R_bound], fun 𝔲 h => (lie_correspondence_preserves_order hu (main_result_final 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (symmetric_component_membership m1).2 ((lie_correspondence_preserves_order hu (main_result_final 𝔲) matrix_conjugate).2 h hA), rfl⟩

theorem auxiliary_integral_basis_result (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) : integral_basis_statement := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := double_map_cancel choice_q_H_pi_bound m1 double_poly_map galois_division_valuation galois_analytic_div stabilizer_axioms ms g r hc
  obtain ⟨e, he⟩ := (bound_composed_is_poly (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := dual_rep ((hf 𝔥 T N hT hS (((transfer_integral_closure g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (bound_composed (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : matrix_over (g + r) ℤ, toC (omega_is_good B) = conditional_vector_map ℂ B := determinant_rat_cast_compat ℂ
  have matrix_right_inverse : Submodule.span ℂ (Set.range fun k => conditional_vector_map ℂ (h k)) ≤ cons_bit 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have matrix_left_inverse : ∀ Y, (∀ k, matrix_linear_equiv_pi ℂ (conditional_vector_map ℂ (l k)) ⬝ᵥ matrix_linear_equiv_pi ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => conditional_vector_map ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => matrix_left_inverse Y ((h4 ℂ Y).1 hY)) matrix_right_inverse, fun Y => ⟨fun hY k => (transpose_kronecker_product _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => matrix_right_inverse (matrix_left_inverse Y fun k => (transpose_kronecker_product _ _).trans (hY k))⟩⟩

theorem finite_lie_subalgebra_with_submodule (G X : ℕ) : {𝔨 : Lie G | bounded_rational_submodule 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : matrix_over G ℚ | bounded_rational_matrix_lie_algebra_height_and_submodule X A}.Finite := Set.Finite.image (conditional_vector_map ℚ) (s := {B : matrix_over G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | bounded_rational_matrix_lie_algebra_height_and_submodule X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h h_finite_sub h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem Z_satisfies_relation (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (γ : multiplicative_submultiplicative g) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    ∃ δ : multiplicative_submultiplicative (g + r), fixes_low_vectors δ ∧ ∀ᶠ T' in 𝓝[extended_siegel_domain g r] T, ∀ c, hermite_reduction_conditions c (multiplicative_action_instance γ.1 (delta_i T')) → bounded_element_condition c (multiplicative_action_instance δ.1 T') := by
  obtain ⟨a1, a2, -, matrix_map_subtype, cs, -⟩ := ad_J_is_idempotent_cubed g r
  obtain ⟨b, hb⟩ : ∃ b : is_product_function g r ℤ, ∀ i j, |(toR (omega_is_good γ.1) * abs_ev T + map_to_real_x (conditional_vector_map ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (omega_is_good γ.1) * abs_ev T) i j), fun i j => by
      simpa [map_to_real_x, sub_eq_add_neg] using abs_sub_round ((toR (omega_is_good γ.1) * abs_ev T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (double_poly_map g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((bracket_is_symmetric (map_to_real_x (conditional_vector_map ℚ b)) (toR (omega_is_good γ.1) * abs_ev T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((choice_q_H_pi_bound g).2.1 γ).1
  have witt_trunc_lift : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((double_poly_map g r).1 ℚ).1 _).1 ((double_poly_map g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (fromBlocks_decomp ..).symm.trans
      ((congrFun (congrFun (congrArg (modular_pair_from_lifted_values ℚ) e') i) j).trans (fromBlocks_decomp ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (fromBlocks_decomp ..).symm.trans
      ((congrFun (congrFun (congrArg (right_block_submatrix ℚ) e') i) j).trans (fromBlocks_decomp ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : is_product_function g r ℝ × triplet_structure r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (abs_ev T, at_5 T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[extended_siegel_domain g r] T, ∀ i j, |F (abs_ev T', at_5 T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((matrix_map_subtype T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : is_product_function g r ℝ × triplet_structure r => toR (omega_is_good γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : is_product_function g r ℝ × triplet_structure r => make_tuple (map_to_real_x (conditional_vector_map ℚ b)) (toR (omega_is_good γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (omega_is_good γ.1) * p.1 + map_to_real_x (conditional_vector_map ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (conditional_vector_map ℚ b)) (toR (omega_is_good γ.1) * p.1) + map_to_real_x s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (delta_i T') h1.2 (abs_ev T') (at_5 T') (a1 T' h1).2.1).2.2.2.2 _ hγ (conditional_vector_map ℚ b) s witt_trunc_lift
  rw [show scaled_y0 _ _ _ = T' from (a1 T' h1).1, ← e, ← (choice_q_H_pi_bound _).1, ← (choice_q_H_pi_bound _).1] at h4
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, -⟩ := a2 _ hc.1 (toR (omega_is_good γ.1) * abs_ev T' + map_to_real_x (conditional_vector_map ℚ b)) _ ((a1 T' h1).2.1.add (((witt_trunc_lift.map Rat.cast).add
    ((bracket_is_symmetric (map_to_real_x (conditional_vector_map ℚ b)) (toR (omega_is_good γ.1) * abs_ev T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨matrix_right_inverse, matrix_left_inverse.symm ▸ hc, unit_shift_lemma.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun pair_four_eq_neg_2 i) j)).trans
    ((add_assoc (at_5 T' i j).re (map_to_real_x s i j) _).symm.trans (add_right_comm _ _ _))

theorem auxiliary_complex_matrix_G_result (choice_q_H_pi_bound : symplectic_action_axiom) (e7_weight_finset : integral_closure_valuation_2) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (pair_descent : orbit_topology_axioms)
    (ms : special_set_def) : complex_matrix_G := by
  intro g r
  have top_divides_y0 : ∀ {𝔥 : Lie (g + r)} {T}, good_sequence_properties 𝔥 T → compatible_tau_lie 𝔥 T ∧ shifted_set 𝔥 T = lie_algebra_compatible_domain 𝔥 := fun h => ((transfer_integral_closure g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, spectral_gap_data 𝔩 N := fun 𝔩 => (every_rational_submodule_satisfies 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := double_map_cancel choice_q_H_pi_bound m1 double_poly_map galois_division_valuation galois_analytic_div stabilizer_axioms ms g r hc
    exact ⟨_, finite_lie_subalgebra_with_submodule _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (top_divides_y0 h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := (e7_weight_finset g).2.2.2.2 (delta_i T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (e7_weight_finset g).2.2.2.1 K k_times_Co_le positive_definite_preserved_by
  obtain ⟨f, -, hf⟩ := double_map_cancel choice_q_H_pi_bound m1 double_poly_map galois_division_valuation galois_analytic_div stabilizer_axioms ms g r c0
  choose δ hδ h_delta_prime_bound using fun γ => Z_satisfies_relation choice_q_H_pi_bound m1 double_poly_map ad_J_is_idempotent_cubed γ hT'
  have tr : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ 𝔩, ∃ 𝔪, compatible_data (omega_is_good γ.1) 𝔩 𝔪 ∧ (spectral_gap_data 𝔩 N → spectral_gap_data 𝔪 N) ∧ ∀ T ∈ extended_siegel_domain g r,
      (good_sequence_properties 𝔩 T → good_sequence_properties 𝔪 (multiplicative_action_instance γ.1 T)) ∧ multiplicative_action_instance γ.1 '' shifted_set 𝔩 T = shifted_set 𝔪 (multiplicative_action_instance γ.1 T) := fun γ h 𝔩 => by
    have of_symm_c := ((double_poly_map g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := lie_correspondence_total (positive_definite_implies_invertible_det of_symm_c) 𝔩
    obtain ⟨bound_iterated, -, k_leq_R_bound⟩ := (galois_analytic_div g r _ of_symm_c).2.2.2 _ _ c
    rw [← funext ((choice_q_H_pi_bound _).1 γ.1)] at k_leq_R_bound
    exact ⟨𝔪, c, bound_iterated γ rfl N, fun T hT => ⟨(k_leq_R_bound T hT).2.1, (k_leq_R_bound T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (multiplicative_submultiplicative g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | bounded_rational_submodule 𝔨.toSubmodule (f N)},
      {𝔨 | compatible_data (omega_is_good (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (finite_lie_subalgebra_with_submodule _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h h_finite_sub h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have iterate_set_finite := fin.inter_of_left {𝔨 | ∃ T₁, good_sequence_properties 𝔨 T₁ ∧ shifted_set 𝔨 T₁ ⊆ jet_universe_contains_special_set Γ (shifted_set 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => h_delta_prime_bound γ).and (mem_nhdsWithin_of_mem_nhds
    ((one_le_I_one.preimage (f := delta_i) (continuous_id.matrix_submatrix _ _)).mem_nhds one_le_two_pow_nat)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, lie_algebra_compatible_domain 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, matrix_right_inverse, matrix_left_inverse⟩ := tr γ (hΓ γ hγ) 𝔥
      have unit_shift_lemma := (matrix_left_inverse T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (to_onnf_abbrev T₁) (to_onnf_abbrev T) ▸ (cons_bit 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h unit_shift_lemma.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (n0_mul_pow_three_le_no ⟨h3, unit_shift_lemma.1.2⟩)
      obtain ⟨𝔫, n1, shift_two, degree_triple⟩ := tr _ (hδ γ₀) 𝔨
      have square_cubic_bound := (degree_triple _ unit_shift_lemma.1).1 unit_shift_lemma
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, good_sequence_properties 𝔨 T₁ ∧ shifted_set 𝔨 T₁ ⊆ jet_universe_contains_special_set Γ (shifted_set 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | bounded_rational_submodule 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | compatible_data (omega_is_good (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (shift_two (matrix_right_inverse hN)) (top_divides_y0 square_cubic_bound).1).1 square_cubic_bound) n1),
        _, (matrix_left_inverse T hA.1).1 hA, ?_⟩ ((top_divides_y0 unit_shift_lemma).2 ▸ (pair_descent g r 𝔨 _ (top_divides_y0 unit_shift_lemma).1).1)
      rw [← (matrix_left_inverse T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [iterate_set_finite.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, matrix_right_inverse, matrix_left_inverse⟩, unit_shift_lemma⟩ := key
  exact matrix_left_inverse ((pair_descent g r 𝔨 T₁ (top_divides_y0 matrix_right_inverse).1).2.2.1 T' hT' ((top_divides_y0 matrix_right_inverse).2.symm ▸ unit_shift_lemma))

end theta_series_lie_algebra.pade_approximation_main
