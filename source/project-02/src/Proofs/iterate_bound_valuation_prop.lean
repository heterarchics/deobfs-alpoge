module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability
public import Proofs.weight_index_construction
public import Proofs.iterate_tree_weight_bounds
public import Proofs.transformed_polynomial_size
import Proofs.iterated_map_size_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem iterate_bound_inequality_linear_recurrence_and_polynomial_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x : ℕ} (hx : x ≤ iterated_99_composition^[2] G (G^[35] b)) :
    x ≤ iterated_99_composition^[6] G b := by
  have h₁ : G^[35] b ≤ (iterated_99_composition^[2] G)^[1] b :=
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (iterated_99_composition^[2] G)^[2] b := hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) le_rfl (hx.trans ((hG.iterate_pair_distinct 2).1 h₁))
  exact hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (hG.bounded_composite_iterate_bound (n := 2) (by norm_num) h₂) (by norm_num)

private theorem unit_indexed_membership {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ bounded_subring_linear_recurrence_and_polynomial_bounds (fun _ : Unit => F) (fun _ => J) :=
  bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.valuation_property_propagation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J B : ℝ} {e : Fin (basis_count_formula g d) → X.K} (hX : X.coprime_to_exceptional_primes (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g))
    (left_kernel_of_one_minus_eps : X.size ≤ J) (he : X.generating_condition_with_local J e)
    (h : ∀ s : graph_data_with_weight_condition, s.admissible_data_condition_linear_recurrence_and_polynomial_bounds → s.model_bounded (iterated_99_composition^[6] G b) → ∀ V : admissible_family_structure s d Unit,
      V.model_bounded (iterated_99_composition^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).integrality_condition_matrix_quadratic_forms_3 B) :
    X.integrality_condition_matrix_quadratic_forms_3 B := by
  classical
  have hcov : ∃ (la la' : bounded_by_Q g d) (E₀ E₁ : X.F[X][Y]), X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E₀ ∧ X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' E₁ ∧
      X.ratio_set_condition e la la' E₀ E₁ ∧
      ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L, P.to_fin_conversion (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0)) + X.scaled_generator_x P ≤ 1 :=
    geometric_setup_linear_recurrence_and_polynomial_bounds.exists_finset_satisfying hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, h_disjoint_surj_2, h_approx_condition, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ bounded_by_Q g d → bounded_by_Q g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.good_polynomial_condition_diophantine_approximation_bounds_5 e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.good_polynomial_condition_diophantine_approximation_bounds_5 e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, h_disjoint_surj_2⟩
      · exact ⟨_, h_approx_condition⟩
    · by_cases hga : ∃ E, X.good_polynomial_condition_diophantine_approximation_bounds_5 e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, h_disjoint_surj_2⟩ : ∃ E, X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E)
  let exponential_weight_set : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (iterated_eval_sequence (2 * (8 * g - 8) ^ 2)
      (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, first_map_eq⟩ := equivalence_class_representatives fun i j => exponential_weight_set i = exponential_weight_set j
  obtain ⟨hinj, cubic_diophantine_bound_for_helper_fn⟩ := first_map_eq X.F exponential_weight_set fun _ _ => Iff.rfl
  have norm_inv_two_real_le_one : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := cubic_diophantine_bound_for_helper_fn (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := cubic_diophantine_bound_for_helper_fn (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun degree_le_2 => by
      rw [degree_le_2, hk₁] at hk₀
      simp [exponential_weight_set] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := eight_g_minus_eight_bound hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.entropy_subadditive (hG.iterate_bound_1000 (x := 2) (i := 2) (by norm_num))
      (hG.two_pow_q_le_C hn (hG.iterate_bound_1000 (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.c_plus_8_le_C hsq (hG.iterate_bound_1000 (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ bounded_by_Q g d) ≤ G^[9] b :=
    hG.sum_type_card_le_iterated_growth (hG.fin_card_le_iterated_growth (hG.iterate_bound_1000 (x := 2) (i := 6) (by norm_num))) (bounded_by_Q_set_cardinality_iterate_upper_bound hG hg₀ hd₀)
  obtain ⟨poly_degree_bound_structure, _, wt, weight_function_positive_frame_weight_bounds_and_trilinear_estimates, sec, weight_eq_four, inf, wt_inf_eq, β, basis, wt_basis_eq_index, beta_is_root, h_le_min, h_generic, hsize⟩ :=
    main_existence_theorem_linear_recurrence_and_polynomial_bounds_4 hG (i := 9) hg (Fin 2 ⊕ bounded_by_Q g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.factorial_leq_growth hsq) (by omega))
  let s : graph_data_with_weight_condition := ⟨⟨g, hg, Fin 2 ⊕ bounded_by_Q g d, Sum.inl, poly_degree_bound_structure, wt, weight_function_positive_frame_weight_bounds_and_trilinear_estimates, sec, weight_eq_four, inf, wt_inf_eq⟩, β, basis,
    wt_basis_eq_index⟩
  have hsize' : s.model_bounded (iterated_99_composition^[6] G b) :=
    hsize.mono (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, c_choice, degree_upper_bound⟩ : ∃ C : global_covering_structure (s := s) γ X e,
      C.π = iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) E₀)) ∧
        C.a = fun k => exponential_weight_set (first (Fin.cast beta_is_root k)) := by
    refine geometric_setup_linear_recurrence_and_polynomial_bounds.main_covering_construction (s := s) γ hγ h_disjoint_surj_2 h_approx_condition hC hS h_le_min (beta_is_root ▸ norm_inv_two_real_le_one)
      (hinj.comp (Fin.cast_injective beta_is_root)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := cubic_diophantine_bound_for_helper_fn (Fin.castAdd 2 i)
      refine ⟨Fin.cast beta_is_root.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.height_one_spectrum_place_property hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have h_swap_eq_sum : (make_size_from_height_scaled X.F J).half_module.size E₀ ≤ G^[5 + 30] b :=
    geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (degree_bound_polynomial_iterate_upper_bound hG hg₀)
      he.tobounded_generation_structure h_disjoint_surj_2
  obtain ⟨hπ, complex_sign_to_zmod2⟩ := size_bound_after_transformation (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) h_swap_eq_sum
  let V : admissible_family_structure s d Unit :=
    { clamped_quantized_step := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => left_kernel_of_one_minus_eps
      admissible := fun _ => he
      aeval_mem_iff_coeff_mem := fun _ => unit_indexed_membership J _
      scaled_element_in_ring := fun _ => unit_indexed_membership J _ }
  have hV : V.model_bounded (iterated_99_composition^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (make_size_from_height_scaled X.F J).product_ball.size C.π ≤ _
      rw [c_choice]
      exact iterate_bound_inequality_linear_recurrence_and_polynomial_bounds hG hπ
    · show (make_size_from_height_scaled X.F J).size (C.a k) ≤ _
      rw [degree_upper_bound]
      show (make_size_from_height_scaled X.F J).size (exponential_weight_set (first (Fin.cast beta_is_root k))) ≤ _
      generalize first (Fin.cast beta_is_root k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [exponential_weight_set, Fin.append_left]
        exact iterate_bound_inequality_linear_recurrence_and_polynomial_bounds hG (complex_sign_to_zmod2 i)
      · have h0 : (make_size_from_height_scaled X.F J).size (exponential_weight_set (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [exponential_weight_set]
          · simp [exponential_weight_set]
        exact hG.base_bound_implies_iterate_bound 6 h0
  exact h s h_generic hsize' V hV rfl rfl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
