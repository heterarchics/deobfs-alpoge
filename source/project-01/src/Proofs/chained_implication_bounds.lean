import Proofs.equiv_polynomial_axioms
import Proofs.finite_value_set_bound
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure

theorem finite_value_set_bound.small {s N d : ℕ} {K : Type} [Field K] {F : approximate_eigen_valuation s N K} (m : support_bounded_by_degree_ideal_saturation_main_theorems d F) {α : tree_node_tree_pullback_submodule s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : tree_node_tree_pullback_submodule s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem chained_implication_main_implication_chain_5_3 : auxiliary_data_spectral_sl2_analytic → environment_bundle → representable_via nonsingular_solution_bound → gl_matrix_coefficient_bound := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.height_transfer
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have choice_I2_lower_bound : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have choice_alpha_exponential_bound : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.closure_under_arithmetic_2 _ _).2 choice_I2_lower_bound ((e.closure_under_arithmetic_2 _ _).2 choice_I2_lower_bound i0).2.1).2.2.1
  have choice_lower_bound : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.closure_under_arithmetic_2 _ _).2 i0 ((e.closure_under_arithmetic_2 _ _).2 (Computable.const 2) choice_alpha_exponential_bound).2.1).1
  obtain ⟨u, curry_pair, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, choice_lower_bound, fun _ => le_rfl⟩
  have choice_K_times_bound_choice_cardinality_bounds_2 : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.closure_under_arithmetic_2 _ _).2 (h1.comp curry_pair) curry_pair).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp choice_K_times_bound_choice_cardinality_bounds_2, ?_⟩
  intro σ s N n d a b K _ _ F l _ holds_commutation_under_algebra_map g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h_convex_comb_2 := ((o.h_invariance_props s N n d a b K F).2 ℂ φ).2 holds_commutation_under_algebra_map
  obtain ⟨G, gb_result, hG⟩ := o.nonvanishing_det s N n d a b ℂ _ h_convex_comb_2
  obtain ⟨T, y, h_lattice_le_t, parameter_y_at_least_one, y2⟩ := finite_value_set_bound.node_finite_set d (fun b α => cond b (F.coeff α) ((matrix_substitution_polynomial g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact finite_value_set_bound.small (((o.matrix_substitution_polynomial s N K F).2.2.2.1 d holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).1 g.val) m
    · exact finite_value_set_bound.small holds_commutation_under_algebra_map.additive_map_vanishes_on_closure m)
  have h_size_bound_9 := h_lattice_le_t.trans (finite_value_set_bound.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ zero_adjoined_range (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, anticommuting_kernel_product, primrec_list_int_get⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_determinant_polynomial_ideal_saturation_main_theorems G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := h_convex_comb_2.trans
    rw [← gb_result] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.matrix_substitution_polynomial s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have main_composite_result_height_bounds : ∀ α, (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff α ∈ zero_adjoined_range (φ ∘ y) := fun α => by
    rw [← gb_result, coeff_map]
    exact en _ (parameter_y_at_least_one true α)
  have primrec2_pair_fst : ∀ α, (matrix_substitution_polynomial (g.val.map φ) (matrix_determinant_polynomial_ideal_saturation_main_theorems G)).coeff α ∈ zero_adjoined_range (φ ∘ y) := fun α => by
    rw [← gb_result, ← ((o.matrix_substitution_polynomial s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (parameter_y_at_least_one false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (primrec_list_int_get p1 p2 main_composite_result_height_bounds primrec2_pair_fst i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end ideal_saturation_main_theorems.E
