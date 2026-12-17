import Proofs.teichmuller_frobenius_bounds
import Proofs.witt_vector_encoding_transfer
import Proofs.conditional_majorant_norm

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

open bool_matrix_dual_frame in
theorem main_implication_chain_holds_witt_vector_fundamentals_3 : main_implication_chain_witt_vector_fundamentals_3 := by
  intro lim prodLift_x levels h_intro_20 p _ _ W _ D S U lam m hU hI ok o ho ξ index_map_x ι lift_family_to c t hξ neg_varpi_le_xi h_main_bound_2
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine prodLift_x p W D S U lam m hU hI ok o ho ξ index_map_x hξ neg_varpi_le_xi _ _ hunif (of_witt_vector_fundamentals_2 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [embedding_matrix]⟩
    · refine ⟨0, ?_⟩
      simp only [embedding_matrix, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have co_intertwining : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := Units.mk0 t ht
  set X := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)
  set V := bool_indexed_family_zmod lift_family_to X 0 with hV
  set V' : Bool → product_finite_type → ZMod (p ^ (o + 1)) := fun b ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with coroot_commutes_with_other_e
  set kronecker_delta_index : Matrix Unit Bool (witt_vector_over_Zp p) := embedding_matrix ((p : witt_vector_over_Zp p) ^ c) with hw0
  have h_proper_action_2 : uniform_random_variable fun ω b => V' b ω := teichmuller_lift_preserves_independence hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_nu_in_lattice, h_det_nonzero⟩, N', hN', term_nbjrne, h_second_component_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ index_map_x ι lift_family_to hξ neg_varpi_le_xi h_main_bound_2 hoff hunif
  obtain ⟨C, hC⟩ := h_intro_20 p W D S U lam m hU hI ok o ho ι c u lift_family_to N N' co_intertwining h_main_bound_2 hunif h_nu_in_lattice h_det_nonzero
      term_nbjrne h_second_component_5
  have hint : index_map_x V' kronecker_delta_index e' = ξ V kronecker_delta_index e :=
    prodLift_x p W D S U lam m hU hI ok o ho ξ index_map_x hξ neg_varpi_le_xi V kronecker_delta_index hunif (of_witt_vector_fundamentals_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, embedding_matrix]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, embedding_matrix]⟩
  have hy : index_map_x V' kronecker_delta_index e' = S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1)
      (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have complexification_tensor_lift : L false = 1 := rfl
    have height_bound_bilinear : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : witt_vector_over_Zp p)) = kronecker_delta_index := by
      ext _ b
      cases b <;> simp [hL, hw0, embedding_matrix]
    have hY := xi_zeta_witt_vector_nonvanishing.linear_combination_zeta_preservation h_proper_action_2 L complexification_tensor_lift
    rw [← height_bound_bilinear, xi_zeta_witt_vector_nonvanishing.linear_combination_zeta_eq neg_varpi_le_xi.2 h_proper_action_2 L complexification_tensor_lift, coroot_commutes_with_other_e, S.fst_divisor_height_single ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, bool_indexed_family_zmod, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [probabilistic_independence_bounds.cast_zmod_add hle, probabilistic_independence_bounds.cast_zmod_mul hle, probabilistic_independence_bounds.cast_zmod_eq_cast_hom hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = t := rfl
  have hx : cauchy_seq_witt_vector p (fun D => units_to_order_iso (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u)) • S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1)
      (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : cauchy_seq_witt_vector p (fun D => units_to_order_iso (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u)) • ξ V kronecker_delta_index e)
        (ξ V (teichmuller_column_update_algebraic_number_theory_minkowski_3 true u kronecker_delta_index) e) :=
      hN.2 kronecker_delta_index e u (of_witt_vector_fundamentals_2 _)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : teichmuller_column_update_algebraic_number_theory_minkowski_3 true u kronecker_delta_index = embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, hw0, embedding_matrix, htu, mul_comm]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, ← hint, hy] at h
    exact h
  have hx' : cauchy_seq_witt_vector p (fun D => units_to_order_iso (N'.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u⁻¹)) • S.G (indicator_nnreal_module_map_teichmuller U)
      (o + 1) (o + 1)
      (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (index_map_x V' (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : cauchy_seq_witt_vector p (fun D => units_to_order_iso (N'.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u⁻¹)) • index_map_x V' kronecker_delta_index e')
        (index_map_x V' (teichmuller_column_update_algebraic_number_theory_minkowski_3 false u⁻¹ kronecker_delta_index) e') :=
      hN'.2 kronecker_delta_index e' u⁻¹ (of_witt_vector_fundamentals_2 _)
    have hfr : matrix_submodule_retraction (teichmuller_column_update_algebraic_number_theory_minkowski_3 false u⁻¹ kronecker_delta_index) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, hw0, embedding_matrix, htu, ht] at this
    have hunit : index_map_x V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * teichmuller_column_update_algebraic_number_theory_minkowski_3 false u⁻¹ kronecker_delta_index α l) e' =
        index_map_x V' (teichmuller_column_update_algebraic_number_theory_minkowski_3 false u⁻¹ kronecker_delta_index) e' := neg_varpi_le_xi.2.unit V' (teichmuller_column_update_algebraic_number_theory_minkowski_3 false u⁻¹ kronecker_delta_index) e'
            (fun _ => WittVector.teichmuller p t) h_proper_action_2 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have height_bound_bilinear : (Matrix.of fun α l => WittVector.teichmuller p t * teichmuller_column_update_algebraic_number_theory_minkowski_3 false u⁻¹ kronecker_delta_index α l) =
        embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, hw0, embedding_matrix, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, hw0, embedding_matrix, mul_comm]
    rw [← hunit, height_bound_bilinear, hy] at h
    exact h
  exact xi_zeta_witt_vector_nonvanishing.p_adic_limit_unique lim hx' hx ⟨C, hC⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def bool_matrix_shift_expansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
      (ξ : morphism_family_type W n) (κ : ℝ)
    (Z X : product_finite_type → ZMod (p ^ n)) (L : ZMod (p ^ n) → filtration_pair W.M), good_morphism_structure ζ ξ κ → xi_structure ζ ξ →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod Z X 0 b ω) → (∀ z, tor_semi_invariance_property ζ ξ (bool_indexed_family_zmod Z X z) false (L z)) →
    teichmuller_shift_invariance ξ (bool_indexed_family_zmod Z X 0) L

def p_adic_approximation_odd_step : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n)
    (V : Bool → product_finite_type → ZMod (p ^ n)) (L : ZMod (p ^ n) → filtration_pair W.M), p ≠ 2 → xi_structure ζ ξ →
    uniform_random_variable (fun ω b => V b ω) → teichmuller_shift_invariance ξ V L → teichmuller_additive_shift_invariance ξ V L

def frobenius_iterate_coefficient_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (m : ℕ) (ζ : greedy_basis_inductive W (m + 1))
      (ξ : morphism_family_type W (m + 1))
    (V : Bool → product_finite_type → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → filtration_pair W.M), xi_structure ζ ξ →
    uniform_random_variable (fun ω b => V b ω) → teichmuller_additive_shift_invariance ξ V L → ∀ (z y : witt_vector_over_Zp p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : witt_vector_over_Zp p, (WittVector.frobenius)^[D + m] x = z →
        witt_congruence_pair (units_to_order_iso (witt_vector_unit L D x) • ξ V (embedding_matrix y) a) (ξ V (embedding_matrix (y + z)) a) (c / (p : ℝ) ^ D)

def level_compatibility_property : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : morphism_family_type W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (X : equivariant_zeta_structure o Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ), full_level_property S U lam o ξ →
    (∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0 b ω) ∧
    ∀ z, tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (o + 1)) ξ
        (bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) z) false
      ((X.half_module z).map hφ)

def base_case_property_witt_vector_fundamentals_2 : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : morphism_family_type W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (X : equivariant_zeta_structure o Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ), full_level_property S U lam o ξ →
    (∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) →
    ((X.half_module 0).map hφ).up =
      ξ (bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0) (embedding_matrix 0)
          (Pi.single ((), Fin.last o) 1)

def level_induction_property : Prop := dense_subring_predicate_quantifier fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ index_map_x, full_level_property S U lam o index_map_x) → (truncation_compatibility_algebraic_number_theory_minkowski S U lam m fun _ => True) →
      frobenius_orbit_asymptotic_bound S U lam →
    ∀ ξ, full_level_property S U lam m ξ → frobenius_convergence_condition (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

theorem product_implies_target (h_intro_20 : bool_matrix_shift_expansion) (upper_unipotent_element : p_adic_approximation_odd_step)
    (product : frobenius_iterate_coefficient_2) (levels : level_compatibility_property) (base : base_case_property_witt_vector_fundamentals_2) :
    dense_subring_predicate_quantifier fun S U lam _ => frobenius_orbit_asymptotic_bound S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.prime_bound; omega
  obtain ⟨bool_generator, tag_of⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := h_intro_20 p W (o + 1) _ ξ _ (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o))
      (fun y => (X.half_module y).map hφ)
    hξ.2 hξ.1.1 bool_generator tag_of
  have entropy_condition := upper_unipotent_element p W (o + 1) _ ξ _ _ odd hξ.1.1 bool_generator T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 bool_generator entropy_condition z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem full_main_result_action_property (h_intro_20 : bool_matrix_shift_expansion) (upper_unipotent_element : p_adic_approximation_odd_step)
    (product : frobenius_iterate_coefficient_2) (levels : level_compatibility_property) (base : base_case_property_witt_vector_fundamentals_2)
    (uniform_height_bound_for_genus_at_least_two : level_induction_property) :
    action_property := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact uniform_height_bound_for_genus_at_least_two p W Dg S U lam m hU hI ok full agree
    (product_implies_target h_intro_20 upper_unipotent_element product levels base p W Dg S U lam m hU hI ok) ξ hξ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace bool_matrix_shift_expansion

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def bool_matrix_from_int (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem witt_vector_shift_expansion (Z X : product_finite_type → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    bool_indexed_family_zmod Z X z = fun α ω => ∑ β, ((bool_matrix_from_int (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * bool_indexed_family_zmod Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [bool_indexed_family_zmod, bool_matrix_from_int]
  ring

omit [Fact p.Prime] in
theorem private_embedding_property {Z X : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable fun ω b => bool_indexed_family_zmod Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    uniform_random_variable fun ω b => bool_indexed_family_zmod Z X z b ω :=
  h.property_preserved_under_equivalence_probabilistic_independence_bounds fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, bool_indexed_family_zmod, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem embedding_matrix_has_property {w : Matrix Unit Bool (witt_vector_over_Zp p)} (h : (w () false).coeff 0 ≠ 0) :
    matrix_submodule_retraction w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem of_witt_vector_fundamentals_2 (y : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix y) :=
  embedding_matrix_has_property (by simp [embedding_matrix])

omit [NeZero p] in
theorem scalar_times_bool_matrix_identity (r : ℤ) (s : witt_vector_over_Zp p) :
    embedding_matrix s * (bool_matrix_from_int r).map (Int.cast : ℤ → witt_vector_over_Zp p) = embedding_matrix ((r : witt_vector_over_Zp p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, embedding_matrix, bool_matrix_from_int]
  ring

end bool_matrix_shift_expansion

open bool_matrix_shift_expansion in
theorem product_formula_property_holds : bool_matrix_shift_expansion := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_mem_nhds_2 := private_embedding_property hU z
  have pull : ∀ s, ξ (bool_indexed_family_zmod Z X z) (embedding_matrix s) a =
      ξ (bool_indexed_family_zmod Z X 0) (embedding_matrix ((z.val : witt_vector_over_Zp p) + s)) a := by
    intro s
    have e := hF.pull (bool_indexed_family_zmod Z X 0) (bool_matrix_from_int (z.val : ℤ)) (embedding_matrix s) a hU
      (by rw [witt_vector_shift_expansion Z X z] at h_mem_nhds_2; exact h_mem_nhds_2) (of_witt_vector_fundamentals_2 s)
    rw [← witt_vector_shift_expansion, scalar_times_bool_matrix_identity] at e
    simpa using e
  have hframe : matrix_submodule_retraction (teichmuller_column_update_algebraic_number_theory_minkowski_3 false t (embedding_matrix (y - (z.val : witt_vector_over_Zp p)))) :=
    embedding_matrix_has_property (by simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, embedding_matrix])
  have e1 : ξ (bool_indexed_family_zmod Z X 0) (embedding_matrix y) a =
      ξ (bool_indexed_family_zmod Z X z) (embedding_matrix (y - (z.val : witt_vector_over_Zp p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (bool_indexed_family_zmod Z X 0) (embedding_matrix ((z.val : witt_vector_over_Zp p) + WittVector.teichmuller p
      ((t⁻¹ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) *
      (y - (z.val : witt_vector_over_Zp p)))) a = ξ (bool_indexed_family_zmod Z X z)
          (teichmuller_column_update_algebraic_number_theory_minkowski_3 false t (embedding_matrix (y - (z.val : witt_vector_over_Zp p)))) a := by
    rw [← pull, ← hF.unit (bool_indexed_family_zmod Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h_mem_nhds_2 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, embedding_matrix, ← mul_assoc, ← map_mul]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_3, embedding_matrix]
  have h := (hL z).2 _ a t (of_witt_vector_fundamentals_2 (y - (z.val : witt_vector_over_Zp p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds)

namespace p_adic_approximation_odd_step

theorem convergence_composition_transitivity {p : ℕ} {L : Type} [valued_complete_lattice L] {e f : ℕ → val_preserving_equiv_subgroup L} {x : ℕ → step_function_structure_entropy_decomposition_determinant L}
    {y z : step_function_structure_entropy_decomposition_determinant L}
    (h : cauchy_seq_witt_vector p (fun D => e D • x D) y) (h' : cauchy_seq_witt_vector p (fun D => f D • y) z) :
    cauchy_seq_witt_vector p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one_teichmuller_neg_one_convergence (hp : p ≠ 2) : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : witt_vector_over_Zp p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem teichmuller_neg_one_units (D : ℕ) : inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D (-1 : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) = -1 :=
  Units.ext (by simp [inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3])

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem torus_decomposition (L : ZMod (p ^ n) → filtration_pair W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    units_to_order_iso (conjugated_toral_element L D w (inverse_iterate_frobenius D (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      units_to_order_iso ((L 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u⁻¹)) * units_to_order_iso ((L (w * 2⁻¹)).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D (-1))) *
        units_to_order_iso ((L 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D (-1))) * units_to_order_iso ((L 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u)) := by
  have h : inverse_iterate_frobenius D (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u).ne_zero
  have hu : Units.mk0 (inverse_iterate_frobenius D (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h = inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u := Units.ext rfl
  have hi : inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u⁻¹ = (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D u)⁻¹ := map_inv (Units.map _) u
  unfold conjugated_toral_element
  simp only [h, ↓reduceDIte]
  rw [hu, adjusted_weight, hi, teichmuller_neg_one_units]
  simp only [map_mul, map_inv, mul_assoc]

end p_adic_approximation_odd_step

open p_adic_approximation_odd_step in
theorem p_adic_approximation_odd_step_holds : p_adic_approximation_odd_step := by
  intro p _ _ W n ζ ξ V L hp h_sum_filter hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : inverse_iterate_frobenius D (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := map_zero _
    beta_reduce
    simp only [root, conjugated_toral_at_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact witt_congruence_pair.Le_refl _ le_rfl
  · set u := Units.mk0 t ht
    have step := convergence_composition_transitivity (convergence_composition_transitivity
        (convergence_composition_transitivity (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) from rfl, torus_decomposition, mul_smul, mul_smul, mul_smul]
    · have hframe : matrix_submodule_retraction (embedding_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_over_Zp p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [embedding_matrix] at h1
      refine h_sum_filter.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [embedding_matrix]
      · simp only [embedding_matrix, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              teichmuller_neg_one_teichmuller_neg_one_convergence hp]
        rw [show (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = t from rfl]
        have h_indep_family : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : witt_vector_over_Zp p) ^ n ∣ (w.val : witt_vector_over_Zp p) - 2 * ((w * 2⁻¹).val : witt_vector_over_Zp p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (witt_vector_over_Zp p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_indep_family

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end
