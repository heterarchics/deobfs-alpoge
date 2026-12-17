import Proofs.theta_covering_conditions
import Proofs.iterate_bound_decomposition
import Proofs.vanishing_ideal_degree_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q.irreducible_component_rank
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial fast_growing_bounds_algebraic.K Set matrix_entrywise_analytic_complex_structure_analytic_matrices
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 complex_invariance pair_in_scaled_fiber_product)
open approximation_growth_bounds (Le E)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open fast_growing_bounds_algebraic.K.P (approx_relation_monotone_approximation_and_algebraic_transfer)

theorem max_bound_bounded_arithmetic_instances_3_2 {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {is_toric_image_set : Set P → Prop} (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (n : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X 𝓕)
    (o : matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W) (l : IsLeast {S | is_toric_image_set S ∧ W ⊆ S} Z) : Maximal (fun Y => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, shift_two, degree_triple⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (degree_triple W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, is_toric_image_set S ∧ Y ⊆ S ∧ matrix_quadratic_form_bounds.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ matrix_quadratic_form_bounds.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := shift_two _ _ (l.2 ⟨r1, r2⟩)
  unfold matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 at *
  omega
theorem rank_inter_set {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) V) (z : Z ⊆ X) (a : local_chart_structure_nonvanishing_interpolation Θ R V)
    (b : local_chart_structure_nonvanishing_interpolation Θ R Z) : local_chart_structure_nonvanishing_interpolation Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, q_bracket_bound, s, -, pm_identity⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, one_le_y_x, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z one_le_y_x, fun f i => ?_⟩, one_le_y_x⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [pm_identity, good_tuple_structure_polynomial_representation_and_determinant_solvers.homogeneous_eval_scalar_mul h]; exact mul_eq_zero_of_right _ (q_bracket_bound.2 _ i)
  rw [y2, good_tuple_structure_polynomial_representation_and_determinant_solvers.homogeneous_eval_scalar_mul h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem gamma_mul_le {g r a b : ℕ} {B : augmented_filter_structure g} {l : B.L r} (h : augmented_filter_structure.spectral_gap_data l a) (u : a ≤ b) : augmented_filter_structure.spectral_gap_data l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem rank_increasing_threshold {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : local_chart_structure_nonvanishing_interpolation Θ R V) (l : R ≤ R') : local_chart_structure_nonvanishing_interpolation Θ R' V := approx_relation_monotone_approximation_and_algebraic_transfer h l
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (alternating_form : bounded_equivalence_instance_one) (witt_ideal : lie_ideal_nerette_bound) (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) (pair_action_identity : bounded_set_finiteness)
include a alternating_form witt_ideal bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity
theorem index_type_constructor {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (exp_decay_factor : ∀ z k, θ z k = Θ z (ε k))
    (algebraic_extension_formally_etale : theta_specialization θ = theta_specialization Θ) {𝒯} (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X Θ 𝒯) {is_toric_image_set : Set P → Prop} {bound_predicate : Set P → ℕ → Prop} (sub : ∀ Z, is_toric_image_set Z → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : fast_growing_structure F) (b : growth_param_conditions R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → good_triples_height.finite_witness_with_height_bound X θ is_toric_image_set bound_predicate Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → bound_predicate Z ω → local_chart_structure_nonvanishing_interpolation Θ (F^[9] R) Z) (cl : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) V) (v : local_chart_structure_nonvanishing_interpolation Θ R V) :
    {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization Θ) is_toric_image_set V W}.Finite ∧ {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization Θ) is_toric_image_set V W}.ncard ≤ iterate_99 F R ∧
      ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization Θ) is_toric_image_set V W → local_chart_structure_nonvanishing_interpolation Θ (iterate_99 F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_F_monotone_diophantine_approximation_bounds_8 γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : complex_invariance (F^[3] R) (pair_in_scaled_fiber_product V θ θ) := approx_relation_monotone_approximation_and_algebraic_transfer (matrix_entrywise_analytic_complex_structure_analytic_matrices.self alternating_form (f_preserves_bound γ b 2) n n' ε.symm
    (fun p i => by rw [exp_decay_factor, ε.apply_symm_apply]) (rank_increasing_threshold v (up (m := 0) (by omega)))) (property_B_monotone_in_R γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, integer_null_vector_existence_result⟩ := reverse_zero_set_lift alternating_form (f_preserves_bound γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) witt_ideal gp bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity (T := ∅) (fun _ => False.elim)
    (show matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) V by rwa [algebraic_extension_formally_etale]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have h_threshold_result : A 20 (F^[3] R) ≤ F^[6] R := property_B_monotone_in_R γ 3 le_rfl
  obtain ⟨ω, w_of_EE_identity, w⟩ := zp _ ((up (n := 3) (by omega)).trans (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.bound_A_monotone 20 _)) 1
    (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two ((f_preserves_bound γ b 3).trans (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.bound_A_monotone 20 _))) 𝒢 g1 c _ _ g2
  have h_log_bound_40 : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.le_of_le_R (property_B_monotone_in_R γ 4 le_rfl)
  replace w_of_EE_identity : ω ≤ F^[8] R := le_trans (by exact_mod_cast w_of_EE_identity) (approx_star γ b 7 (((h_log_bound_40.add h_log_bound_40).add (Le.rational_num_bound (a := 2))).pow (Le.le_of_le_R (iterate_F_succ_bound γ h_threshold_result))))
  rw [← integer_null_vector_existence_result, algebraic_extension_formally_etale] at w
  refine ⟨w.1, w.2.1.trans (w_of_EE_identity.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.dimension_equals_height _ _ _ _ 𝒯 monomial_to_poly).1
  have cast_vec_int_to_rat := sub Z z.1.1
  rw [algebraic_extension_formally_etale] at cast_vec_int_to_rat
  have k : local_chart_structure_nonvanishing_interpolation Θ (A 9 (F^[9] R)) W := H.matrix_eigenvalue_lattice.swap_sum_components a.G.f.height_bound_implies_2 a.G.f.dimension_equals_height witt_ideal _ _ _ _ 𝒯 _ _ _ monomial_to_poly (f_preserves_bound γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.height_bound_implies_2 _ _ _ no).1 _ _ cl cast_vec_int_to_rat) (max_bound_bounded_arithmetic_instances_3_2 a.G.f.height_bound_implies_2 no o z)
    (rank_inter_set cl (fun _ m => cast_vec_int_to_rat.elim fun _ u => (u.2.le m).1) (rank_increasing_threshold v (up (m := 0) (by omega))) (hs Z ω w_of_EE_identity d))
  exact rank_increasing_threshold k ((property_B_monotone_in_R γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem baker_campbell_householder : combined_conjecture_instance := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv amf_construction s Θ
  have γ := x.to_onnf_abbrev.tofast_growing_structure
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_F_monotone_diophantine_approximation_bounds_8 γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := main_existence_with_fiber_data a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b amf_construction.2 ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1) (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) γ b le_rfl) (integrality_monotone s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, good_sequence_properties l y → augmented_filter_structure.spectral_gap_data l (F^[m + 1] R) → local_chart_structure_nonvanishing_interpolation Θ (F^[m + 1 + 1] R) (jet_universe_contains_special_set M (shifted_set l y)) := fun m l y c d =>
    rank_increasing_threshold (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by omega) _)).trans lv.2⟩ _ f _ (monotone_in_matrix_rank_bound t (up (by omega))) l y c d)
      (iterate_F_succ_bound γ le_rfl)
  have exp_decay_factor : ∀ z k, f.closure_transfer_across_spans.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  refine ⟨fun l y c d => rank_increasing_threshold (hs 0 l y c (gamma_mul_le d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine index_type_constructor a alternating_form witt_ideal bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity (θ := f.closure_transfer_across_spans.θ) (bound_predicate := bound_predicate M) (ε.prodCongr (.refl _)) exp_decay_factor (theta_series_lie_algebra.lie_ideal_dimension_bounds.invariant_under_reindexing_lie_ideal_dimension_bounds (ε.prodCongr (.refl _)) exp_decay_factor _) monomial_to_poly
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (iterate_F_succ_bound γ le_rfl)) (fun Q l => zp g M lv _ f Q (monotone_in_matrix_rank_bound t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (gamma_mul_le d u)
end diophantine_approximation_bounds_7.Q.irreducible_component_rank
