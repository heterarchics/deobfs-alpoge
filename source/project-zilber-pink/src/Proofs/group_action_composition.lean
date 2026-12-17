import Proofs.automorphic_transfer_hypotheses_3
import Proofs.cluster_set_specialization

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic augmented_filter_structure matrix_quadratic_form_bounds.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

theorem action_mul_commutes {n : ℕ} (γ δ : gl_int n) (y : vec_2 n ℝ) : multiplicative_action_instance (δ * γ) y = multiplicative_action_instance δ (multiplicative_action_instance γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [multiplicative_action_instance, this, mulVec_mulVec]
theorem action_one_is_identity_automorphic_transfer_framework {n : ℕ} (y : vec_2 n ℝ) : multiplicative_action_instance 1 y = y := by
  have : (1 : gl_int n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [multiplicative_action_instance, this, one_mulVec]
theorem one_one_id (x : B.P r) : map_submodule_by_linear 1 1 x = x := Prod.ext (theta_series_lie_algebra.gl_rep_one _) (action_one_is_identity_automorphic_transfer_framework _)
theorem transitivity_of (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {γ γ' : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} (h : theta_series_lie_algebra.fixes_low_vectors γ) (h' : theta_series_lie_algebra.fixes_low_vectors γ') (δ δ' : gl_int B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    map_submodule_by_linear (γ' * γ) (δ' * δ) x = map_submodule_by_linear γ' δ' (map_submodule_by_linear γ δ x) := Prod.ext (theta_series_lie_algebra.action_composition_group_action_height_bounds_2 a.G a.l h h' hx.1) (action_mul_commutes _ _ _)
theorem inverse_cancels (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} (h : theta_series_lie_algebra.fixes_low_vectors γ) (δ : gl_int B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    map_submodule_by_linear γ⁻¹ δ⁻¹ (map_submodule_by_linear γ δ x) = x := by rw [← transitivity_of a h (theta_series_lie_algebra.units_inv a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, one_one_id]
theorem set_antitone_in_M (lv : F.theta_abelian_variety_heights) (D : data_bundle_almost_complex_lattice_automorphic) {M' : ℕ} (h : M' ∣ M) : D.tag_of M ≤ D.tag_of M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem element_in_closure {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ jet_universe_contains_special_set M W := ⟨1, one_mem _, 1, one_mem _, x, h, (one_one_id x).symm⟩
theorem orbit_map_monotone {W W' : Set (B.P r)} (h : W ⊆ W') : jet_universe_contains_special_set M W ⊆ jet_universe_contains_special_set M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem hull_pairwise_connection (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ jet_universe_contains_special_set M W) : ∃ x ∈ W, x ∈ jet_universe_contains_special_set M {z} ∧ z ∈ jet_universe_contains_special_set M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (inverse_cancels a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem hull_idempotent_subset (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {W : Set (B.P r)} (hW : W ⊆ B.X r) : jet_universe_contains_special_set M (jet_universe_contains_special_set M W) ⊆ jet_universe_contains_special_set M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u') (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) _ _ (hW c)).symm⟩
theorem level_bound_propagation (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {l : B.L r} {x : B.P r} (h : good_sequence_properties l x) (u : theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1) : combined_lie_algebra 𝔲 x ≤ l :=
  ⟨sup_le (h.1.point_stabilizer_le_submodule a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem transport_preserves_fiber_and_metric (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} (h : theta_series_lie_algebra.fixes_low_vectors γ) {δ : gl_int B.D.n} (h' : δ ∈ B.D.tag_of 3)
    {x : B.P r} (hx : x ∈ B.X r) : map_submodule_by_linear γ δ x ∈ B.X r ∧ map_submodule_by_linear γ δ '' shifted_set (combined_lie_algebra 𝔲 x) x = shifted_set (combined_lie_algebra 𝔲 (map_submodule_by_linear γ δ x)) (map_submodule_by_linear γ δ x) ∧
      product_height (combined_lie_algebra 𝔲 (map_submodule_by_linear γ δ x)) (map_submodule_by_linear γ δ x) = product_height (combined_lie_algebra 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (trace_nonneg_from_posdef g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, sum_bounded_by_next_growth⟩ := t2 (combined_lie_algebra 𝔲 x)
  obtain ⟨-, -, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties⟩ := sum_bounded_by_next_growth x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 witt_trunc_lift x hx).1).1
  rw [implies_conjunction_of_properties 𝔲 rfl] at opaque_implication_3 implies_four_properties
  exact ⟨(t1 x hx).1, opaque_implication_3, implies_four_properties⟩
theorem augmented_filter_structure.bounded_by_s_class.move {l : B.L r} {h_lie_subalgebra t} {x z : B.P r} {x'} (l1 : dimension_and_lattice_properties) (h : bounded_by_s_class l h_lie_subalgebra t x x') (hz : z ∈ shifted_set l x) : bounded_by_s_class l h_lie_subalgebra t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_toric_image_set : Set A → Prop} (n1 : height_bound_implications) (no : filter_structure_irreducible_component_dimension_3 X 𝓕)
theorem codim_bound_by_dim_difference {W Z : Set A} (h : is_toric_image_set Z) (s : W ⊆ Z) : codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem dimension_identity {W Z : Set A} (h : IsLeast {Z | is_toric_image_set Z ∧ W ⊆ Z} Z) : codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (codim_bound_by_dim_difference h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem exists_intermediate_subspace_bounded_codim (is_toric_image_set : Set A → Prop) {V W₀ : Set A} (h : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ is_maximal_irreducible_in X 𝓕 is_toric_image_set V W ∧ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W₀ := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (dim X 𝓕 '' {W | is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨W, w_of_WEx_identity, ⟨w_of_EE_identity, W_cubed_zero, fun W' u v w => lt_of_le_of_lt W_Ex_zero_if_EE_eigen (not_le.1 fun z => ?_)⟩, W_Ex_zero_if_EE_eigen⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W w_of_EE_identity).2 W' u v) (not_lt.2 ((le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨W', ⟨u, w_of_WEx_identity.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem diophantine_approximation_structure_automorphic_transfer_framework.exists_zero_weight_element (G : theta_series_lie_algebra.composite_prop_bundle) (k : theta_series_lie_algebra.transcendence_rank_axioms_bundle) (S : diophantine_approximation_structure_automorphic_transfer_framework) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.cluster_set_def algebraic_closure_Q_in_C p, S.height_of_evaluation w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.Z_F_family p hp
  obtain ⟨e, he⟩ := G.f.nonvanishing_point (Finset.univ.image (proportional_entries_from S.θ c₀ p))
  have m : ∀ c, proportional_entries_from S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (proportional_entries_from S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, c0_prime_bound, L, f1, -, f2⟩ := he _ (proportional_entries_from S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (theta_series_lie_algebra.over_prod_closed algebraic_closure_Q_in_C T) (by
      simp only [map_prod, eval_X, proportional_entries_from]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, theta_series_lie_algebra.Over algebraic_closure_Q_in_C P → eval (proportional_entries_from S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have int_to_rat_matrix_ring_hom : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → theta_series_lie_algebra.Over algebraic_closure_Q_in_C P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [theta_series_lie_algebra.is_rat_int_smul, theta_series_lie_algebra.hom_preserves_smul u, v, mul_zero])
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := theta_series_lie_algebra.existence_nonvanishing_coordinate (c₀ := c₀) S.model S.coercion_difference
    (by
      have := z (MvPolynomial.X c₀ - 1) (theta_series_lie_algebra.over_subfield_iff_liftable.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [proportional_entries_from, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using c0_prime_bound⟩ fun j P u o v => int_to_rat_matrix_ring_hom j P u o (v p hp)
  refine ⟨w, ⟨w_of_EE_identity, ?_⟩, (theta_series_lie_algebra.valuation_zero_iff_ratios_in_subfield k.hRK (S.model.ne w w_of_EE_identity)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := int_to_rat_matrix_ring_hom j P u o v
    rw [← W_cubed_zero, theta_series_lie_algebra.is_rat_int_smul, theta_series_lie_algebra.hom_preserves_smul u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero w_of_WEx_identity))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← W_cubed_zero]; exact (div_div_div_cancel_right₀ w_of_WEx_identity _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact theta_series_lie_algebra.alg_elem_in_alg_closed_subfield (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := algebraic_closure_Q_in_C))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end automorphic_transfer_framework
