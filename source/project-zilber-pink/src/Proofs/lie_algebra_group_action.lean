import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle)
include G l
theorem group_action_preserves_subset {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r := by
  rw [(G.f.gram_det_bounds (g + r)).1]; exact ((l.complex_conjugation_axioms_2 g r T hT).2.2.2 _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ h).1).1
theorem action_composition_group_action_height_bounds_2 {γ δ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    multiplicative_action_instance (δ * γ).1 T = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 T) := by
  simp only [(G.f.gram_det_bounds (g + r)).1, int_to_rat_mul]
  exact ((l.complex_conjugation_axioms_2 g r T hT).2.2.2 _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ h).1).2.2 _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 δ h').1
omit G in
theorem units_mul {γ δ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) : fixes_low_vectors (γ * δ) :=
  let ⟨P, hP⟩ := (l.symplectic_embedding_axioms_2 g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem units_inv {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : fixes_low_vectors γ⁻¹ :=
  let ⟨P, hP⟩ := (l.symplectic_embedding_axioms_2 g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem bounded_element_satisfies_condition {M : ℕ} {γ : multiplicative_submultiplicative (g + r)} (h : γ ∈ star_preserves_lie_bracket g r M) : fixes_low_vectors γ :=
  let ⟨P, hP⟩ := (l.symplectic_embedding_axioms_2 g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem action_inv_right {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance γ⁻¹.1 (multiplicative_action_instance γ.1 T) = T := by
  rw [← action_composition_group_action_height_bounds_2 G l h (units_inv l h) hT, inv_mul_cancel, gl_rep_one]
omit l in
theorem exists_equivariant_conjugate (γ : multiplicative_submultiplicative (g + r)) (𝔩 : Lie (g + r)) : ∃ coset_elem, compatible_data (omega_is_good γ.1) 𝔩 coset_elem :=
  (G.f.equivariance_axiom (g + r) _ ((G.f.gram_det_bounds (g + r)).2.1 γ).1).1 𝔩
theorem approx_trace_zero {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {𝔩 coset_elem : Lie (g + r)} (c : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) :
    (∀ N, spectral_gap_data 𝔩 N → spectral_gap_data coset_elem N) ∧ (∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔩 → pair_well_formed g 𝔲 ≤ coset_elem) ∧ ∀ T ∈ extended_siegel_domain g r, (compatible_tau_lie 𝔩 T → compatible_tau_lie coset_elem (multiplicative_action_instance γ.1 T)) ∧
      (good_sequence_properties 𝔩 T → good_sequence_properties coset_elem (multiplicative_action_instance γ.1 T)) ∧ multiplicative_action_instance γ.1 '' shifted_set 𝔩 T = shifted_set coset_elem (multiplicative_action_instance γ.1 T) ∧ product_height coset_elem (multiplicative_action_instance γ.1 T) = product_height 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.h_symplectic_axioms g r _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ h).1
  have e : multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) := funext ((G.f.gram_det_bounds (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (divisibility_symmetry γ c A).2 (hu ((divisibility_symmetry γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem subalgebra_action_compatibility {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) (𝔲 : Sub r) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    compatible_data (omega_is_good γ.1) (combined_lie_algebra 𝔲 T) (combined_lie_algebra 𝔲 (multiplicative_action_instance γ.1 T)) := by
  rw [(G.f.gram_det_bounds (g + r)).1]; exact (l.h_symplectic_axioms g r _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem cell_lifting_data.theta_equivariance {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {γ : multiplicative_submultiplicative (g + r)} (h : γ ∈ star_preserves_lie_bracket g r M) {T : triplet_structure (g + r)}
    (hT : T ∈ extended_siegel_domain g r) : valid_params_probabilistic_independence_bounds (D.θ T) (D.θ (multiplicative_action_instance γ.1 T)) :=
  (D.sep T hT _ (group_action_preserves_subset G l (bounded_element_satisfies_condition l h) hT)).2 ⟨γ, h, T, y_in _ hT, rfl⟩
omit G in
theorem good_sequence_properties.top_divides_y0 {𝔥 : Lie (g + r)} {T : triplet_structure (g + r)} (h : good_sequence_properties 𝔥 T) : compatible_tau_lie 𝔥 T := (((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem good_sequence_properties.rank_formula_two_times_dim {𝔥 : Lie (g + r)} {T T' : triplet_structure (g + r)} (h : good_sequence_properties 𝔥 T) (h' : good_sequence_properties 𝔥 T') : product_height 𝔥 T' = product_height 𝔥 T :=
  ((l.orbit_topology g r 𝔥 T (h.top_divides_y0 l)).2.1 T' (h.kernel_membership_iff_stability.2 h')).2.2
omit G in
theorem good_sequence_properties.point_stabilizer_le_submodule {𝔥 : Lie (g + r)} {T : triplet_structure (g + r)} (h : good_sequence_properties 𝔥 T) : minimal_sub_object T ≤ 𝔥 := ((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem good_sequence_properties.weight_meets_normalizer {𝔮 𝔟 : Lie (g + r)} {T : triplet_structure (g + r)} (h : good_sequence_properties 𝔮 T) (hb : compatible_tau_lie 𝔟 T) : good_sequence_properties (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).1.up (le_inf (h.point_stabilizer_le_submodule l) ((((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem weight_meet_inequality {𝔩 𝔨 : Lie (g + r)} {T : triplet_structure (g + r)} (h : compatible_tau_lie 𝔩 T) (h' : compatible_tau_lie 𝔨 T) (s : shifted_set 𝔩 T ⊆ shifted_set 𝔨 T) :
    product_height 𝔩 T ≤ product_height (𝔩 ⊓ 𝔨) T := ((l.orbit_topology g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem finite_decomposition_existence {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : triplet_structure (g + r)} (h₀ : good_sequence_properties 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀), ∀ 𝔫, compatible_tau_lie 𝔫 p → spectral_gap_data 𝔫 N → ∃ exponential_size_witness ∈ 𝒩, ∃ γ ∈ star_preserves_lie_bracket g r M, good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 p) ∧
      compatible_tau_lie exponential_size_witness (multiplicative_action_instance γ.1 p) ∧ shifted_set exponential_size_witness (multiplicative_action_instance γ.1 p) = multiplicative_action_instance γ.1 '' shifted_set 𝔫 p ∧ ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔫 → pair_well_formed g 𝔲 ≤ exponential_size_witness := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.approx_eigen_valuation g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.approx_eigen_valuation g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := graded_alg_hom_iterated.fin
  choose matrix_conjugate hcj using exists_equivariant_conjugate (g := g) (r := r) G
  let dl : Lie (g + r) × multiplicative_submultiplicative (g + r) → multiplicative_submultiplicative (g + r) := fun x =>
    if h : ∃ δ, fixes_low_vectors δ ∧ x.2⁻¹ * δ ∈ star_preserves_lie_bracket g r M ∧ compatible_data (omega_is_good δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × multiplicative_submultiplicative (g + r)) × Lie (g + r) => matrix_conjugate (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := bounded_element_satisfies_condition l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : fixes_low_vectors (δ * γ₁⁻¹) := units_mul l hδ (units_inv l i₁)
  have h_lam_eq_3 : multiplicative_action_instance (δ * γ₁⁻¹).1 (multiplicative_action_instance γ₁.1 T) = multiplicative_action_instance δ.1 T := by
    rw [action_composition_group_action_height_bounds_2 G l (units_inv l i₁) hδ hn.1, action_inv_right G l i₁ hT.1]
  have diagonal_torus_element_root_group_frobenius := approx_trace_zero G l hδ (hcj δ 𝔮)
  have val_in_ring_of_int := (diagonal_torus_element_root_group_frobenius.2.2 T hT.1).2.1 (h₀.kernel_membership_iff_stability.1 hT)
  have map_int_poly_to_rat := (hN _ _ hr (counting_function_monotone_in_k (diagonal_torus_element_root_group_frobenius.1 _ hN₀) (le_max_right _ _))).1 val_in_ring_of_int
  have mk_indexed_function := approx_trace_zero G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, shift_two, -⟩ := mk_indexed_function.2.2 _ hn.1
  rw [h_lam_eq_3] at n1 shift_two
  obtain ⟨𝔩, weight_div_mul_left, -, coordinate_cell, wl, ul⟩ := (hN _ _ hr (counting_function_monotone_in_k (mk_indexed_function.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', fixes_low_vectors δ' ∧ γ'⁻¹ * δ' ∈ star_preserves_lie_bracket g r M ∧ compatible_data (omega_is_good δ'.1) 𝔮 (matrix_conjugate δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (matrix_conjugate δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (matrix_conjugate δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := units_inv l d1
  have e1 : multiplicative_action_instance (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (multiplicative_action_instance γ₁.1 T) = multiplicative_action_instance δ₀⁻¹.1 (multiplicative_action_instance δ.1 T) := by rw [action_composition_group_action_height_bounds_2 G l hε i0 hn.1, h_lam_eq_3]
  have drop_prefix_x := approx_trace_zero G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨matrix_conjugate δ₀⁻¹ 𝔩, ⟨((matrix_conjugate δ 𝔮, γ'), 𝔩), ⟨⟨map_int_poly_to_rat, hγ'⟩, weight_div_mul_left⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((approx_trace_zero G l i0 (divisibility_symmetry δ₀ d3)).2.2 _ val_in_ring_of_int.1).2.1 val_in_ring_of_int
  · rw [e1]; exact (drop_prefix_x.2.2 _ val_in_ring_of_int.1).1 coordinate_cell
  · rw [e1, ← (drop_prefix_x.2.2 _ val_in_ring_of_int.1).2.2.1, wl, ← shift_two, Set.image_image]
    exact Set.image_congr fun x hx => (action_composition_group_action_height_bounds_2 G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => drop_prefix_x.2.1 𝔲 (ul 𝔲 (mk_indexed_function.2.1 𝔲 hu))
end

namespace cell_lifting_data
variable {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → triplet_structure (g + r)} {q q' : triplet_structure (g + r)}
theorem spectrum_ncard {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem structure_good_function.congr (h : D.structure_good_function K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.unit_avoidance_subset K (p m) ∧ p m ∈ D.unit_avoidance_subset K (a m)) :
    D.structure_good_function K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem structure_good_function.up (h : D.structure_good_function K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.unit_avoidance_subset K q ∧ p m ∈ D.unit_avoidance_subset K (a m)) :
    D.structure_good_function K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem structure_good_function.theta_proportionality (h : D.structure_good_function K 𝒰 p q) (hq : q' ∈ extended_siegel_domain g r) (e : valid_params_probabilistic_independence_bounds (D.θ q) (D.θ q')) : D.structure_good_function K 𝒰 p q' :=
  ⟨hq, fun f hf => (relation_at_zero hf e).trans (h.2 f hf)⟩
theorem structure_good_function.sign_type_product_evaluation (h : D.structure_good_function K 𝒰 p q) (h' : D.structure_good_function K 𝒰 p q') : D.unit_avoidance_subset K q' = D.unit_avoidance_subset K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem structure_good_function.lift_zero_mem (h : D.structure_good_function K 𝒰 p q) {V : Set (triplet_structure (g + r))} (hV : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem structure_good_function.teichmuller_downward (h : D.structure_good_function K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.structure_good_function E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (equivalence_class_monotone_in_K _ hE hf)⟩
abbrev Spec (D : cell_lifting_data g r M 𝔲) : Prop := F.Spec (extended_siegel_domain g r) D.θ D.is_toric_image_set D.closure_transfer_across_spans D.bound_predicate (ex (1 / (2 * M ^ 2)))
abbrev good_dim (D : cell_lifting_data g r M 𝔲) (W : Set (triplet_structure (g + r))) : ℕ := F.dim (extended_siegel_domain g r) D.theta_specialization W
def polynomial_data_structure (D : cell_lifting_data g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, good_sequence_properties 𝔥 T → pair_well_formed g 𝔲 ≤ 𝔥 →
  F.dim (extended_siegel_domain g r) D.theta_specialization (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) + Module.finrank ℚ 𝔲 = product_height 𝔥 T
theorem dimension_identity (G : composite_prop_bundle) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    D.specialized_invariant_int (D.unit_avoidance_subset K T) = D.good_dim (D.closure_transfer_across_spans T) - D.good_dim (D.unit_avoidance_subset K T) :=
  ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (element_in_own_fiber _ _ hT) subset_rfl
theorem degree_plus_finrank_identity_for_torus (l : symplectic_orbit_axioms_bundle) (ha : D.polynomial_data_structure) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    D.good_dim (D.closure_transfer_across_spans T) + Module.finrank ℚ 𝔲 = product_height (combined_lie_algebra 𝔲 T) T :=
  ha.2 _ T (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem bdd_above_implies (G : composite_prop_bundle) (D : cell_lifting_data g r M 𝔲) : F.filter_structure_irreducible_component_dimension_3 (extended_siegel_domain g r) D.theta_specialization := (G.f.dimension_equals_height _ _ _ D.θ D.𝒯 D.model).1
theorem degree_monotone_in_subset (G : composite_prop_bundle) (D : cell_lifting_data g r M 𝔲) {W W' : Set (triplet_structure (g + r))} (h : W ⊆ W') : D.good_dim W ≤ D.good_dim W' :=
  (G.f.height_bound_implies_2 _ _ _ (D.bdd_above_implies G)).2.2.2.1 W W' h
theorem spec_gives_finite_vanishing (G : composite_prop_bundle) (hs : D.Spec) {S : Set (triplet_structure (g + r))} (h : D.is_toric_image_set S) :
    F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ F.algebraic_closure_Q_in_C) S :=
  ((G.f.valuation_bounds_3 _ _ (extended_siegel_domain g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end cell_lifting_data

theorem exists_finite_subset_vanishing {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.filter_structure_irreducible_component_dimension_3 X (F.theta_specialization θ)) {K : Set ℂ} {V : Set A}
    (hV : F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (equivalence_class_monotone_in_K θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem ratio_in_field_under_equivalence {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.filtered_module_data X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.algebraic_closure_Q_in_C) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.algebraic_closure_Q_in_C := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact alg_closure_galois_stable σ (hp c₀ i)

theorem limit_product_of_sums {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : limit_point_condition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    limit_point_condition K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.bind_2 (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (over_X K _).mul (over_X K _)
theorem eval_homogeneous_scaling_theta_series_lie_algebra_2 {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← hom_preserves_smul h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end theta_series_lie_algebra
