import Proofs.indexed_bundle_construction
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.indexed_bundle_construction

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

structure opaque_structure (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (S : Γ.P → hyperbolic_graph_data) (D : ∀ π x, geometric_setup_linear_recurrence_and_polynomial_bounds ℂ (C π x).K (S π)) :
    Prop where
  shape : admissible_growth S
  P_pair_one_u : frame_data_structure_transcendence_main_implications Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : is_section_with_fiber Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : is_section_with_fiber Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : bounded_and_interpolates_with_type Γ C (fun π => Fin (S π).g × graded_index_type (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : bounded_and_interpolates_with_type Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : bounded_and_interpolates_with_type Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : vanishes_with_type Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : vanishes_with_type Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : vanishes_with_type Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {S : Γ.P → hyperbolic_graph_data} {D : ∀ π x, geometric_setup_linear_recurrence_and_polynomial_bounds ℂ (C π x).K (S π)}

theorem pullback_preserves_core_condition {X s b} (h : frame_data_structure_transcendence_main_implications Γ C X s b) (ρ : Hom Γ' Γ) : frame_data_structure_transcendence_main_implications Γ' (ρ.pull_2 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.chain_from_atTop_convergence, h.adjoin_element_of_sequence.pull ρ⟩

theorem opaque_structure.pull (h : opaque_structure Γ C S D) (ρ : Hom Γ' Γ) :
    opaque_structure Γ' (ρ.pull_2 C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.chain_from_atTop_convergence, pullback_preserves_core_condition h.P_pair_one_u ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem opaque_structure.transition_coefficient_transition_coefficients (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (h : opaque_structure Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ weight_set (S π).n₀ (S π).n₁) :
    is_section_with_fiber Γ (fun π => gl_index_type (S π) (w π)) fun π x t => exponential_weight_set (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (perturbation_weight.pl.val (h.P_pair_one_u.cur.pull ρ) (h.Q.forget_2 ρ fun π => (j π).2.2)
    (h.G.forget_2 ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem product_section_from_components (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (h : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : vanishes_with_type Γ C (fun π => Fin (M π)) Q)
    (hf : bounded_and_interpolates_with_type Γ C (fun π => Fin (r π)) f) :
    is_section_with_fiber Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => exponential_weight_set (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (perturbation_weight.pl.val (h.pull ρ) (hQ.forget_2 ρ fun π => (j π).2) (hf.forget_2 ρ fun π => (j π).1) :)

theorem submatrix_determinant_nonvanishing (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) {r M : Γ.P → ℕ} (hr : admissible_growth r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : is_section_with_fiber Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    norm_decomposition Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (perturbation_weight.defs.h_defs_field (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((uniform_measure_bound.fin hr).finprod_2 (.fin hr)) fun _ ρ j => perturbation_weight.cutoff_function_def.eq (h.forget_2 ρ fun π => ((j π).1, σ _ (j π).2))
      (perturbation_weight.cutoff_function_def.ite (perturbation_weight.defs.pure fun π => (j π).1 = (j π).2) perturbation_weight.cutoff_function_def.one perturbation_weight.cutoff_function_def.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem opaque_structure.diagonal_entry_nonvanishing (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (h : opaque_structure Γ C S D) : norm_decomposition Γ fun π x => (D π x).frame_data_conditions := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := closure_and_parts h.shape
  have hE := h.transition_coefficient_transition_coefficients perturbation_weight (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (weight_ge_two _ _).2.2.2.2
  have finrank_eigenspace_bound_and_ker_condition : admissible_growth fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := dim_of_bounded_functions g (by fun_prop)
  have c1 : norm_decomposition Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    perturbation_weight.defs.h_defs_field (.fin g) fun _ ρ j => perturbation_weight.cutoff_function_def.ne (h.q.forget_2 ρ j) perturbation_weight.cutoff_function_def.zero
  have c2 : norm_decomposition Γ fun π x => ∀ ν, (((D π x).stab_sup_pi ν).E.submatrix id (S π).σ).det ≠ 0 :=
    perturbation_weight.defs.h_defs_field (.fin g) fun _ ρ j => perturbation_weight.cutoff_function_def.ne (perturbation_weight.cutoff_function_def.det (finrank_eigenspace_bound_and_ker_condition.comp ρ.chain_from_atTop_convergence) (.intro fun _ ρ' i =>
      ((hE.pull ρ).forget_2 ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) perturbation_weight.cutoff_function_def.zero
  have matrix_divisibility_implies_subspace_preservation : norm_decomposition Γ fun π x => ∀ t : Fin (S π).g × weight_set (S π).n₀ (S π).n₁,
      dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (D π x).X t.2 ((D π x).G t.1 t.2) :=
    perturbation_weight.defs.h_defs_field ((uniform_measure_bound.fin g).finprod_2 (pointwise_bounded _ _)) fun _ ρ j =>
      have hw := bounded_element_of_bounded_set (n₀.comp ρ.chain_from_atTop_convergence) (n₁.comp ρ.chain_from_atTop_convergence) fun π => (j π).2.2
      wl.basis (pullback_preserves_core_condition h.P_pair_one_u ρ) hw (dim_of_bounded_functions (g.comp ρ.chain_from_atTop_convergence) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).forget_2 ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := perturbation_weight.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (perturbation_weight.pl.genus_2 h.P_pair_one_u.cur g) <| d.and (wl.branch h.P_pair_one_u) <|
    d.and (d.and (wl.clamped_quantized_step h.P_pair_one_u L M h.Q) <| d.and (wl.clamped_quantized_step h.P_pair_one_u L' M' h.Q') (wl.clamped_quantized_step h.P_pair_one_u L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.submodule_family_from_aux (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.P_pair_one_u L) <|
      d.and (wl.submodule_family_from_aux (w := fun π => (S π).m) h.P_pair_one_u L') (wl.submodule_family_from_aux (w := fun _ => 1) h.P_pair_one_u L₁)) <|
    d.and (d.and c1 <| d.and c2 matrix_divisibility_implies_subspace_preservation) <|
    d.and (d.and (wl.basis h.P_pair_one_u m (dim_of_bounded_functions g m) h.f) (wl.basis h.P_pair_one_u (.const 1) g h.f₁)) <|
    d.and (submatrix_determinant_nonvanishing perturbation_weight (dim_of_bounded_functions g m) (product_section_from_components perturbation_weight h.P_pair_one_u.cur h.Q' h.f) fun π => (S π).σ')
      (submatrix_determinant_nonvanishing perturbation_weight g (product_section_from_components perturbation_weight h.P_pair_one_u.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.genus_2, o.branch, o.clamped_quantized_step, o.submodule_family_from_aux, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨reduction_coordinate_height_dichotomy.1 ν, reduction_coordinate_height_dichotomy.2.1 ν, fun w hw => reduction_coordinate_height_dichotomy.2.2 (ν, ⟨w, hw⟩)⟩, h7, z_sub_x_ne_zero⟩⟩

theorem opaque_structure.mv_polynomial_var_image (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (h : opaque_structure Γ C S D) (ok : ∀ π x, (D π x).frame_data_conditions) :
    is_section_with_fiber Γ (fun π => configuration_type_transcendence_size_parameter_2 (S π)) fun π x => mv_polynomial_var_image (D π x).color_count := by
  have w (π) := weight_ge_two (S π).n₀ (S π).n₁
  have hB : is_section_with_fiber Γ (fun π => gl_index_type (S π) (S π).n₀) fun π x t => ((D π x).stab_sup_pi t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (perturbation_weight.pl.val (h.P_pair_one_u.cur.pull ρ) (h.Q.forget_2 ρ fun π => (j π).2.2) (perturbation_weight.fn.shift_deriv
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.P_pair_one_u.cur.pull ρ) (h.P_pair_one_u.x.pull ρ)
      (h.G.forget_2 ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : is_section_with_fiber Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).stab_sup_pi t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (pullback_preserves_core_condition h.P_pair_one_u ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).forget_2 ρ' fun π => ((j _).2.1, i π) :))
      (h.G.forget_2 ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : vanishes_with_type Γ C (fun π => Fin (M π)) Q) :
      is_section_with_fiber Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (perturbation_weight.pl.val (h.P_pair_one_u.cur.pull ρ) (hQ.forget_2 ρ j) (h.P_pair_one_u.x.pull ρ) :)
  have t := perturbation_weight.cutoff_function_def
  exact (t.elim (t.elim h.q <| t.elim (h.transition_coefficient_transition_coefficients perturbation_weight _ fun π => (w π).1) <| t.elim (h.transition_coefficient_transition_coefficients perturbation_weight _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.transition_coefficient_transition_coefficients perturbation_weight _ fun π => (w π).2.2.1) <| t.elim (h.transition_coefficient_transition_coefficients perturbation_weight _ fun π => (w π).2.2.2.1) <|
    t.elim (h.transition_coefficient_transition_coefficients perturbation_weight _ fun π => (w π).2.2.2.2) hp) <| t.elim h.P_pair_one_u.adjoin_element_of_sequence <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (product_section_from_components perturbation_weight h.P_pair_one_u.cur h.Q' h.f)
      (product_section_from_components perturbation_weight h.P_pair_one_u.cur h.Q₁ h.f₁) :)

theorem opaque_structure.both (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (h : opaque_structure Γ C S D) {t} (ht : is_section_with_fiber Γ (fun π => configuration_type_transcendence_size_parameter_2 (S π)) t) :
    norm_decomposition Γ fun π x => (D π x).frame_data_conditions ∧ t π x = indexed_bundle_construction.mv_polynomial_var_image (D π x).color_count :=
  perturbation_weight.defs.h_greedy_fix (h.diagonal_entry_nonvanishing perturbation_weight wl) fun _ ρ ok => (perturbation_weight.defs.h_defs_field (type_nonempty_indexed_bundle_construction_2 (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = indexed_bundle_construction.mv_polynomial_var_image (D (ρ.par π) (ρ.pt x)).color_count i) fun _ ρ' j =>
      perturbation_weight.cutoff_function_def.eq ((ht.pull ρ).forget_2 ρ' j) (((h.pull ρ).mv_polynomial_var_image perturbation_weight wl ok).forget_2 ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → independent_pair_structure (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → configuration_type_transcendence_size_parameter_2 (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem section_to_fin_index (hc : is_section_with_fiber Γ (fun π => independent_pair_structure (S π) (n π)) c) :
    is_section_with_fiber Γ (fun π => Fin (S π).s) fun π x => adjoin_element_of_sequence (c π x) :=
  .intro fun _ ρ j => (hc.forget_2 ρ fun π => .inr (.inl (j π)) :)

theorem section_to_product_fin_index (hc : is_section_with_fiber Γ (fun π => independent_pair_structure (S π) (n π)) c) :
    is_section_with_fiber Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => extract_r_s_component (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.forget_2 ρ fun π => .inr (.inr (.inl (j π))) :)

theorem construct_data (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hS : admissible_growth S) (hc : is_section_with_fiber Γ (fun π => independent_pair_structure (S π) (n π)) c)
    (hX : bounded_and_interpolates Γ C fun π x => (X π x).x)
    (he : bounded_and_interpolates_with_type Γ C (fun π => graded_index_type (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : bounded_and_interpolates_with_type Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : vanishes_with_type Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    opaque_structure Γ C S fun π x => build_structured_object (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := closure_and_parts hS
  refine ⟨hS, ⟨hC, hX, p.s, section_to_fin_index hc⟩, section_to_product_fin_index hc,
    .intro fun _ ρ j => (hc.forget_2 ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.forget_2 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.forget_2 ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.forget_2 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.forget_2 ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.forget_2 ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := bounded_element_of_bounded_set (p.n₀.comp ρ.chain_from_atTop_convergence) (p.n₁.comp ρ.chain_from_atTop_convergence) fun π => (j π).2.1.2
  refine (perturbation_weight.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (dim_of_bounded_functions (p.g.comp ρ.chain_from_atTop_convergence) hw))
    (.intro fun _ ρ' i => (perturbation_weight.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).forget_2 ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).forget_2 ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [build_structured_object, image_subalgebra_adjoin, dite_eq_left (j π).2.1.2]

theorem core_nonvanishing_indexed_bundle_construction (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hS : admissible_growth S) (hc : is_section_with_fiber Γ (fun π => independent_pair_structure (S π) (n π)) c)
    (ht : is_section_with_fiber Γ (fun π => configuration_type_transcendence_size_parameter_2 (S π)) t) (hX : bounded_and_interpolates Γ C fun π x => (X π x).x)
    (he : bounded_and_interpolates_with_type Γ C (fun π => graded_index_type (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    norm_decomposition Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := closure_and_parts hS
  obtain ⟨d, specialized_dimension, hd⟩ := hX.1
  refine perturbation_weight.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => perturbation_weight.pl.ex (hC.pull ρ) (((uniform_measure_bound.fin M).growth_bound_finset_sum ((uniform_measure_bound.fin M').growth_bound_finset_sum (.fin M₁))).comp ρ.chain_from_atTop_convergence)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : element_degree_as_nat ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (perturbation_weight.form ℂ (C π x).K).form (X π x) w
    rw [o.genus_2] at h3
    rintro (i | i)
    · exact (h3 _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((construct_data (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) perturbation_weight ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.chain_from_atTop_convergence).comp ρ'.chain_from_atTop_convergence) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both perturbation_weight wl ((ht.pull ρ).pull ρ') :)

theorem nonvanishing_indexed_bundle_construction (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hS : admissible_growth S) (hn : admissible_growth n)
    (hc : is_section_with_fiber Γ (fun π => independent_pair_structure (S π) (n π)) c) (ht : is_section_with_fiber Γ (fun π => configuration_type_transcendence_size_parameter_2 (S π)) t) :
    norm_decomposition Γ fun π x => is_pull_family (c π x) (t π x) (C π x).z := by
  have p := closure_and_parts hS
  refine perturbation_weight.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.forget_2 ρ fun π => .inl (j π) :)))
    ((wl.forcing_parametrized_solution_with_property (R := fun π x X f => Core (c π x) X (local_data_update f) (t π x)) hC p.s (section_to_fin_index hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [core_invariant_under_extension])
  exact (core_nonvanishing_indexed_bundle_construction (X := X) (e := e) perturbation_weight wl (hC.pull ρ) (hS.comp ρ.chain_from_atTop_convergence) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [core_invariant_under_extension]

end bounded_height_framework.algebraic_independence_bounding.indexed_bundle_construction
