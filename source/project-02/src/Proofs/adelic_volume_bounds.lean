import Proofs.nonarchimedean_valuation_frame
import Proofs.scheme_valuation_conclusion

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure

open Module reduced_basis_valuation binary_tree ultraproduct_transfer_framework matrix_step_function_data_structure special_subvariety_dynamical_conjectures Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem frame_data_structure_frame_volume_and_valuation_bounds.pushforward_preserves (sp : ultraproduct_transfer_framework.entropy_admissibility) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [alg_closed_char_zero_with_transcendental_ext k₀ F₀]
    [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : structure_good_function U φ Φ) {σ : ∀ i, valuation_subring_data_reduced_basis_valuation k₀ F₀ → valuation_subring_data_reduced_basis_valuation k (F i)}
    (hσ : ideal_transfer_structure U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : frame_data_structure_frame_volume_and_valuation_bounds k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.frame_data_conditions N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).frame_data_conditions N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).local_factor_poly = D.local_factor_poly.map (φ i) := by
  have instance_schmidt_bass_valuation_theory_3 (w) := (sp.triple_from_pair I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.genus_2 ▸ h.two)
  filter_upwards [eventually_commutes_with_map hσ D.Q D.f₁, eventually_commutes_with_map hσ D.Q D.f₂, eventually_commutes_with_map hσ D.Q D.p, eventually_commutes_with_map hσ D.Q fun j => D.X.D (D.p j),
    eventually_commutes_with_map hσ D.Q D.q, eventually_eval_commutes_with_sigma hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.conn_near_roots I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    eventually_range_preserved sp hl hσ hX h.clamped_quantized_step, eventually_constant_main_conjecture_and_valuation_frame sp hl hX, instance_schmidt_bass_valuation_theory_3 1 (by omega) _ _ h.one, instance_schmidt_bass_valuation_theory_3 2 (by omega) _ _ h.quadratic_poly_def,
    instance_schmidt_bass_valuation_theory_3 7 (by omega) _ _ h.p, instance_schmidt_bass_valuation_theory_3 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result_2 hd_one_one h12 h13 one_minus_s_sq h_pow_le_3 pow_k_eq_16
  simp only [← h7, (X i).hD, mul_one] at z_sub_x_ne_zero
  refine ⟨⟨h.two, h_sub_ne_zero.trans h.genus_2, eval_sum_result_2.mpr h.branch, hd_one_one, ?_, h13, one_minus_s_sq, h_pow_le_3, pow_k_eq_16⟩, ?_⟩
  · have := h.submodule_family_from_aux
    simp only [approximation_conditions_one_point_action_gl_transform, ← h12] at this
    exact this
  · simp only [frame_data_structure_frame_volume_and_valuation_bounds.local_factor_poly, frame_data_structure_frame_volume_and_valuation_bounds.push, matrix_system_data.map, h1, h2, h3, h5, reduction_coordinate_height_dichotomy, z_sub_x_ne_zero, h4]

def adelic_volume_condition (Z : Finset dual_algebraic_closure_Q) (y : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ) (V : ℝ) : Prop := main_approximation_theorem.universally_over_number_fields fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, is_rational_over E a) → finite_support_adelic_weight T y ∧ T.sum_phi y = finrank ℚ E * V

section zeta_function_structure

variable (cartan_element_bracket_action : binary_tree.entropy_admissibility) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → dual_algebraic_closure_Q} {κ : Type} [Finite κ] {a : κ → K} (hφ : almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => dual_algebraic_closure_Q) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include cartan_element_bracket_action hφ ha

theorem adelic_volume_exists_uf {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : is_log_ratio_of_suprema ⊤ f) : ∀ᶠ i in U, ∃ Z V, adelic_volume_condition Z (fun v => f ⟨dual_algebraic_closure_Q, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [cartan_element_bracket_action.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' morphism_evaluation_at_points => hi E T' fun c hc => morphism_evaluation_at_points _ (Finset.mem_image_of_mem _ hc)⟩

theorem adelic_linear_combination_bound (ad : combined_axioms_bundle) (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (value_group_s : adelic_height_axioms) {f₁ f₂ f₃ : valuation_data_valuation_norm_height_bounds K → ℝ} (h₁ : is_log_ratio_of_suprema ⊤ f₁)
    (h₂ : is_log_ratio_of_suprema ⊤ f₂) (h₃ : is_log_ratio_of_suprema ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * step_mean (fun b : ring_hom_data L t => f₁ ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) + n₂ * step_mean (fun b : ring_hom_data L t => f₂ ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) +
        n₃ * step_mean fun b : ring_hom_data L t => f₃ ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, adelic_volume_condition Z₁ (fun v => f₁ ⟨dual_algebraic_closure_Q, φ i, v⟩) V₁ →
      adelic_volume_condition Z₂ (fun v => f₂ ⟨dual_algebraic_closure_Q, φ i, v⟩) V₂ → adelic_volume_condition Z₃ (fun v => f₃ ⟨dual_algebraic_closure_Q, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := cartan_element_bracket_action.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := cartan_element_bracket_action.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).integral_axioms_2
      have pointwise_sum_lift := (cartan_element_bracket_action.local_existence_main K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (pointwise_sum_lift _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (pointwise_sum_lift _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (pointwise_sum_lift _ (tr.int _ n₁ h₁)) (pointwise_sum_lift _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (pointwise_sum_lift _ h₁))
        (m.smul n₂ _ (pointwise_sum_lift _ h₂)))) (m.smul n₃ _ (pointwise_sum_lift _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, morphism_evaluation_at_points⟩ := number_field_finite_subset_range hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := value_group_s E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => morphism_evaluation_at_points x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => morphism_evaluation_at_points x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => morphism_evaluation_at_points x (by simp [hx])
  have h1 := (hi E T fun c hc => morphism_evaluation_at_points _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end zeta_function_structure

theorem finite_place_sum_le_degree {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E)
    {y : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ} (h : finite_support_adelic_weight T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.sum_phi y := by
  rw [Ext.sum_phi, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v frame_derivative_formula =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr frame_derivative_formula))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def main_conjunction_structure (g N : ℕ) {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) (b : Fin s → dual_algebraic_closure_Q) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset dual_algebraic_closure_Q), bounded_by_Q X b N 1 V₁ ∧ bounded_by_Q X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, is_rational_over E a) →
        (∀ v ∈ S, thin_condition g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem main_conjunction_structure.mono {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {X : Frame dual_algebraic_closure_Q K} {b : Fin s → dual_algebraic_closure_Q} {A A' : ℝ}
    (h : main_conjunction_structure g N X b A) (hA : A ≤ A') : main_conjunction_structure g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure data_bundle_height_bound_main_theorems (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F dual_algebraic_closure_Q]
  [i₃ : Field K]
  [i₄ : Algebra dual_algebraic_closure_Q K]
  [i₅ : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
  C : integral_data F K n
  X : Frame dual_algebraic_closure_Q K
  b : Fin s → dual_algebraic_closure_Q
  e : ∀ w, Fin (dim g w) → K
  fixed : frame_branch_basis_condition g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] data_bundle_height_bound_main_theorems.i₁ data_bundle_height_bound_main_theorems.i₂ data_bundle_height_bound_main_theorems.i₃ data_bundle_height_bound_main_theorems.i₄ data_bundle_height_bound_main_theorems.i₅

variable {n : ℕ} {A₀ : ℝ}

def data_bundle_height_bound_main_theorems.a (c : data_bundle_height_bound_main_theorems g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → dual_algebraic_closure_Q :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : main_prop_structure) (no : coordinate_jacobian_bound) (twisted_sum_map : Val.entropy_admissibility) (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (cartan_element_bracket_action : binary_tree.entropy_admissibility) (sp : ultraproduct_transfer_framework.entropy_admissibility)
  (h_proj_omega : norm_compatibility_property) (frobenius_twist_def : height_degree_inequality) (torsion_implies_linear_action : frame_span_condition) (scaled_chain_ratio_function : index_type_resolution_approximation_system)
include k no twisted_sum_map hp cartan_element_bracket_action sp h_proj_omega frobenius_twist_def torsion_implies_linear_action scaled_chain_ratio_function

theorem limit_bound_quadratic (U : Ultrafilter ℕ) (c : ℕ → data_bundle_height_bound_main_theorems g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, main_conjunction_structure g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := final_result_implies_prop_h k.def_X twisted_sum_map.index_indicator
  have proj_omega_action := lattice_axioms_imply_valuation_lift k.def_X twisted_sum_map.entropy_admissibility_2 re (lattice_reduction_implies_frame_valuation_bound k.def_X twisted_sum_map re)
    (implies_to_holds k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula (valuation_extension_implies_schmidt_subspace twisted_sum_map.poly) re)
  have value_group_s := valuation_lift_implies_adelic_height twisted_sum_map.entropy_admissibility_2 hp
  have scaled_lift_vector_extended_scheme_cofinal_bounds := prop_a11_holds k.def_X twisted_sum_map.index_indicator cartan_element_bracket_action.row_at_label
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.sieve_bilinear_field ℕ U dual_algebraic_closure_Q (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.half_module) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := box_surjective μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := alg_closed_char_zero_with_transcendental_ext.h_alg_closed F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := opaque_prop_a4_holds k.def_X sp (prop_chain_b cartan_element_bracket_action.row_at_label (opaque_theorem_instance_2 k.def_X twisted_sum_map.index_indicator re)
    (opaque_implication_chain_3 k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula re)) ℕ U k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties ℕ U k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := main_result_93 k.def_X twisted_sum_map.index_indicator k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := exists_power_basis sp X₀ hf.genus_2 hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, term_zicxtc⟩ := hw 17 (by omega)
  let D : frame_data_structure_frame_volume_and_valuation_bounds k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.frame_data_conditions (33 * N ^ 2) := ⟨hf.low.1, hf.genus_2, hf.branch, hQ,
    le_trans (existence_bound_main_conjecture_and_valuation_frame hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, term_zicxtc⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.local_factor_poly.map_filter_convergence cartan_element_bracket_action (prop_a1_main_theorem cartan_element_bracket_action (master_properties_imply_boundedness_under_galois cartan_element_bracket_action))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : transcendental_extension_setup L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : alg_closed_char_zero_with_transcendental_ext Ω F) (D' : frame_data_structure_frame_volume_and_valuation_bounds Ω F g s M), D'.frame_data_conditions (33 * N ^ 2) ∧
        D'.local_factor_poly = D.local_factor_poly.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (frame_data_structure_frame_volume_and_valuation_bounds.pushforward_preserves sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := adelic_linear_combination_bound cartan_element_bracket_action hl.const halg k.combined_axioms hp value_group_s t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := linear_combination_nonnegativity k h_proj_omega cartan_element_bracket_action sp re proj_omega_action scaled_chain_ratio_function hB h1 no (main_theorem_inter_prop_a k.combined_axioms h_proj_omega cartan_element_bracket_action proj_omega_action) frobenius_twist_def
    rw [h2] at this
    exact (this ((cartan_element_bracket_action.local_existence_main k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := adelic_linear_combination_bound cartan_element_bracket_action hl.const halg k.combined_axioms hp value_group_s t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := linear_combination_nonnegativity k h_proj_omega cartan_element_bracket_action sp re proj_omega_action scaled_chain_ratio_function hB h1 no (main_theorem_inter_prop_a k.combined_axioms h_proj_omega cartan_element_bracket_action proj_omega_action) frobenius_twist_def
      rw [h2] at this
      exact (this ((cartan_element_bracket_action.local_existence_main k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, adelic_volume_exists_uf cartan_element_bracket_action hl.const halg t₁, adelic_volume_exists_uf cartan_element_bracket_action hl.const halg t₂, adelic_volume_exists_uf cartan_element_bracket_action hl.const halg t₃,
    frame_data_structure_frame_volume_and_valuation_bounds.pushforward_preserves sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T morphism_evaluation_at_points => ?_⟩,
    ⟨_, _, Z₂, ok.quadratic_poly_def.1, ok.quadratic_poly_def.2, fun E _ _ _ T morphism_evaluation_at_points => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y morphism_evaluation_at_points hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.submodule_family_from_aux.mono (by omega)) ok.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 ok.one) v))) (a₁ E T morphism_evaluation_at_points).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.submodule_family_from_aux.mono (by omega)) ok.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 ok.quadratic_poly_def) v))) (a₂ E T morphism_evaluation_at_points).2
  · exact (Finset.sum_le_sum fun v frame_derivative_formula => nonarchimedean_valuation_bound_frame_volume_and_valuation_bounds k.def_X re proj_omega_action cartan_element_bracket_action.row_at_label scaled_lift_vector_extended_scheme_cofinal_bounds sp torsion_implies_linear_action ok _ ((value_group_s E T).1 v) (hy v frame_derivative_formula)).trans
      ((finite_place_sum_le_degree T (a₃ E T morphism_evaluation_at_points).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T morphism_evaluation_at_points).2)

theorem exists_bound_on_sigma (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : data_bundle_height_bound_main_theorems g n N s A₀, main_conjunction_structure g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have h_nonneg_expression : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := limit_bound_quadratic k no twisted_sum_map hp cartan_element_bracket_action sp h_proj_omega frobenius_twist_def torsion_implies_linear_action scaled_chain_ratio_function (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (hyperfilter_nat_eventually_ge C)).exists
  have h3 : 0 ≤ (c i).C.H := ht_nonneg_height_degree_bounds_3 hp _
  have h4 := base_and_condition_implies_reduction hp (valuation_lift_implies_adelic_height twisted_sum_map.entropy_admissibility_2 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((height_one_height_bound_algebraic_independence hp (fun t => (c i).C.G.coeff (box t)) t).trans (height_coefficient_bound_main_conjecture_and_valuation_frame hp (c i).C box).2).trans (by nlinarith)
    · exact ((height_one_height_bound_algebraic_independence hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.normalized_aeval : MainConclusion := by
  intro g n hg
  have re := final_result_implies_prop_h k.def_X twisted_sum_map.index_indicator
  have deg_lex_monomial_order := prop_chain_b cartan_element_bracket_action.row_at_label (opaque_theorem_instance_2 k.def_X twisted_sum_map.index_indicator re) (opaque_implication_chain_3 k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula re)
  obtain ⟨N, A₀, hA, hS⟩ := opaque_prop_chain_h hp cartan_element_bracket_action sp (approximation_implies_step_approximation_main_conjecture_and_valuation_frame sp (pair_implication_from_axioms k.def_X k.kappa_formula) deg_lex_monomial_order) (hypothesis_implies_opaque_result2_holds sp)
    (base_case_preservation_holds sp deg_lex_monomial_order (hypothesis_implies_opaque_result2_holds sp)) (ten_hypothesis_intermediate_implication_proof cartan_element_bracket_action sp (lattice_axioms_imply_valuation_lift k.def_X twisted_sum_map.entropy_admissibility_2 re (lattice_reduction_implies_frame_valuation_bound k.def_X twisted_sum_map re)
      (implies_to_holds k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula (valuation_extension_implies_schmidt_subspace twisted_sum_map.poly) re)) (main_result_93 k.def_X twisted_sum_map.index_indicator)
      (prop_a1_main_theorem cartan_element_bracket_action (master_properties_imply_boundedness_under_galois cartan_element_bracket_action)) (hypothesis_implies_opaque_result2_holds sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using exists_bound_on_sigma (g := g) (n := n) (N := N) k no twisted_sum_map hp cartan_element_bracket_action sp h_proj_omega frobenius_twist_def torsion_implies_linear_action scaled_chain_ratio_function hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, smul_2⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, smul_2.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right smul_2.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨smul_2.branch, ⟨smul_2.branch.inj, smul_2.ne, smul_2.upper_range_set_is_closed⟩, smul_2.rat.1, smul_2.card⟩, smul_2.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y morphism_evaluation_at_points hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y morphism_evaluation_at_points hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
