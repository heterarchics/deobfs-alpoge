import Proofs.valuation_vanishing_criterion
import Proofs.prop_chain_frame_determinant
import Proofs.lattice_reduction_axiom
import Proofs.differential_operator_separation
import Proofs.final_result_prop_h

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

namespace vanishing_criterion_frame

theorem exists_nat_not_in_finset_vanishing_criterion_frame {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

theorem choose (cl : conjecture_bundle_reduced_basis_valuation) (formal_derivative_of_bivariate_poly : counting_bound_axioms.kappa_formula_for_linear_shift) (pd : height_function_axioms_transcendence_main_implications k K) (fd : frame_properties_axioms k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : element_degree_as_nat k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * genus_2 k K + 4 * n ∧ l' ≤ 2 * genus_2 k K + 4 * n ∧ s ≤ 2 * genus_2 k K + 4 * n + 2 ∧ element_degree_as_nat k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ tower_solution X b ∧ bounded_coefficient_condition_transcendence_main_implications 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) K
  have restricted_degree (X : Frame k K) (h : element_degree_as_nat k X.x ≤ n) : X.K.support.card ≤ 2 * genus_2 k K + 4 * n := by
    have := fd.restricted_degree X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.exists_derivation_unit k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, interleaved_element_construction, hl⟩ := exists_nat_not_in_finset_vanishing_criterion_frame (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.exists_derivation_unit k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have imaginary_part_det : element_degree_as_nat k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using valuation_sub_algebra_map_vanishing_criterion_frame pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := exists_nat_not_in_finset_vanishing_criterion_frame (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : element_degree_as_nat k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.upper_tail_sup 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, interleaved_element_construction.trans (Finset.card_image_le.trans (restricted_degree Z hn)),
    bl'.trans (Finset.card_image_le.trans (restricted_degree Y imaginary_part_det)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (restricted_degree X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.multiplicative_to_additive_valuation k K y _ _ _ (y.val_mono_valuation_algebraic_properties_3 (m := 0) (by omega) (by simpa using y.zero_algebraMap cl.trivial_on_base l')) (.inr ?_)
    rw [y.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h1]
    by_contra h
    have h2 := (formal_derivative_of_bivariate_poly k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.to_fin_conversion (u - l) ≠ 0 → Z.K y = y.to_fin_conversion (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (compatibility_condition_extension_data_boundedness.is_reduction_of_one cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (compatibility_condition_extension_data_boundedness.sub_2 cl ⟨parameter_y_at_least_one, h_zero_set_cover.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem double_sum_step_gaps_formula (convolution_shift_identity_witt_vector_measure : linear_functional_existence_main_conjecture_and_valuation_frame) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : tower_solution X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f) (pointwise_eq_of_set_family : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → weighted_step_sum X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => weighted_step_sum X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (left_kernel_of_one_minus_eps : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      weighted_step_sum X z J (∑ i, a i • f i) = ∑ i, a i * weighted_step_sum X z J (f i) := by
    obtain ⟨μ, hμ⟩ := convolution_shift_identity_witt_vector_measure k K X s b hb z J w left_kernel_of_one_minus_eps
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => weighted_step_sum X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, relative_measure_of_cell_submodule, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (pointwise_eq_of_set_family _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf i))
        fun J hN left_kernel_of_one_minus_eps => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, left_kernel_of_one_minus_eps⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J left_kernel_of_one_minus_eps]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact relative_measure_of_cell_submodule (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J left_kernel_of_one_minus_eps hg using g1
  refine ⟨J, left_kernel_of_one_minus_eps, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end vanishing_criterion_frame

theorem instance_transcendence_main_implications_5 : uniform_bound_from_transfer_and_lift := by
  intro o perturbation_weight _ _
  have cl := o.extended_scheme_structure_instance.def_X
  have re := final_result_implies_prop_h cl o.val.index_indicator
  have convolution_shift_identity_witt_vector_measure := opaque_theorem_instance_2 cl o.val.index_indicator re
  have deg_lex_monomial_order := prop_chain_b o.term.row_at_label convolution_shift_identity_witt_vector_measure (opaque_implication_chain_3 cl o.val o.val.poly_eval_formula re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, product_triple_construction, forcing_extension_product, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := perturbation_weight.element_degree_as_nat dual_algebraic_closure_Q K
  have fd := perturbation_weight.form dual_algebraic_closure_Q K
  obtain ⟨hn, gauss_valuation_poly, j, hj⟩ := perturbation_weight.half_module dual_algebraic_closure_Q K z G n hz product_triple_construction G2 forcing_extension_product
  obtain ⟨l, l', X, s, b, interleaved_element_construction, bl', bs, dX, hx, hb, hex, kernel_nonzero⟩ := vanishing_criterion_frame.choose cl o.extended_scheme_structure_instance.kappa_formula pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ weight_set n₀ n₁ → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : dual_algebraic_closure_Q) ∉ Set.range b) ∧
        ∀ i j, weighted_step_sum X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ weight_set n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨period_matrix_col0, between_points_inequality⟩ := weight_in_range_bounds h₀ h₁ hw
    obtain ⟨f, hf⟩ := (exists_power_basis o.lift_to_QD X hg h2).2 w period_matrix_col0
    obtain ⟨J, h3, h4⟩ := vanishing_criterion_frame.double_sum_step_gaps_formula (N := N) convolution_shift_identity_witt_vector_measure hb hf fun φ hφ =>
      vanishing_criterion_frame.cone_log_separation pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, reduction_coordinate_height_dichotomy⟩, -⟩ := (deg_lex_monomial_order dual_algebraic_closure_Q K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, reduction_coordinate_height_dichotomy⟩⟩
  choose e he using key
  have rk : degree_2 X ≤ n := (pd.rank _ (frame_point_not_in_base_image X)).1.symm.trans_le dX
  have proper_subgroup_existence : s * (2 * n₀ + n₁ + 1) * degree_2 X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, kernel_nonzero, ⟨by unfold approximation_conditions_one_point_action_gl_transform; omega, le_rfl⟩, he⟩

end bounded_height_framework.algebraic_independence_bounding
