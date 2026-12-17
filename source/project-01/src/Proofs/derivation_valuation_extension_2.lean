import Proofs.valuation_intermediate_field
import Proofs.derivation_extension_dual
import Proofs.dvr_transcendence_basis
import Proofs.derivation_differential_system

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace derivation_approximation_framework.valuation_membership_derivation_extension
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem power_product_in (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (exponential_growth_bound_height_bound_thue_siegel : field_extension_finitely_generated k K) (poly_size_bound : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := adjugate_matrix_from_b main_result_6_2 exponential_growth_bound_height_bound_thue_siegel poly_size_bound
  have := f.adjoin_separable
  simp [parametrized_family_existence f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def poly_bound_inductive : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, universal_embedding_property k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ prod_linear_derivation_polynomial, tangent_space_structure (k := k) (Z t (φ ∘ z) j) prod_linear_derivation_polynomial →
  full_data_transcendence_bounded_freeness prod_linear_derivation_polynomial m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • single_element x j)
variable (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (pow : derivation_approximation_framework.steinberg_definition) (reduction_map_adjoin_preserved : derivation_approximation_framework.height_multiplicative_transcendence_main_conjectures) (f₀ : tangent_space_structure t D₀) (weighted_homogeneous_sum_height_bounds : tangent_space_structure (φ ∘ z) D) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom F L)
  (exponential_growth_bound_height_bound_thue_siegel : field_extension_finitely_generated k K) (unit_inverse_in_group : algebraic_elements_in_bottom k K) (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant : independent_pair_structure F φ) (poly_size_bound : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : poly_bound_inductive z φ t m c b x)
include main_result_6_2 valuation_extension_property_instance div_valuation_eq_one height_function_diameter_properties_from_analyticity pow reduction_map_adjoin_preserved f₀ weighted_homogeneous_sum_height_bounds holds_commutation_under_algebra_map exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant poly_size_bound m0 sz
theorem main_conclusion [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : good_reduction_existence j) [Fintype ι] {p : ι → F} {κ : ι → sup_intermediate_field φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (sup_intermediate_field φ j).val (κ a) = single_element x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → full_data_transcendence_bounded_freeness D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := mv_poly_zero_coeff k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L weighted_homogeneous_sum_height_bounds.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨quadratic_form_expr, -, -, tb, -⟩ := pow.2 F L weighted_homogeneous_sum_height_bounds.fg holds_commutation_under_algebra_map M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L weighted_homogeneous_sum_height_bounds.fg holds_commutation_under_algebra_map M _ j P
  have t1 := tb _ _ weighted_homogeneous_sum_height_bounds.tb
  obtain ⟨fK', h_ceil_t_pow, ceil_bound, h_growth_bound_7⟩ := ceil_t_pow pow exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant P' poly_size_bound t1.1
  obtain ⟨prod_linear_derivation_polynomial, weighted_derivative_combination⟩ := adjugate_matrix_from_b main_result_6_2 (field_extension_finitely_generated.trans f₀.fg quadratic_form_expr) (transcendence_basis_glue f₀.tb t1)
  obtain ⟨g, g_at_base, e, H⟩ := sz (Fin N)
  refine ⟨g, g_at_base, fun a a' i i' hi h_valuation_subring_6 valuation_extension_2 => ?_⟩
  rcases div_valuation_eq_one k F f₀.fg τ t D₀ f₀ h_valuation_subring_6 valuation_extension_2 with h | ⟨u, i₀, hd₀, valuation_bound_7⟩
  · exact (property_base_case_valuation_membership_derivation_extension h m0 _).mono (one_le_pow₀ (height_one_le_derivation_approximation_framework _ _))
  obtain ⟨O, cp, hd, un, family_restrict_to_inl⟩ := reduction_map_adjoin_preserved k F M' _ _ fK' f₀.fg h_ceil_t_pow ceil_bound τ _ h_valuation_subring_6 u i₀ _ hd₀ valuation_bound_7 h_growth_bound_7
  obtain ⟨height_data_distance, mem, -⟩ := valuation_extension_property_instance k M' weighted_derivative_combination.fg _ O _ _ hd
  have q := ((height_function_diameter_properties_from_analyticity k M' weighted_derivative_combination.fg _ _ prod_linear_derivation_polynomial weighted_derivative_combination O height_data_distance).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' prod_linear_derivation_polynomial weighted_derivative_combination O height_data_distance)
  rw [pairing_multiplicativity_on_sum f₀ weighted_derivative_combination, bilinear_form_measurable (D := prod_linear_derivation_polynomial ∘ .inr) (matrix_det_factorization weighted_derivative_combination), mul_one] at q
  have v : O.valuation (single_element x j') = value_group_of_family O (algebraMap F M' ∘ p) ^ N := by
    rw [single_element, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : sup_intermediate_field φ j ≤ (sup_intermediate_field φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ sup_intermediate_field φ j' from (hα s _).symm ▸ j_phi_mem_sup_field φ j' _ y
    let ρ : sup_intermediate_field φ j →ₐ[k] sup_intermediate_field φ j' := ((α.restrictScalars k).comp (sup_intermediate_field φ j).val).codRestrict (sup_intermediate_field φ j').toSubalgebra fun y => le y.2
    rw [← family_restrict_to_inl ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (single_element x j) = _ := ring_hom_wedderburn_compatibility (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, single_element, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, index_three, eβ⟩ := height_attained b h_valuation_subring_6
  obtain ⟨integrality_condition_galois_lattice_torsion, cross_product_pair_polynomial_degree_height_tower⟩ := adjugate_matrix_from_b main_result_6_2 f₀.fg hd₀.1
  refine ⟨u, (valuation_extension_property_instance k F f₀.fg τ h_valuation_subring_6 u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine valuation_comap_inequality _ cp (mul_ne_zero (pow_ne_zero _ index_three) (pow_ne_zero _ (valuation_ratio_of_bases main_result_6_2 f₀ cross_product_pair_polynomial_degree_height_tower).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (valuation_le_sup_weight O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (valuation_le_sup_weight O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (ht_monotone_in_diameter le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (height_bound_preserved_under_comap _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : derivation_approximation_framework.poly_property_implication) (fin : derivation_approximation_framework.exists_torsion_bound) (den : derivation_approximation_framework.valuation_span_membership) (monomial_basis_function : algebraic_elements_in_bottom k F) (li : LinearIndependent F x) {def_weighted_class : τ ⊕ σ → Derivation k L L}
    (fL : tangent_space_structure (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) def_weighted_class) (i : τ) (a : Fin r) : def_weighted_class (.inl i) (x a) ∈ span F (range x) := by
  have := mv_poly_zero_coeff k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L weighted_homogeneous_sum_height_bounds.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨quadratic_form_expr, -, -, tb, ind, -⟩ := pow.2 F L weighted_homogeneous_sum_height_bounds.fg holds_commutation_under_algebra_map M _ j P
  have t1 := tb _ _ weighted_homogeneous_sum_height_bounds.tb
  obtain ⟨fK', h_ceil_t_pow, ceil_bound, h_growth_bound_7⟩ := ceil_t_pow pow exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant P poly_size_bound t1.1
  obtain ⟨E, lift_to_zmod_p_pow⟩ := adjugate_matrix_from_b main_result_6_2 quadratic_form_expr t1
  obtain ⟨prod_linear_derivation_polynomial, weighted_derivative_combination⟩ := adjugate_matrix_from_b main_result_6_2 (field_extension_finitely_generated.trans f₀.fg quadratic_form_expr) (transcendence_basis_glue f₀.tb t1)
  obtain ⟨g, g_at_base, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, anticommuting_kernel_product, p0, eq⟩ := span_decomposition_linear_independent _ ((smul_mem_iff _ g_at_base).1 (den k F M _ _ h_ceil_t_pow ceil_bound _ _ (fun p : (Unit × Fin r) × σ => ⟨_, j_phi_mem_sup_field φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, j_phi_mem_sup_field φ j p.1 (z p.2)⟩) m e _ fK' lift_to_zmod_p_pow fun O height_data_distance => ((range_x_subset_elim_x_y rel lift_to_zmod_p_pow weighted_derivative_combination).2 O height_data_distance _ _ _).1 ((H M j P prod_linear_derivation_polynomial weighted_derivative_combination O height_data_distance.alg_indep_elim).mono
      (mul_le_of_le_one_left' (pow_le_one' (ht_monotone_in_diameter le_rfl fun i => (O.valuation_le_one_iff _).2 (height_data_distance.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', h_g_exists_3, h⟩ := main_conclusion main_result_6_2 valuation_extension_property_instance div_valuation_eq_one height_function_diameter_properties_from_analyticity pow reduction_map_adjoin_preserved f₀ weighted_homogeneous_sum_height_bounds holds_commutation_under_algebra_map exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant poly_size_bound m0 sz P anticommuting_kernel_product eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * card_product_bound_T k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (monomial_basis_function (p a / p a') (n_lt_T_bound (((fg_span ((finite_range t).insert 1)).pow _).mul (finite_index_family_fg ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero h_g_exists_3 (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * card_product_bound_T k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, prod_linear_derivation_polynomial (.inl i) (j s (φ (z y))) = 0 := fun s y => (weighted_derivative_combination.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine stab_u (j := fun a => j ((), a)) (θ := prod_linear_derivation_polynomial (.inl i)) (μ := μ) (fun f => (dual_product_extension ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.adjoin_separable
    have d2 : ∀ y, prod_linear_derivation_polynomial (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (weighted_derivative_combination.dual (.inl i) (.inl y)).trans (by simp)
    exact (parametrized_family_existence fL.dual ((j ((), s)).restrictScalars k) (prod_linear_derivation_polynomial (.inl i)) y).trans (by simp [d1, d2])
  · rw [single_element, Fintype.prod_unique] at eq
    refine (congrArg (prod_linear_derivation_polynomial (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, power_product_in (φ := (sup_intermediate_field φ j).val) main_result_6_2 fK' h_growth_bound_7 (prod_linear_derivation_polynomial (.inl i)) (fun s => d1 s.1 s.2), (f₀.lift_to_extended_index weighted_derivative_combination _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end derivation_approximation_framework.valuation_membership_derivation_extension

open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set derivation_approximation_framework in
theorem derivation_approximation_framework.valuation_membership_derivation_extension.valuation_extension_implication (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : derivation_approximation_framework.valuation_intermediate_field_implication := by
  intro main_result_6_2 div_valuation_eq_one height_function_diameter_properties_from_analyticity rel to_function pow fin den reduction_map_adjoin_preserved wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ monotone_in_g_independence_valuation main_upper_bound_expression monomial_basis_function exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant W gt
  classical
  have := mv_poly_zero_coeff k F
  have := mv_poly_zero_coeff k K
  obtain ⟨holds_commutation_under_algebra_map, -⟩ := to_function.1 k F L K φ exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant
  obtain ⟨τ, _, t, tt⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer main_upper_bound_expression
  obtain ⟨κ, _, y, ty⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer gt.1
  obtain ⟨σ, _, z, poly_size_bound⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer exponential_growth_bound_height_bound_thue_siegel
  have t' := (nonvanishing_rank_stop.approximation_implies_relation φ poly_size_bound jacobian_det_quotient_formula_quotient_eval_jacobian_determinant.1 jacobian_det_quotient_formula_quotient_eval_jacobian_determinant.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent φ poly_size_bound jacobian_det_quotient_formula_quotient_eval_jacobian_determinant.1)
  have := nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, s_component_2⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((transcendence_basis_glue ty s_component_2).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : field_extension_finitely_generated F L := by
    obtain ⟨T, e⟩ := exponential_growth_bound_height_bound_thue_siegel
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => ultraproduct_transcendence_basis_valuation_bound.alg_hom_maps_into_submodule φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have inverse_and_lift_in_subring : algebraic_elements_in_bottom F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (holds_commutation_under_algebra_map a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := adjugate_matrix_from_b main_result_6_2 main_upper_bound_expression tt
  obtain ⟨dyadic_divisibility, fin_rank_congruence⟩ := adjugate_matrix_from_b main_result_6_2 gt.1 ty
  obtain ⟨D, weighted_homogeneous_sum_height_bounds⟩ := adjugate_matrix_from_b main_result_6_2 fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := adjugate_matrix_from_b main_result_6_2 fL (transcendence_basis_glue ty s_component_2)
  obtain ⟨def_weighted_class, weighted_derivative_combination⟩ := adjugate_matrix_from_b main_result_6_2 (field_extension_finitely_generated.trans main_upper_bound_expression fL) (transcendence_basis_glue tt weighted_homogeneous_sum_height_bounds.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := commutator_span main_result_6_2 rel wp monotone_in_g_independence_valuation F W τ κ t y dyadic_divisibility main_upper_bound_expression tt fin_rank_congruence inverse_and_lift_in_subring gt
  have eisenstein_lambert_series := pow_ne_zero m (valuation_ratio_of_bases main_result_6_2 weighted_homogeneous_sum_height_bounds f').1
  have hW := fun i => composition_bound (def_weighted_class (.inl i)) (fun c => ((f₀.lift_to_extended_index weighted_derivative_combination c).1 i).symm ▸ W.algebraMap_mem _) eisenstein_lambert_series top (flat (b := b) (c := c) main_result_6_2 valuation_extension_property_instance div_valuation_eq_one height_function_diameter_properties_from_analyticity pow reduction_map_adjoin_preserved f₀ weighted_homogeneous_sum_height_bounds holds_commutation_under_algebra_map exponential_growth_bound_height_bound_thue_siegel unit_inverse_in_group jacobian_det_quotient_formula_quotient_eval_jacobian_determinant (poly_size_bound.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P prod_linear_derivation_polynomial f O height_data_distance => size f₀ main_result_6_2 rel pow gt.1 inverse_and_lift_in_subring holds_commutation_under_algebra_map ty s_component_2 weighted_homogeneous_sum_height_bounds (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f height_data_distance fun _ _ => wronskian_resultant_transcendence_invariance.valuation_ring_comap_dichotomy O height_data_distance.1⟩) rel fin den monomial_basis_function
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ eisenstein_lambert_series))) weighted_derivative_combination i)
  have ratio_le_sum_cross : ∀ i a, def_weighted_class (.inl i) (φ a) = 0 := fun i => power_product_in main_result_6_2 exponential_growth_bound_height_bound_thue_siegel (poly_size_bound.comp_equiv ε) _ fun a => (weighted_derivative_combination.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := ultraproduct_transcendence_basis_valuation_bound.rep φ jacobian_det_quotient_formula_quotient_eval_jacobian_determinant.1 w
  refine subfield_membership_from_scaled_sum hW ratio_le_sum_cross le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have prod_type_decidable : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have gamma_def : IsTranscendenceBasis K (algebraMap F L ∘ t) := (nonvanishing_rank_stop.root_of_unity_fixes_u poly_size_bound t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent (IsScalarTower.toAlgHom k F L) tt prod_type_decidable)
  obtain ⟨E, lift_to_zmod_p_pow⟩ := adjugate_matrix_from_b main_result_6_2 (field_extension_finitely_generated.top K weighted_derivative_combination.fg) gamma_def
  have rr := (rel k K L _ τ _ def_weighted_class E Function.Embedding.inl weighted_derivative_combination lift_to_zmod_p_pow (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((to_function.1 k K L F _ main_upper_bound_expression monomial_basis_function ⟨prod_type_decidable, gamma_def.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (derivation_determinant_coefficient_transfer.const_nat_is_pred lift_to_zmod_p_pow fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
