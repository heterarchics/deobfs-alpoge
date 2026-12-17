import Proofs.valuation_implication_chain_2
import Proofs.valuation_power_span_bounds
import Proofs.submodule_span_product
import Proofs.submodule_power_identity

set_option autoImplicit false
noncomputable section
namespace valuation_derivation_bounds_2.main_existence_and_tower_bounds
open reduction_valuation_roth Submodule Set Filter derivation_approximation_framework derivation_approximation_framework.submodule_power_finite_generation Pointwise
open transcendence_bounded_freeness.dual_pair_separation (p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab existence_of_constant_main)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (reduction_map_mem_iff_exists_preimage indicator_multiplicative_on_set)
open transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule (reduction_map_compat_algebraMap residue_map_surjective_residue_ring_homomorphism eventually_reduction_preserves_prod eventually_reduction_preserves_span_power eventually_prime_reduction_valuation_finite_generation finset_prod_finitely_generated norm_one_residue_norm_map)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def product_over_sigma_def (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [CompatibleResidueMapClass (W Ω p) (W R p)], (residue_field_of_W (W R p) →+ residue_field_of_W (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] C j, p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def approximable_set_matroid_filtration_valuation (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  product_over_sigma_def W t y m fun p _ C j => ∀ g ∈ map_stab (W Ω p) (W R p) U ^ j * map_stab _ _ H, C g ∈ map_stab (W Ω p) (W R p) V
variable {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} {ι : I → R →ₐ[Ω] L} [IsScalarTower dual_algebraic_closure_Q Ω R] [IsScalarTower dual_algebraic_closure_Q Ω L] [good_ring dual_algebraic_closure_Q Ω] [good_ring dual_algebraic_closure_Q R] [good_ring dual_algebraic_closure_Q L] {t : τ → Ω} {y : κ → R}
theorem finite_vanishing_set_exists (lim : degree_preservation_embedding) (hW : GoodValuationFamily W) {D₀ D₁} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (integrated_slice_measure : v.Finite)
    (paired_weight_bracket_h_e_op_o : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O → matrix_total_degree_bounded D₁ O m (span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span dual_algebraic_closure_Q v)
      (span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span dual_algebraic_closure_Q h) g) → g ∈ V) : approximable_set_matroid_filtration_valuation W t y m (span Ω v) (span Ω h) V := by
  have param_power := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := dual_algebraic_closure_Q) param_power).pow n
  obtain ⟨M, -, kernel_induced_distance, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span integrated_slice_measure)) ((f1 (Fintype.card τ)).mul (fg_span paired_weight_bracket_h_e_op_o)) D₁ f₁
  have evaluation_subspace : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold approximable_set_matroid_filtration_valuation product_over_sigma_def
  unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds at kernel_induced_distance
  filter_upwards [kernel_induced_distance, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (derivation_wronskian_property_transfer f₀), eventually_prime_reduction_valuation_finite_generation, ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span integrated_slice_measure)).1,
    ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span paired_weight_bracket_h_e_op_o)).1, eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (Fintype.card τ * m), eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (Fintype.card τ),
    (full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.1 _ integrated_slice_measure, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.1 _ paired_weight_bracket_h_e_op_o, (full_closure_structure_instance W hW Ω R).2.2.1 _ integrated_slice_measure, (full_closure_structure_instance W hW Ω R).2.2.1 _ paired_weight_bracket_h_e_op_o] with p kernel_induced_distance one_le_I1 three_le_two_pow_I1 f2 hp box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := existence_of_constant_main p _ _ τ _ E hp f2
  have e1 : reduction_mod_W (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W _ ∘ t)) := by
    rw [image_insert_eq, norm_one_residue_norm_map, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (reduction_map_compat_algebraMap _ _).symm)
  rw [c1.1, c2.1] at hg
  refine derivation_approximation_framework.nonvanishing_rank_stop.additive_map_span_extension (k := residue_field_of_W (W dual_algebraic_closure_Q p)) p C hC.lin (reduction_mod_W _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := kernel_induced_distance C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [box_power.1, box_scalar_multiple.1, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold.1, poly_struct_invariance.1, hensel_lemma_uniqueness, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', evaluation_subspace x' hx', e⟩
theorem span_decomposition_modular (hW : GoodValuationFamily W) (t : τ → Ω) {M B : Submodule dual_algebraic_closure_Q L} (𝒦 : Submodule dual_algebraic_closure_Q L) (quadratic_form_expr : M.FG) (hB : B = span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)] [CompatibleResidueMapClass (W Ω p) (W L p)] j, p = m * j + 1 → map_stab (W dual_algebraic_closure_Q p) (W L p) (M * B ^ (q * m)) ^ j * map_stab _ _ 𝒦 =
      span (residue_field_of_W (W dual_algebraic_closure_Q p)) (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) ^ (q * (p - 1)) * (map_stab _ _ M ^ j * map_stab _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have spec_inclusion_to_invertible_subalgebra : B.FG := hB ▸ fg_span f
  filter_upwards [((full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.2 _ _ quadratic_form_expr (spec_inclusion_to_invertible_subalgebra.pow (q * m))).1, eventually_reduction_commutes_with_power hW spec_inclusion_to_invertible_subalgebra (q * m), (full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have eval_rename_sum_inr_eq_aeval_map : map_stab (W dual_algebraic_closure_Q p) (W L p) B = span (residue_field_of_W (W dual_algebraic_closure_Q p)) (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, norm_one_residue_norm_map, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (reduction_map_compat_algebraMap _ _).symm)
  rw [e1, a.1, b, eval_rename_sum_inr_eq_aeval_map]
  exact comm_semiring_power_product_identity_two _ _ _ _ _ _
theorem one_2 (product_submodule_span_main : product_submodule_span_condition) (lim : degree_preservation_embedding) (hW : GoodValuationFamily W) {D₀ D₁ D₂} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : tangent_space_structure (k := dual_algebraic_closure_Q) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule dual_algebraic_closure_Q L} (fU : U.FG) (vanishing_condition_set : H.FG) (perm_invariant_family_pointwise : V.FG) (h_u_fg : 𝒰.FG) (h_k_fg : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (h_span_eq_2 : span Ω (𝒰 : Set L) = pm ι U) (h_span_eq_3 : span Ω (𝒦 : Set L) = pm ι H) (cl : approximable_set_matroid_filtration_valuation W t y m U H V) : ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O → matrix_total_degree_bounded D₂ O m (𝒰 * span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      product_over_sigma_def W t y m fun p _ C j => ∀ F ≤ map_stab (W Ω p) (W R p) V, surjective_pair_condition p (reduction_mod_W _ ∘ y) C (map_stab _ _ U ^ j * map_stab _ _ H) F → valuation_determinant_bounds W ι p (submodule_filter_set W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have spec_inclusion_to_invertible_subalgebra : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := span_decomposition_modular hW t 𝒦 h_u_fg hB m (Fintype.card τ)
  have cr := eval_shift_hom product_submodule_span_main hW f₀ f₁ f₂
  obtain ⟨M, quadratic_form_expr, ceil_ratio_k, extended_model, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (h_u_fg.mul (spec_inclusion_to_invertible_subalgebra.pow (Fintype.card τ * m))) h_k_fg D₂ f₂
  unfold approximable_set_matroid_filtration_valuation product_over_sigma_def at cl
  unfold product_over_sigma_def
  have h_extended_model := extended_model Ω (pm ι V) (finset_prod_finitely_generated Finset.univ fun i => perm_invariant_family_pointwise.map (ι i).toLinearMap) (by
    unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds
    filter_upwards [eventually_nonempty_algebra_instances Ω R L hW, hom ι hW, cr, ke, cl, eventually_pm_commutes_with_reduction ι hW perm_invariant_family_pointwise, eventually_pm_commutes_with_reduction ι hW fU, eventually_pm_commutes_with_reduction ι hW vanishing_condition_set, eventually_reduction_commutes_with_span Ω hW h_u_fg, eventually_reduction_commutes_with_span Ω hW h_k_fg] with p o hm cr ke cl bV h_shift_le_out normalized_j_derivative_factor bu bounded_function_finset _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (combined_construction ι' (reduction_mod_W _ ∘ t) (M := map_stab (W dual_algebraic_closure_Q p) (W L p) 𝒰)
      (Eq.trans bu (by rw [h_span_eq_2]; exact h_shift_le_out ι' h)).le (Eq.trans bounded_function_finset (by rw [h_span_eq_3]; exact normalized_j_derivative_factor ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := reduction_map_mem_iff_exists_preimage.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, quadratic_form_expr, fun g hg => ⟨h_extended_model hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds at ceil_ratio_k
  filter_upwards [eventually_nonempty_algebra_instances Ω R L hW, hom ι hW, cr, ke, eventually_pm_commutes_with_reduction ι hW fU, eventually_pm_commutes_with_reduction ι hW vanishing_condition_set, eventually_reduction_commutes_with_span Ω hW h_u_fg, eventually_reduction_commutes_with_span Ω hW h_k_fg, ceil_ratio_k] with p o hm cr ke h_shift_le_out normalized_j_derivative_factor bu bounded_function_finset gl_int_to_matrix_R _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (span_product_eq_pm_prime h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (map_stab _ _ 𝒰 ^ j * map_stab _ _ 𝒦) on.2 (by rw [span_commutes_with_submodule_product, bu, bounded_function_finset, h_span_eq_2, h_span_eq_3, h_shift_le_out ι' h, normalized_j_derivative_factor ι' h, pm_preserves_submodule_product])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), gl_int_to_matrix_R C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : GoodValuationFamily W) {a : R} (h : a ≠ 0) : ∀ᶠ p in approximation_transfer_3, reduction_mod_W (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := indicator_multiplicative_on_set m m'
  rw [mul_inv_cancel₀ h, norm_one_residue_norm_map] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem map_submodule_product_eventually (hW : GoodValuationFamily W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)], map_stab (W Ω p) (W R p) (U ^ j * K) = map_stab _ _ U ^ j * map_stab _ _ K := by
  filter_upwards [eventually_reduction_preserves_prod full_closure_structure_instance hW (Finset.range j) fun _ => f, ((full_closure_structure_instance W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem main_approximation_theorem_valuation_power_span_bounds (opaque_subnamespace_nonvanishing_rank_result : nonvanishing_and_finite_rank_condition) (hW : GoodValuationFamily W) {D₀ D₁} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (perm_invariant_family_pointwise : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (exponential_growth_bound_height_bound_thue_siegel : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : chain_of_boxes (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), approximable_set_matroid_filtration_valuation W t y m U (U ^ (n - i) * K i) V) :
    product_over_sigma_def W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ map_stab (W Ω p) (W R p) V, surjective_pair_condition p (reduction_mod_W _ ∘ y) C (map_stab _ _ U ^ j * map_stab _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (reduction_mod_W (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 perm_invariant_family_pointwise
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_eta_ne_one choose_property_x using fun i : Fin (n + 1) => count_in_set y r hρ (exponential_growth_bound_height_bound_thue_siegel i i.is_le).2 (n - i)
  have threshold_bound_height_bound_thue_siegel := (finite_range y).insert 1
  unfold approximable_set_matroid_filtration_valuation product_over_sigma_def at cl
  unfold product_over_sigma_def
  filter_upwards [eventually_all.2 cl, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, eventually_prime_reduction_valuation_finite_generation, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (derivation_wronskian_property_transfer f₀), (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D₁ (derivation_wronskian_property_transfer f₁),
    (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => map_submodule_product_eventually hW fU (exponential_growth_bound_height_bound_thue_siegel i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (choose_property_x i), nz hW r,
    map_submodule_product_eventually hW (fg_span (R := Ω) threshold_bound_height_bound_thue_siegel) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (full_closure_structure_instance W hW Ω R).2.2.1 _ threshold_bound_height_bound_thue_siegel, (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 one_le_I1 three_le_two_pow_I1 pp large_exponent_constant degree_formula_local_embedding_approximation main_conclusion_quotients_generate_valuation_conditions witt_frobenius_correction_poly h_bound_95 h_norm_inv box_power box_scalar_multiple card_le_two_pow_threshold _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨E₀, g₀, -⟩ := large_exponent_constant
  obtain ⟨Δ, f, hΔ⟩ := degree_formula_local_embedding_approximation
  have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W R p)
  have int_mv_polynomial_eval : reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W (W Ω p) ∘ t) (reduction_mod_W (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(reduction_map_compat_algebraMap _ _).symm, rfl]
  rw [int_mv_polynomial_eval] at f hC
  have eval_at_point_derivation_wronskian_galois_invariance : map_stab (W Ω p) (W R p) V = span _ (range (reduction_mod_W (W R p) ∘ g)) :=
    (congrArg (map_stab (W Ω p) (W R p)) hg.symm).trans (main_conclusion_quotients_generate_valuation_conditions.1.trans (congrArg (span _) (range_comp _ _).symm))
  have reduction_maps_element_into_image : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → reduction_mod_W _ a * reduction_mod_W _ b ∈ map_stab (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, indicator_multiplicative_on_set p q⟩
  have e : ∀ i : Fin (n + 1), map_stab (W Ω p) (W R p) U ^ (j + n - i) * map_stab _ _ (K i) = map_stab _ _ U ^ j * map_stab _ _ (U ^ (n - i) * K i) := fun i => by
    rw [witt_frobenius_correction_poly i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have h_eigenvalue_data : span (residue_field_of_W (W Ω p)) {reduction_mod_W (W R p) ρ} * span _ (insert 1 (range (reduction_mod_W (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ map_stab (W Ω p) (W R p) U := by
    have : map_stab (W Ω p) (W R p) _ ≤ map_stab (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [box_power, box_scalar_multiple.1, card_le_two_pow_threshold.1, image_singleton, image_insert_eq, norm_one_residue_norm_map, ← range_comp, mul_comm] at this
  obtain ⟨x1, C0prime_lower_bound⟩ := opaque_subnamespace_nonvanishing_rank_result p (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := C0prime_lower_bound (map_stab _ _ U) (map_stab _ _ V) (fun i => map_stab _ _ (K i)) n (j + n) (by rw [eval_at_point_derivation_wronskian_galois_invariance]; exact fg_span (finite_range _))
    (by rw [eval_at_point_derivation_wronskian_galois_invariance]; exact ((finrank_range_le_card (reduction_mod_W (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v fatou_component η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 fatou_component
      obtain ⟨η, e1, e2, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨reduction_maps_element_into_image v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨reduction_maps_element_into_image (hΔ _ v v2).1 e2 (a2 a).1, reduction_maps_element_into_image v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j h_norm_inv) (h_bound_95 i))
  exact ⟨i, F, lF, on, _, h0, normalized_iterate_limit C lin _ h_eigenvalue_data hp pp.two_le (show _ ∈ map_stab (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, h_eta_ne_one i, rfl⟩) on.1 c α⟩
end valuation_derivation_bounds_2.main_existence_and_tower_bounds
