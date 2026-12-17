import Proofs.submodule_span_product

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.submodule_power_finite_generation
open Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab compatible_ring_hom_pair existence_of_constant_main)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (reduction_map_mem_iff_exists_preimage residue_map_finset_prod)
open transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule (reduction_map_compat_algebraMap residue_map_surjective_residue_ring_homomorphism eventually_reduction_preserves_prod eventually_prime_reduction_valuation_finite_generation finset_prod_finitely_generated norm_one_residue_norm_map)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem cast_degree {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g : K}
    {γ γ' : O.ValueGroup} (a : cone_small_valuation D O m g γ) (e : m = m') (l : γ ≤ γ') : cone_small_valuation D O m' g γ' := e ▸ a.mono l
theorem le_of_le_default {c c' q m : ℕ} (a : c ≤ c' + 1) (b : (q + 1) * (m + 2) ≤ c') : c * (m + 1) + q * (m + 2) < c' * (m + 2) := by
  nlinarith [Nat.mul_le_mul_right (m + 1) a]
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} {ι : I → R →ₐ[Ω] L} [IsScalarTower dual_algebraic_closure_Q Ω R] [IsScalarTower dual_algebraic_closure_Q Ω L] [good_ring dual_algebraic_closure_Q Ω] [good_ring dual_algebraic_closure_Q R] [good_ring dual_algebraic_closure_Q L]
theorem def_reindex_slice (hW : GoodValuationFamily W) (t : τ → Ω) {M 𝒦 B : Submodule dual_algebraic_closure_Q L} (quadratic_form_expr : M.FG) (h_k_fg : 𝒦.FG) (hB : B = span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t)))) (m q N i : ℕ) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)] [CompatibleResidueMapClass (W Ω p) (W L p)] j J, p = (m + 2) * j + (1 + (m + 2) * (N + i)) → J + N = (m + 1) * (j + (N + i)) + 1 →
      map_stab (W dual_algebraic_closure_Q p) (W L p) (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * map_stab _ _ (M ^ (1 + (N + i) * m) * 𝒦 * B ^ (q * (m + 2) * (N + i))) =
      span (residue_field_of_W (W dual_algebraic_closure_Q p)) (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) ^ (q * (p - 1)) * (map_stab _ _ M ^ (J - i) * map_stab _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have spec_inclusion_to_invertible_subalgebra : B.FG := hB ▸ fg_span f
  have mu := fun U U' a b => ((full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.2 U U' a b).1
  filter_upwards [mu _ _ (quadratic_form_expr.pow (m + 1)) (spec_inclusion_to_invertible_subalgebra.pow (q * (m + 2))), mu _ _ ((quadratic_form_expr.pow (1 + (N + i) * m)).mul h_k_fg) (spec_inclusion_to_invertible_subalgebra.pow (q * (m + 2) * (N + i))), mu _ _ (quadratic_form_expr.pow (1 + (N + i) * m)) h_k_fg,
    eventually_reduction_commutes_with_power hW quadratic_form_expr (m + 1), eventually_reduction_commutes_with_power hW quadratic_form_expr (1 + (N + i) * m), eventually_reduction_commutes_with_power hW spec_inclusion_to_invertible_subalgebra (q * (m + 2)), eventually_reduction_commutes_with_power hW spec_inclusion_to_invertible_subalgebra (q * (m + 2) * (N + i)), (full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.1 _ f]
    with p a1 a2 a3 box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound c _ _ j J hp left_kernel_of_one_minus_eps
  have e1 : p - 1 = (m + 2) * (j + (N + i)) := Nat.sub_eq_of_eq_add (hp.trans (by ring))
  have e2 : J - i = (m + 1) * j + (1 + (N + i) * m) := Nat.sub_eq_of_eq_add (Nat.add_right_cancel (left_kernel_of_one_minus_eps.trans (by ring : _ = (m + 1) * j + (1 + (N + i) * m) + i + N)))
  have eval_rename_sum_inr_eq_aeval_map : map_stab (W dual_algebraic_closure_Q p) (W L p) B = span (residue_field_of_W (W dual_algebraic_closure_Q p)) (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, norm_one_residue_norm_map, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (reduction_map_compat_algebraMap _ _).symm)
  rw [e1, e2, a1.1, a2.1, a3.1, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, eval_rename_sum_inr_eq_aeval_map]
  exact algebraic_identity_TEPQ _ _ _ _ _ _ _
theorem one_2 (product_submodule_span_main : product_submodule_span_condition) (lim : degree_preservation_embedding) (hW : GoodValuationFamily W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : tangent_space_structure (k := dual_algebraic_closure_Q) (Z t y ι) D₂) (un : ∀ D, tangent_space_structure (k := dual_algebraic_closure_Q) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule dual_algebraic_closure_Q L} (perm_invariant_family_pointwise : V.FG) (exponential_growth_bound_height_bound_thue_siegel : K.FG) (quadratic_form_expr : M.FG)
    (h_k_fg : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (finite_vanishing_set_exists : set_indicator_representation W t y (m + 2) N fun p _ C J => ∀ g ∈ map_stab (W Ω p) (W R p) V ^ (J - i) * map_stab _ _ K, C g ∈ map_stab (W Ω p) (W R p) V) (h_span_eq_3 : span Ω (𝒦 : Set L) = pm ι K)
    (h_good_bounds : ∀ g ∈ 𝒦, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule dual_algebraic_closure_Q L, M'.FG ∧
      (∀ g ∈ M', good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      set_indicator_representation W t y (m + 2) N fun p _ C J => ∀ F ≤ map_stab (W Ω p) (W R p) V, ∀ F' ≤ map_stab (W Ω p) (W R p) V, surjective_pair_condition p (reduction_mod_W _ ∘ y) C (F ^ (J - i) * map_stab _ _ K) F' →
        valuation_determinant_bounds W ι p (submodule_filter_set W V p F) M → valuation_determinant_bounds W ι p (submodule_filter_set W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have spec_inclusion_to_invertible_subalgebra : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have span_decomposition_modular := def_reindex_slice hW t quadratic_form_expr h_k_fg hB m (Fintype.card τ) N i
  have cr := eval_shift_hom product_submodule_span_main hW f₀ f₁ f₂
  obtain ⟨M', h_extended_model_2, h_model, extended_model, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((quadratic_form_expr.pow (m + 1)).mul (spec_inclusion_to_invertible_subalgebra.pow (Fintype.card τ * (m + 2))))
    (((quadratic_form_expr.pow (1 + (N + i) * m)).mul h_k_fg).mul (spec_inclusion_to_invertible_subalgebra.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold set_indicator_representation at finite_vanishing_set_exists ⊢
  have h_extended_model := extended_model Ω (pm ι V) (finset_prod_finitely_generated Finset.univ fun i => perm_invariant_family_pointwise.map (ι i).toLinearMap) (by
    unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds
    filter_upwards [eventually_nonempty_algebra_instances Ω R L hW, hom ι hW, cr, span_decomposition_modular, finite_vanishing_set_exists, eventually_pm_commutes_with_reduction ι hW perm_invariant_family_pointwise, eventually_pm_commutes_with_reduction ι hW exponential_growth_bound_height_bound_thue_siegel, eventually_reduction_commutes_with_span Ω hW h_k_fg] with p o hm cr span_decomposition_modular finite_vanishing_set_exists bV witt_frobenius_correction_poly bounded_function_finset _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
    have left_kernel_of_one_minus_eps : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (finite_vanishing_set_exists C (j + (N + i)) _ hC (hp.trans (by ring)) left_kernel_of_one_minus_eps)).1 g (combined_construction ι' (reduction_mod_W _ ∘ t) (M := map_stab (W dual_algebraic_closure_Q p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := reduction_map_mem_iff_exists_preimage.1 x
        exact reduction_map_mem_iff_exists_preimage.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans bounded_function_finset (by rw [h_span_eq_3]; exact witt_frobenius_correction_poly ι' h)) ((span_decomposition_modular j _ hp left_kernel_of_one_minus_eps).le hg))
    obtain ⟨g', a1, -, a2⟩ := reduction_map_mem_iff_exists_preimage.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_extended_model_2, fun g hg => ⟨fun D linear_combination_derivatives_root_height_bounds_3 O height_data_distance => ?_, h_extended_model hg⟩, ?_⟩
  · rw [un D linear_combination_derivatives_root_height_bounds_3]
    obtain ⟨β, -, h_beta_3, hβ⟩ := height_attained (algebraMap Ω L ∘ b) O
    have h1 := height_one_le_derivation_approximation_framework (algebraMap Ω L ∘ b) O
    have rescaled_y_flow : M ≤ pred_submodule D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c) dual_algebraic_closure_Q height_data_distance.2 := fun g x => (hM g x).1 D₂ f₂ O height_data_distance
    have k_le_pred_submodule : 𝒦 ≤ pred_submodule D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c') dual_algebraic_closure_Q height_data_distance.2 := fun g x => h_good_bounds g x D₂ f₂ O height_data_distance
    have mem_bot_filter : B ≤ pred_submodule D₂ 0 (ht (algebraMap Ω L ∘ b) O) dual_algebraic_closure_Q height_data_distance.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact pred_zero_iff.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := valuation_le_height (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact pred_zero_iff.2 this))
    have aG := pred_submodule_mul (pred_submodule_pow rescaled_y_flow (m + 1)) (pred_submodule_pow mem_bot_filter (Fintype.card τ * (m + 2)))
    have aH := pred_submodule_mul (pred_submodule_mul (pred_submodule_pow rescaled_y_flow (1 + (N + i) * m)) k_le_pred_submodule) (pred_submodule_pow mem_bot_filter (Fintype.card τ * (m + 2) * (N + i)))
    have nm := le_of_le_default (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    show cone_small_valuation D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)))
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have fatou_component : O.valuation (β ^ e) = h ^ e := by rw [map_pow, hβ]
    refine cast_degree (val O height_data_distance (m + 1) (β ^ e) (pow_ne_zero _ h_beta_3) ?_ g hg) rfl fatou_component.le
    rw [fatou_component]
    rcases h1.eq_or_lt with rfl | u
    · exact .inr ⟨fun g x => cast_degree (aG x) (by ring) (by simp), fun g x => cast_degree (aH x) (by ring) (by simp)⟩
    · refine .inl ⟨_, ?_, fun g x => cast_degree (aG x) (by ring) le_rfl⟩
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ u nm
  · unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds at h_model
    filter_upwards [eventually_nonempty_algebra_instances Ω R L hW, hom ι hW, cr, span_decomposition_modular, eventually_pm_commutes_with_reduction ι hW exponential_growth_bound_height_bound_thue_siegel, eventually_reduction_commutes_with_span Ω hW h_k_fg, h_model, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop)]
      with p o hm cr span_decomposition_modular witt_frobenius_correction_poly bounded_function_finset gl_int_to_matrix_R ge _ C j J hC hp left_kernel_of_one_minus_eps F lF F' h_span_product_eq on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (span_product_eq_pm_prime h h' h_span_product_eq)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ map_stab (W dual_algebraic_closure_Q p) (W L p) M, span (residue_field_of_W (W Ω p)) (M₀ : Set (residue_field_of_W (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ map_stab _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (span_product_eq_pm_prime h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * map_stab _ _ 𝒦) on.2 (by rw [span_commutes_with_submodule_product, e₀, bounded_function_finset, h_span_eq_3, witt_frobenius_correction_poly ι' h, pm_preserves_submodule_product])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), gl_int_to_matrix_R C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((span_decomposition_modular j J hp' left_kernel_of_one_minus_eps).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem main_theorem (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (pow : derivation_approximation_framework.steinberg_definition) (product_submodule_span_main : derivation_approximation_framework.product_submodule_span_condition) (lim : derivation_approximation_framework.degree_preservation_embedding) : derivation_approximation_framework.main_conclusion_four := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb teichmuller_rep_eval property_transfer_to_module _ W hW I _ _ L _ _ _ _ ι power_2 V M perm_invariant_family_pointwise quadratic_form_expr
  have := char_zero_extension dual_algebraic_closure_Q Ω
  obtain ⟨fL, -, -, power_convex_result, -⟩ := pow.2 Ω R teichmuller_rep_eval.fg property_transfer_to_module L I ι power_2
  have cubic_polynomial_derivation_existence_localization := field_extension_finitely_generated.trans tangent_struct teichmuller_rep_eval.fg
  replace fL := field_extension_finitely_generated.trans tangent_struct fL
  have := m_theorem tangent_struct
  have := m_theorem cubic_polynomial_derivation_existence_localization
  have := m_theorem fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := lifted_char_poly_eval dual_algebraic_closure_Q Ω tangent_struct τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := lifted_char_poly_eval dual_algebraic_closure_Q R cubic_polynomial_derivation_existence_localization _ _ (transcendence_basis_glue tb teichmuller_rep_eval.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := lifted_char_poly_eval dual_algebraic_closure_Q L fL _ (Z t y ι) (transcendence_basis_glue tb (power_convex_result κ y teichmuller_rep_eval.tb))
  refine ⟨fun E lE derivation_mul_valuation_bound_valuation_quadratic_form_bounds => ?_, fun m hm N ρ c l b K 𝒦 hb finite_vanishing_set_exists hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := quadratic_form_expr
    rw [span_span_of_tower] at derivation_mul_valuation_bound_valuation_quadratic_form_bounds
    filter_upwards [hom ι hW, eventually_pm_commutes_with_reduction ι hW (perm_invariant_family_pointwise.of_le lE), (full_closure_structure_instance W hW Ω L).2.2.1 s s.finite_toSet] with p hm factorial_bound_le bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (reduction_mod_W (W L p) '' s) := hT.trans ((span_product_eq_pm_prime h h' (show map_stab _ _ E ≤ map_stab _ _ V from span_mono (image_mono lE))).trans
      ((factorial_bound_le ι' h).symm.trans ((congrArg _ derivation_mul_valuation_bound_valuation_quadratic_form_bounds.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold graded_module_property set_indicator_representation at finite_vanishing_set_exists
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => one_2 product_submodule_span_main lim hW f₀ f₁ f₂ un perm_invariant_family_pointwise (hK i (le i)).1 quadratic_form_expr (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold set_indicator_representation
        filter_upwards [finite_vanishing_set_exists] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · have : ⨆ i, M' i ≤ pred_submodule_extension dual_algebraic_closure_Q (m + 2) t y ι (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b ⊓ (pm ι V).restrictScalars dual_algebraic_closure_Q :=
        iSup_le fun i g x => ⟨pred_extension_iff.2 (a2 i g x).1, (a2 i g x).2⟩
      exact ⟨pred_extension_iff.1 (this hg).1, (this hg).2⟩
    · unfold set_indicator_representation at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' h_span_product_eq on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' h_span_product_eq on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end derivation_approximation_framework.submodule_power_finite_generation
