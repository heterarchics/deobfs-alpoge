import Proofs.valuation_filtration_bounds
import Proofs.eventually_mod_p_submodule
import Proofs.nonvanishing_rank_opaque

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.weierstrass_approx_rank.V
open reduction_valuation_roth Submodule Set Filter derivation_approximation_framework derivation_approximation_framework.submodule_power_finite_generation
open Fintype (card)
open transcendence_bounded_freeness.dual_pair_separation (p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab existence_of_constant_main)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (reduction_map_mem_iff_exists_preimage indicator_multiplicative_on_set residue_map_finset_prod)
open transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule (reduction_map_compat_algebraMap eventually_reduction_preserves_prod eventually_reduction_preserves_span_power eventually_prime_reduction_valuation_finite_generation finset_prod_finitely_generated norm_one_residue_norm_map)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open valuation_derivation_bounds_2.main_existence_and_tower_bounds (nz map_submodule_product_eventually eval_mul_transfer)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def search_witness (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [CompatibleResidueMapClass (W Ω p) (W R p)], (residue_field_of_W (W R p) →+ residue_field_of_W (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] C j, p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def approximable_set_matroid_filtration_valuation (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  search_witness W t y s r fun p _ C j => ∀ g ∈ map_stab (W Ω p) (W R p) U ^ (a * j) * map_stab _ _ H, C g ∈ map_stab (W Ω p) (W R p) V
variable {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} {ι : I → R →ₐ[Ω] L} [IsScalarTower dual_algebraic_closure_Q Ω R] [IsScalarTower dual_algebraic_closure_Q Ω L] [good_ring dual_algebraic_closure_Q Ω] [good_ring dual_algebraic_closure_Q R] [good_ring dual_algebraic_closure_Q L] {t : τ → Ω} {y : κ → R}
theorem finite_vanishing_set_exists (lim : degree_preservation_embedding) (hW : GoodValuationFamily W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, derivation_on_ideal_derivation_extension_algebraic Ω O → ∀ m g γ, cone_small_valuation D₁ O m g γ ↔ cone_small_valuation D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (vanishing_condition_set : H.FG) (h_extended_model : U ≤ cubic_rational_function_identity D s)
    (scaled_square_minus_linear_minus_one : H ≤ cubic_rational_function_identity D ((r + 1) * a + 1)) : approximable_set_matroid_filtration_valuation W t y s r a U H (cubic_rational_function_identity D (a + 1)) := by
  obtain ⟨v, integrated_slice_measure, rfl⟩ := fg_def.1 fU
  obtain ⟨h, paired_weight_bracket_h_e_op_o, rfl⟩ := fg_def.1 vanishing_condition_set
  have param_power := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := dual_algebraic_closure_Q) param_power).pow n
  have f2 := (fg_span (R := dual_algebraic_closure_Q) integrated_slice_measure).pow a
  obtain ⟨M, -, kernel_induced_distance, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span paired_weight_bracket_h_e_op_o)) D₁ f₁
  have evaluation_subspace : ∀ g ∈ M, g ∈ cubic_rational_function_identity D (a + 1) := fun g hg => membership_valuation_iff.2 fun O o => (rel O o _ _ _).1 (by
    have o' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O := o.val_tendsto_inf
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨valuation_span_power_bound_weierstrass_approximation_rank_bound t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (membership_valuation_iff.1 (h_extended_model (subset_span hx)) O o),
        eval_mul_transfer t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (membership_valuation_iff.1 (scaled_square_minus_linear_minus_one (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold approximable_set_matroid_filtration_valuation search_witness
  unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds at kernel_induced_distance
  filter_upwards [kernel_induced_distance, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (derivation_wronskian_property_transfer f₀), eventually_prime_reduction_valuation_finite_generation, ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span paired_weight_bracket_h_e_op_o)).1, eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (card τ * s), eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (card τ * (r + 1)),
    eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q integrated_slice_measure a, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.1 _ paired_weight_bracket_h_e_op_o, (full_closure_structure_instance W hW Ω R).2.2.1 _ integrated_slice_measure, (full_closure_structure_instance W hW Ω R).2.2.1 _ paired_weight_bracket_h_e_op_o] with p kernel_induced_distance one_le_I1 three_le_two_pow_I1 f2 hp box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := existence_of_constant_main p _ _ τ _ E hp f2
  have e1 : reduction_mod_W (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W _ ∘ t)) := by
    rw [image_insert_eq, norm_one_residue_norm_map, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (reduction_map_compat_algebraMap _ _).symm)
  rw [c1.1, c2.1] at hg
  refine derivation_approximation_framework.nonvanishing_rank_stop.additive_map_span_extension (k := residue_field_of_W (W dual_algebraic_closure_Q p)) p C hC.lin (reduction_mod_W _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := kernel_induced_distance C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [box_power.1, box_scalar_multiple.1, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance.1, aeval_valuation_one_preserved, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', evaluation_subspace x' hx', e⟩
theorem span_decomposition_modular (hW : GoodValuationFamily W) (t : τ → Ω) {M 𝒦 B : Submodule dual_algebraic_closure_Q L} (quadratic_form_expr : M.FG) (h_k_fg : 𝒦.FG) (hB : B = span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)] [CompatibleResidueMapClass (W Ω p) (W L p)] j, p = s * j + (r + 1) → map_stab (W dual_algebraic_closure_Q p) (W L p) (M ^ a * B ^ (q * s)) ^ j * map_stab _ _ (𝒦 * B ^ (q * r)) =
      span (residue_field_of_W (W dual_algebraic_closure_Q p)) (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) ^ (q * (p - 1)) * (map_stab _ _ M ^ (a * j) * map_stab _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have spec_inclusion_to_invertible_subalgebra : B.FG := hB ▸ fg_span f
  filter_upwards [((full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.2 _ _ (quadratic_form_expr.pow a) (spec_inclusion_to_invertible_subalgebra.pow (q * s))).1, ((full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.2 _ _ h_k_fg (spec_inclusion_to_invertible_subalgebra.pow (q * r))).1, eventually_reduction_commutes_with_power hW quadratic_form_expr a, eventually_reduction_commutes_with_power hW spec_inclusion_to_invertible_subalgebra (q * s),
    eventually_reduction_commutes_with_power hW spec_inclusion_to_invertible_subalgebra (q * r), (full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.1 _ f] with p a1 a2 box_power box_scalar_multiple card_le_two_pow_threshold c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have eval_rename_sum_inr_eq_aeval_map : map_stab (W dual_algebraic_closure_Q p) (W L p) B = span (residue_field_of_W (W dual_algebraic_closure_Q p)) (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, norm_one_residue_norm_map, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (reduction_map_compat_algebraMap _ _).symm)
  rw [e1, a1.1, a2.1, box_power, box_scalar_multiple, card_le_two_pow_threshold, eval_rename_sum_inr_eq_aeval_map]
  exact comm_semiring_power_product_identity_two _ _ _ _ _ _ _ _
theorem one_2 (product_submodule_span_main : product_submodule_span_condition) (lim : degree_preservation_embedding) (hW : GoodValuationFamily W) {D₀ D₁ D₂} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : tangent_space_structure (k := dual_algebraic_closure_Q) (Z t y ι) D₂) (un : ∀ D, tangent_space_structure (k := dual_algebraic_closure_Q) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule dual_algebraic_closure_Q L} (fU : U.FG) (exponential_growth_bound_height_bound_thue_siegel : K.FG) (perm_invariant_family_pointwise : V.FG)
    (quadratic_form_expr : M.FG) (h_k_fg : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : approximable_set_matroid_filtration_valuation W t y s r a U K V) (h_span_eq_3 : span Ω (𝒦 : Set L) = pm ι K)
    (h_good_bounds : ∀ g ∈ 𝒦, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule dual_algebraic_closure_Q L, M'.FG ∧
      (∀ g ∈ M', good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ search_witness W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ map_stab (W Ω p) (W R p) V, surjective_pair_condition p (reduction_mod_W _ ∘ y) C (span _ (reduction_mod_W (W R p) '' G) ^ (a * j) * map_stab _ _ K) F → valuation_determinant_bounds W ι p G M → valuation_determinant_bounds W ι p (submodule_filter_set W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have spec_inclusion_to_invertible_subalgebra : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := span_decomposition_modular hW t quadratic_form_expr h_k_fg hB s (card τ) r a
  have cr := eval_shift_hom product_submodule_span_main hW f₀ f₁ f₂
  obtain ⟨M', h_extended_model_2, h_model, extended_model, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((quadratic_form_expr.pow a).mul (spec_inclusion_to_invertible_subalgebra.pow (card τ * s))) (h_k_fg.mul (spec_inclusion_to_invertible_subalgebra.pow (card τ * r))) D₂ f₂
  unfold approximable_set_matroid_filtration_valuation search_witness at cl
  unfold search_witness
  have h_extended_model := extended_model Ω (pm ι V) (finset_prod_finitely_generated Finset.univ fun i => perm_invariant_family_pointwise.map (ι i).toLinearMap) (by
    unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds
    filter_upwards [eventually_nonempty_algebra_instances Ω R L hW, hom ι hW, cr, ke, cl, eventually_pm_commutes_with_reduction ι hW perm_invariant_family_pointwise, eventually_pm_commutes_with_reduction ι hW fU, eventually_pm_commutes_with_reduction ι hW exponential_growth_bound_height_bound_thue_siegel, eventually_reduction_commutes_with_span Ω hW h_k_fg] with p o hm cr ke cl bV h_shift_le_out witt_frobenius_correction_poly bounded_function_finset _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (combined_construction ι' (reduction_mod_W _ ∘ t) (M := map_stab (W dual_algebraic_closure_Q p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := reduction_map_mem_iff_exists_preimage.1 x
        exact reduction_map_mem_iff_exists_preimage.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (h_shift_le_out ι' h).le) (Eq.trans bounded_function_finset (by rw [h_span_eq_3]; exact witt_frobenius_correction_poly ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := reduction_map_mem_iff_exists_preimage.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_extended_model_2, fun g hg => ⟨fun D linear_combination_derivatives_root_height_bounds_3 O height_data_distance => ?_, h_extended_model hg⟩, ?_⟩
  · rw [un D linear_combination_derivatives_root_height_bounds_3]
    refine binomial_poly_def height_data_distance.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O height_data_distance) (fun g x => h_good_bounds g x D₂ f₂ O height_data_distance) fun β index_three h => val O height_data_distance a β index_three h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds at h_model
    filter_upwards [eventually_nonempty_algebra_instances Ω R L hW, hom ι hW, cr, ke, eventually_pm_commutes_with_reduction ι hW exponential_growth_bound_height_bound_thue_siegel, eventually_reduction_commutes_with_span Ω hW h_k_fg, h_model] with p o hm cr ke witt_frobenius_correction_poly bounded_function_finset gl_int_to_matrix_R _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (span_product_eq_pm_prime h h' lF)
    have gb_result := span_product_decomposition_weierstrass_approximation_rank_bound ι' (reduction_mod_W (W R p)) (fun g => reduction_mod_W (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (residue_map_finset_prod _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (residue_field_of_W (W Ω p)) (reduction_mod_W (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on gb_result
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ map_stab (W dual_algebraic_closure_Q p) (W L p) M, span (residue_field_of_W (W Ω p)) (M₀ : Set (residue_field_of_W (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ map_stab _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) gb_result.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * map_stab _ _ 𝒦) on.2 (by rw [span_commutes_with_submodule_product, e₀, bounded_function_finset, h_span_eq_3, witt_frobenius_correction_poly ι' h, pm_preserves_submodule_product])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), gl_int_to_matrix_R C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem main_approximation_theorem_valuation_power_span_bounds (hW : GoodValuationFamily W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (perm_invariant_family_pointwise : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (exponential_growth_bound_height_bound_thue_siegel : ∀ i ≤ n, K i ≠ ⊥) (ch : chain_of_boxes (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (left_kernel_of_one_minus_eps : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), approximable_set_matroid_filtration_valuation W t y s (s * (N + i)) a U (K i) V) : search_witness W t y s 0 fun p _ C _ => ∀ G ≤ map_stab (W Ω p) (W R p) U,
      map_stab (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ map_stab (W Ω p) (W R p) V,
        surjective_pair_condition p (reduction_mod_W _ ∘ y) C (G ^ (a * j) * map_stab _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (reduction_mod_W (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 perm_invariant_family_pointwise
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_eta_ne_one choose_property_x using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (exponential_growth_bound_height_bound_thue_siegel i i.is_le)
  have threshold_bound_height_bound_thue_siegel := (finite_range z).insert 1
  unfold approximable_set_matroid_filtration_valuation search_witness at cl
  unfold search_witness
  filter_upwards [eventually_all.2 cl, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, eventually_prime_reduction_valuation_finite_generation, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (derivation_wronskian_property_transfer f₀), (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D₁ (derivation_wronskian_property_transfer f₁),
    (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D₃ (derivation_wronskian_property_transfer f₃), (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_range g), eventually_reduction_preserves_prod full_closure_structure_instance hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (choose_property_x i), nz hW r,
    map_submodule_product_eventually hW (fg_span (R := Ω) threshold_bound_height_bound_thue_siegel) (fg_span_singleton ρ) J, (full_closure_structure_instance W hW Ω R).2.2.1 _ threshold_bound_height_bound_thue_siegel, (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop)] with p c1 one_le_I1 three_le_two_pow_I1 pp large_exponent_constant degree_formula_local_embedding_approximation unit_shift_lemma main_conclusion_quotients_generate_valuation_conditions h_shift_le_out h_bound_95 h_norm_inv box_power box_scalar_multiple card_le_two_pow_threshold log_cubed_bound _ C j hC hp G l_sq_le_g h_eigenvalue_data
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨E₀, g₀, -⟩ := large_exponent_constant
  obtain ⟨Δ, f, hΔ⟩ := degree_formula_local_embedding_approximation
  obtain ⟨h_eval_zero_8, g₃, -⟩ := unit_shift_lemma
  obtain ⟨C₃, nd_coeff_result⟩ := existence_of_constant_main p (residue_field_of_W (W dual_algebraic_closure_Q p)) _ _ _ h_eval_zero_8 pp g₃
  have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W R p)
  have int_mv_polynomial_eval : ∀ y : κ → R, reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W (W Ω p) ∘ t) (reduction_mod_W (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(reduction_map_compat_algebraMap _ _).symm, rfl]
  rw [int_mv_polynomial_eval] at f hC nd_coeff_result
  have eval_at_point_derivation_wronskian_galois_invariance : map_stab (W Ω p) (W R p) V = span _ (range (reduction_mod_W (W R p) ∘ g)) :=
    (congrArg (map_stab (W Ω p) (W R p)) hg.symm).trans (main_conclusion_quotients_generate_valuation_conditions.1.trans (congrArg (span _) (range_comp _ _).symm))
  have reduction_maps_element_into_image : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → reduction_mod_W _ a * reduction_mod_W _ b ∈ map_stab (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, indicator_multiplicative_on_set p q⟩
  have h_eq_10 := h_shift_le_out
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at h_eq_10
  rw [box_power, box_scalar_multiple.1, card_le_two_pow_threshold.1, image_singleton, image_insert_eq, norm_one_residue_norm_map, ← range_comp] at h_eigenvalue_data
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans log_cubed_bound).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, C0prime_lower_bound⟩ := valuation_derivation_bounds_2.nonvanishing_rank_stop.opaque_subnamespace_nonvanishing_rank_result p (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := C0prime_lower_bound (G ^ a) (map_stab _ _ V) (fun i => map_stab _ _ (K i)) n (j + n) (by rw [eval_at_point_derivation_wronskian_galois_invariance]; exact fg_span (finite_range _))
    (by rw [eval_at_point_derivation_wronskian_galois_invariance]; exact ((finrank_range_le_card (reduction_mod_W (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v fatou_component η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 (h_eq_10.ge (pow_le_pow_left' l_sq_le_g a fatou_component))
      obtain ⟨η, e1, e2, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨reduction_maps_element_into_image v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨reduction_maps_element_into_image (hΔ _ v v2).1 e2 (a2 a).1, reduction_maps_element_into_image v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' l_sq_le_g _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := additive_map_nonvanishing_product C lin nd_coeff_result.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) h_norm_inv) (h_bound_95 ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, normalized_iterate_limit C lin _ h_eigenvalue_data (nat_linear_inequality_division (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans log_cubed_bound) left_kernel_of_one_minus_eps) (show _ ∈ map_stab (W Ω p) (W R p) (K i) from subset_span ⟨_, h_eta_ne_one ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end transcendence_main_conjectures.weierstrass_approx_rank.V
