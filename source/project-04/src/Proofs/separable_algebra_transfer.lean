import Proofs.graded_module_annihilation
import Proofs.transcendence_basis_transfer_2
import Proofs.submodule_power_identity
import Proofs.frobenius_transfer_monomial
import Proofs.residue_ring_hom_props
import Proofs.derivation_adjoin_trace
import Proofs.reduction_valuation_finite_generation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.nonvanishing_rank_stop
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule (eventually_reduction_preserves_span_power reduction_map_compat_algebraMap residue_map_surjective_residue_ring_homomorphism norm_one_residue_norm_map eventually_prime_reduction_valuation_finite_generation)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem finitely_generated_over_Q_transfer {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { char_zero_extension dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem limit_result_composition_covering_transfer_prime_ideals (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (coepp_transfer : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (lim : derivation_approximation_framework.degree_preservation_embedding) : derivation_approximation_framework.main_conclusion_two := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb successor_x _ _ W hW m m1 N ρ V K perm_invariant_family_pointwise hV hK
  have full_closure_structure_instance : transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_module_structure dual_algebraic_closure_Q := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance
  have cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated dual_algebraic_closure_Q R := tangent_struct.trans successor_x.fg
  have _b := finitely_generated_over_Q_transfer tangent_struct
  have _c := finitely_generated_over_Q_transfer cubic_polynomial_derivation_existence_localization
  obtain ⟨D', tsum_of_false_is_zero, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q R cubic_polynomial_derivation_existence_localization (τ ⊕ κ) _ (transcendence_basis_glue tb successor_x.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q Ω tangent_struct τ t tb).1
  have rel := (coepp_transfer dual_algebraic_closure_Q Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr tsum_of_false_is_zero successor_x (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, integrated_slice_measure, rfl⟩ := Submodule.fg_def.1 perm_invariant_family_pointwise
  have param_power := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] C j J, p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ map_stab (W Ω p) (W R p) (span Ω v) ^ (J - i) * map_stab _ _ (K i), C g ∈ map_stab (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, mono_product_construction, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := dual_algebraic_closure_Q) param_power).pow n
    have f2 := fun n => (fg_span (R := dual_algebraic_closure_Q) integrated_slice_measure).pow n
    have parametric_hypotheses_imply_cardinality_bound := (f2 e).mul (fg_span mono_product_construction)
    obtain ⟨M, -, kernel_induced_distance, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul parametric_hypotheses_imply_cardinality_bound) D' tsum_of_false_is_zero
    have evaluation_subspace : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o => (rel O o _ _ _).1 (by
      have o' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O := o.val_tendsto_inf
      have t0 : span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω R ∘ t))) ≤ pred_submodule D' 0 1 dual_algebraic_closure_Q o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [pred_zero_iff.2 (map_one _).le, pred_zero_iff.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span dual_algebraic_closure_Q v ≤ pred_submodule D' (a + 1) 1 dual_algebraic_closure_Q o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((hV x).1 (subset_span hx) O o)
      have kronecker_delta_index : span dual_algebraic_closure_Q w ≤ pred_submodule D' ((a + 1) * (N + i)) 1 dual_algebraic_closure_Q o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((hK i hi).2 x (hw.le (subset_span hx)) O o)
      have g1 := pred_submodule_mul (pred_submodule_pow t0 (Fintype.card τ * (a + 1))) (pred_submodule_pow v0 a)
      have g2 := pred_submodule_mul (pred_submodule_pow t0 (Fintype.card τ * r)) (pred_submodule_mul (pred_submodule_pow v0 e) kronecker_delta_index)
      simp only [mul_zero, zero_add, one_pow, mul_one] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      have := hM O o' a 1 one_ne_zero (.inr (by rw [map_one, one_pow, one_pow]; exact ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩)) g hg
      rwa [map_one] at this)
    filter_upwards [kernel_induced_distance, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.adjoin_separable⟩, eventually_prime_reduction_valuation_finite_generation,
      (eventually_ge_atTop r).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop), ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (Fintype.card τ * r)) parametric_hypotheses_imply_cardinality_bound).1, ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f2 e) (fg_span mono_product_construction)).1, eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (Fintype.card τ * (a + 1)),
      eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (Fintype.card τ * r), eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q integrated_slice_measure a, eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q integrated_slice_measure e, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.1 w mono_product_construction, (full_closure_structure_instance W hW Ω R).2.2.1 v integrated_slice_measure,
      (full_closure_structure_instance W hW Ω R).2.2.1 w mono_product_construction] with p kernel_induced_distance one_le_I1 three_le_two_pow_I1 fr hp pr box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp h_bound_le_threshold c1 c2 _ C j J hC hj left_kernel_of_one_minus_eps g hg
    obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
    obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have analytic_function_properties : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at left_kernel_of_one_minus_eps
      omega
    have e1 : reduction_mod_W (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W _ ∘ t)) := by
      rw [image_insert_eq, norm_one_residue_norm_map, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (reduction_map_compat_algebraMap _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine additive_map_span_extension (k := residue_field_of_W (W dual_algebraic_closure_Q p)) p C hC.lin (reduction_mod_W _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := kernel_induced_distance C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [box_power.1, box_scalar_multiple.1, card_le_two_pow_threshold.1, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold.1, hensel_lemma_uniqueness, e1, ← p1, ← analytic_function_properties]
      exact hx)
    exact subset_span ⟨x', evaluation_subspace x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end derivation_approximation_framework.nonvanishing_rank_stop
