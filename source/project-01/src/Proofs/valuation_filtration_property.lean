import Proofs.filtration_approximation_properties
import Proofs.separable_algebra_transfer
import Proofs.valuation_power_equiv

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_filtration_powers
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open transcendence_bounded_freeness.char_zero_reduction_valuation.theta_nonvanishing_bound (eventually_reduction_preserves_span_power reduction_map_compat_algebraMap residue_map_surjective_residue_ring_homomorphism norm_one_residue_norm_map eventually_prime_reduction_valuation_finite_generation)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open derivation_approximation_framework.nonvanishing_rank_stop (finitely_generated_over_Q_transfer additive_map_span_extension hensel_lemma_uniqueness)
theorem valuation_mul_power_equiv {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    tale_point_data D O m (g * π ^ q) 1 ↔ tale_point_data D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => valuation_mul_pow_equiv _ n g q _
theorem filtration_property_from_hypotheses (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (range_x_subset_elim_x_y : derivation_approximation_framework.poly_property_implication) (lim : derivation_approximation_framework.pair_containment_implies) : derivation_approximation_framework.filtration_property := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ tangent_struct tb fin_rank_congruence _ _ W hW m m1 N ρ V K perm_invariant_family_pointwise hV hK
  have full_closure_structure_instance : transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_module_structure dual_algebraic_closure_Q := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance
  have rel_n_e_definable : field_extension_finitely_generated dual_algebraic_closure_Q R := tangent_struct.trans fin_rank_congruence.fg
  have _b := finitely_generated_over_Q_transfer tangent_struct
  have _c := finitely_generated_over_Q_transfer rel_n_e_definable
  obtain ⟨D', weighted_homogeneous_sum_height_bounds, -⟩ := (main_result_6_2 dual_algebraic_closure_Q R rel_n_e_definable (τ ⊕ κ) _ (transcendence_basis_glue tb fin_rank_congruence.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (main_result_6_2 dual_algebraic_closure_Q Ω tangent_struct τ t tb).1
  have rel := (range_x_subset_elim_x_y dual_algebraic_closure_Q Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr weighted_homogeneous_sum_height_bounds fin_rank_congruence (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, integrated_slice_measure, rfl⟩ := Submodule.fg_def.1 perm_invariant_family_pointwise
  have param_power := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] C j J, p_basis_structure p (real_span_lie (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ d_minus (W Ω p) (W R p) (span Ω v) ^ (J - i) * d_minus _ _ (K i), C g ∈ d_minus (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, mono_product_construction, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := dual_algebraic_closure_Q) param_power).pow n
    have f2 := fun n => (fg_span (R := dual_algebraic_closure_Q) integrated_slice_measure).pow n
    have pair_three_eq_not := (f2 e).mul (fg_span mono_product_construction)
    obtain ⟨M, -, gt_implies_trivial_gt, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul pair_three_eq_not) D' weighted_homogeneous_sum_height_bounds
    have evaluation_subspace : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (valuation_mul_power_equiv u.1).2 ((rel O o _ _ _).1 (by
      have o' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O := o.alg_indep_elim
      have t0 : span dual_algebraic_closure_Q (insert 1 (range (algebraMap Ω R ∘ t))) ≤ pred_submodule D' 0 1 dual_algebraic_closure_Q o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [pred_zero_iff.2 (map_one _).le, pred_zero_iff.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span dual_algebraic_closure_Q v ≤ pred_submodule D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.one_2 O))) dual_algebraic_closure_Q o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((valuation_mul_power_equiv u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have kronecker_delta_index : span dual_algebraic_closure_Q w ≤ pred_submodule D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.one_2 O))) dual_algebraic_closure_Q o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((valuation_mul_power_equiv u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := pred_submodule_mul (pred_submodule_pow t0 (Fintype.card τ * (a + 1))) (pred_submodule_pow v0 a)
      have g2 := pred_submodule_mul (pred_submodule_pow t0 (Fintype.card τ * r)) (pred_submodule_mul (pred_submodule_pow v0 e) kronecker_delta_index)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.one_2 O = 0
      · simp only [ceiling_division_zero (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, valuation_inverse_power_strictly_increasing _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [gt_implies_trivial_gt, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.adjoin_separable⟩, eventually_prime_reduction_valuation_finite_generation,
      (eventually_ge_atTop r).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop), ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f1 (Fintype.card τ * r)) pair_three_eq_not).1, ((full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.2 _ _ (f2 e) (fg_span mono_product_construction)).1, eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (Fintype.card τ * (a + 1)),
      eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q param_power (Fintype.card τ * r), eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q integrated_slice_measure a, eventually_reduction_preserves_span_power full_closure_structure_instance hW dual_algebraic_closure_Q integrated_slice_measure e, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).2.2.1 w mono_product_construction, (full_closure_structure_instance W hW Ω R).2.2.1 v integrated_slice_measure,
      (full_closure_structure_instance W hW Ω R).2.2.1 w mono_product_construction] with p gt_implies_trivial_gt one_le_I1 one_le_two_pow_nat fr hp pr box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp h_bound_le_threshold c1 c2 _ C j J hC hj left_kernel_of_one_minus_eps g hg
    obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
    obtain ⟨⟨_⟩, -⟩ := one_le_two_pow_nat
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have galois_sum_bound : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at left_kernel_of_one_minus_eps
      omega
    have e1 : real_span_lie (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (lattice_structure (W Ω p)) (lattice_structure (W R p)) ∘ real_span_lie _ ∘ t)) := by
      rw [image_insert_eq, norm_one_residue_norm_map, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (reduction_map_compat_algebraMap _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine additive_map_span_extension (k := lattice_structure (W dual_algebraic_closure_Q p)) p C hC.lin (real_span_lie _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := gt_implies_trivial_gt C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [box_power.1, box_scalar_multiple.1, card_le_two_pow_threshold.1, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold.1, hensel_lemma_uniqueness, e1, ← p1, ← galois_sum_bound]
      exact hx)
    exact subset_span ⟨x', evaluation_subspace x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end derivation_approximation_framework.valuation_filtration_powers
