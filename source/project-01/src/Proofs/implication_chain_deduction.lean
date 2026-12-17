import Proofs.diophantine_implication_chains
import Proofs.derivative_valuation_submodule
import Proofs.derivation_adjoin_valuation
import Proofs.divisibility_composition
import Proofs.ideal_field_point_existence
import Proofs.prime_ideal_generator_lift
import Proofs.homogeneous_ideal_transfer_2

set_option autoImplicit false
namespace ideal_saturation_main_theorems.D
open MvPolynomial hiding funext
open IsLocalRing ideal_saturation_main_theorems.B ideal_saturation_main_theorems.B.approximation_hypotheses_valuation_definitions transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
theorem implication_chain_D : extended_hypotheses_bundle → prime_ideal_approximation_property_main_implication_chain_4 → system_compactness_condition → derivation_valuation_bound_condition_main_implication_chain_4 := by
  intro o bound_card_product_function_space pr N n d a b K _ _ O I m sum_is_type_fn R _ _ x V y D d_dx2 ⟨hV, v3, bound_g_by_beta_J⟩ G_composition
  obtain ⟨-, -, w_field_2, e₀, cn⟩ := bound_card_product_function_space N n d a b K O I m sum_is_type_fn
  have nN : n + 1 ≤ N := ((o.f_is_additive N n O _).2 sum_is_type_fn).2.2 inferInstance
  have mem_span_singleton_iff_dvd : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have h_proj_onto_lie : saturation_2 I = I := le_antisymm (W.ideal_theory_prime.height_one_ideal m).2 (index_type_main.ideal_leq_radical I)
  obtain ⟨ψ, hψ, aeval_homogeneous_scaling_independence_valuation⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have left_kernel_of_one_minus_eps : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (iterated_tower_bounds.poly_norm O.subtype k f ▸ ((o.f_is_additive N n K I).1 d a b m).2.1 _ h k)
  have partial_function_with_tag_type : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (aeval_homogeneous_scaling_independence_valuation x f).symm.trans ((d_dx2.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => w_field_2 l (index_type_main.ideal_leq_radical _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((d_dx2.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have algebraic_integer_denominator_bound : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.trivial_type_class.trivial_ideal_case sum_is_type_fn.smooth
  simp only [aeval_homogeneous_scaling_independence_valuation] at v3 bound_g_by_beta_J
  generalize I.comap (map O.subtype) = J at v3 bound_g_by_beta_J mem_span_singleton_iff_dvd left_kernel_of_one_minus_eps partial_function_with_tag_type can cn
  have analytic_shift : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, is_pull_family J (φ.comp (residue O)) w → ∀ f ∈ witt_vector_algebra_map J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((index_type_main.vanishes_iff_vanishes_after_localization _ φ w).2 ((index_type_main.invariant_under_automorphism _ J φ w).2 h)).2 _ q)
  generalize witt_vector_algebra_map J = P at v3 bound_g_by_beta_J cn analytic_shift
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have bounded_nat_quantifier_transfer : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, coefficient_bound_via_inverses, root_in_subfield⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have term_one_x : ∀ l, z l l = 1 := fun l => (coefficient_bound_via_inverses l l).trans (div_self (x0 l))
  have main_bounded_result : ∀ l (f : exponential_map_posdef N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← root_in_subfield, iterated_tower_bounds.successor_via ψ _ _ h, inv_pow, div_eq_inv_mul]
  have integrality_of_jacobian_radical_rat : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [main_bounded_result l _ _ h, partial_function_with_tag_type f q k h, zero_div]
  have mem_zero_locus_iff : ∀ l (f : exponential_map_posdef N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [main_bounded_result l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : exponential_map_posdef N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (mem_zero_locus_iff l f k h).1).eq_of_not_lt (mt (mem_zero_locus_iff l f k h).2.1 a)
  have h_z_in_v_2 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (mem_zero_locus_iff l (X j) 1 (isHomogeneous_X _ j)).1
  have eval_in_v : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (mem_zero_locus_iff (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have height_one_spectrum_at_five : ∀ l (w : R), ∃ (c : K) (f g : exponential_map_posdef N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, e⟩ := bound_g_by_beta_J w
    exact ⟨c, f, g, v1 l f s box_power card_le_two_pow_threshold, v1 l g s box_scalar_multiple complex_expression_le_bound, by
      rw [main_bounded_result l f s box_power, main_bounded_result l g s box_scalar_multiple, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have fin2_decompose : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → exponential_map_posdef N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (det_update_col_def F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (det_update_col_def F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := approximation_hypotheses_valuation_definitions.sigma_tendsto_at_top U x0
    simp only [← coefficient_bound_via_inverses] at hl
    obtain ⟨φ, w, -, b, e⟩ := zmod_matrix_is_integer_lift ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (term_one_x l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : exponential_map_posdef N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := iterated_tower_bounds.all left_kernel_of_one_minus_eps (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (one_valuation.1 (un f s r t)).1 (integrality_of_jacobian_radical_rat l₀ f q s r)
    obtain ⟨l, integral_operator_analytic⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := iterated_tower_bounds.fin2_decompose o.local_ring_unit_property_2 o.gen _ left_kernel_of_one_minus_eps can x' l integral_operator_analytic on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have off_diagonal_block : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, coefficient_bound_via_inverses, coefficient_bound_via_inverses, coefficient_bound_via_inverses, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (analytic_shift k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [off_diagonal_block]
      exact mul_mem (one_valuation.1 u1).2.2 (hl j)
    · rw [off_diagonal_block, iterated_tower_bounds.successor_via ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have color_weight_function : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → exponential_map_posdef N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (det_update_col_def F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (wronskian_2x2 D u) ≤ V.valuation (wronskian_2x2 D fun k => z l (S k)) := fun l S F κ pair_zero_eq_eq a r u hu => approximation_hypotheses_valuation_definitions.bound D fun i => by
    have k := valuation_of_eval_in_submodule D ψ eval_in_v (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_z_in_v_2 l) F κ pair_zero_eq_eq a
      (M := Submodule.span V (Set.range fun k => approximation_hypotheses_valuation_definitions.adjugate_times_eval D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, term_one_x, show approximation_hypotheses_valuation_definitions.adjugate_times_eval D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, box_power, box_scalar_multiple, e⟩ := height_one_spectrum_at_five l (u i)
    have c_in_o : c ∈ O := algebraic_integer_denominator_bound c (iterated_tower_bounds.const_nat_is_pred (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, box_power, box_scalar_multiple, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, c_in_o⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, c_in_o⟩]
    exact isomorphic_extension_criterion D (a := ⟨_, mul_mem (eval_in_v _) (one_valuation.1 box_power).2.1⟩) (b := ⟨_, (one_valuation.1 box_scalar_multiple).2.1⟩) (one_valuation.1 box_scalar_multiple).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, infinite_place_coefficient_data, f₀, -, -, u₀, r₀⟩ := fin2_decompose V eval_in_v
  have c₀ := color_weight_function l₀ S₀ F₀ infinite_place_coefficient_data (fun j => integrality_of_jacobian_radical_rat _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := iterated_tower_bounds.nonvanishing_determinant_over_dvr (V := V) D (fun w => by
    obtain ⟨c, f, g, box_power, box_scalar_multiple, e⟩ := height_one_spectrum_at_five l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, box_power, box_scalar_multiple, div_one]) G_composition.dual
  have product_triple_homomorphism := nz u0 (c₀ u hu)
  refine ⟨_, product_triple_homomorphism, c₀, fun M g gt_implies_trivial_gt le U hU => ?_⟩
  have psi_in_u : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, preirreducible_mem, scaled_composite_construction, h_scaled_construction, r⟩ := fin2_decompose U psi_in_u
  refine ⟨fun k => z l (S k), fun k => preirreducible_mem _, ?_⟩
  rw [one_mul]
  have h_tangent_struct : derivation_approximation_framework.tangent_space_structure (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ homogeneous_valuation_membership.sqrt_expression_nr n) := by
    have := homogeneous_valuation_membership.G_composition (homogeneous_valuation_membership.sqrt_expression_nr n) G_composition
    rwa [show y ∘ homogeneous_valuation_membership.sqrt_expression_nr n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (det_update_col_def F id κ)) = 1 →
      W.valuation g ≤ W.valuation (wronskian_2x2 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← root_in_subfield] at e
    simp only [coefficient_bound_via_inverses] at b ⊢
    exact (o.valuation_bound_adjoin N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨bounded_nat_quantifier_transfer, fun j => partial_function_with_tag_type _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (d_dx2.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_tangent_struct
      (homogeneous_valuation_membership.gt_implies_trivial_gt (homogeneous_valuation_membership.sqrt_expression_nr n) gt_implies_trivial_gt) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, h_scaled_composite⟩ := one_valuation.1 scaled_composite_construction
  have le' := color_weight_function l S F κ (fun j => integrality_of_jacobian_radical_rat _ _ (f1 j).1 _ (f1 j).2) h_scaled_construction r _ fun k => h_z_in_v_2 l₀ (S₀ k)
  have product_triple_le := nz product_triple_homomorphism le'
  have div_in_ring := (valuation_le_power_iff_div_in_ring product_triple_le M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := iterated_tower_bounds.coeff_invert_map O.subtype left_kernel_of_one_minus_eps
  have energy_function_graded_submodule_complex_bounds : good_hypothesis (span_2 O.subtype G) x := ⟨bounded_nat_quantifier_transfer, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg saturation_2 mem_span_singleton_iff_dvd).trans h_proj_onto_lie)) f).trans (d_dx2.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := derivation_adjoin_and_valuation_subring.lift_fraction_ring (top_le_iff.1 (d_dx2.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have filter_bilinear_form_step : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.h_subalgebra_smooth N _ d₁ K R _ (span_2 O.subtype G) x l (fun j => (g1 j).2.map _)
    (iterated_tower_bounds.mollified_smooth o.gen o.unit_ratio_nonvanishing (fun j => (g1 j).2.map _) (iterated_tower_bounds.implication_chain_3 _ can g2) energy_function_graded_submodule_complex_bounds) energy_function_graded_submodule_complex_bounds (x0 l)
  have exponential_growth_bounds_4 := o.valuation_transfer_6 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have choose_good_lift : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (coefficient_bound_via_inverses l j).symm⟩
  have ab_det_eval : eval₂ ψ (z l) (det_update_col_def F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) choose_good_lift
  obtain ⟨s, hs⟩ := hermitian_norm _ ab_det_eval δ0 fun W a b => (valuation_le_power_iff_div_in_ring product_triple_le M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (choose_good_lift j)) (one_valuation.2 ⟨δ0, a _ ab_det_eval, b⟩))
  have sV := mul_mem (pow_mem (one_valuation.1 h_scaled_construction).2.1 s) div_in_ring
  rw [valuation_le_power_iff_div_in_ring product_triple_le M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem h_scaled_composite s) ?_
  rw [← funext (coefficient_bound_via_inverses l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, monotone_in_g_independence_valuation, e⟩ := exists_homogeneous_representative (algebraMap K R) (term_one_x l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, term_one_x, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have h_mul := (isHomogeneous_X_pow l e₀).mul monotone_in_g_independence_valuation
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV h_mul ⊢
  have zero_mem_I : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← root_in_subfield, aeval_def, iterated_tower_bounds.successor_via _ _ _ h, ← aeval_def, (d_dx2.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [zero_mem_I f' q h_mul]
    exact zero_mem _
  obtain ⟨c, f₁, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := cn f' _ (Nat.le_add_right _ _) h_mul q
  have e2 := zero_mem_I _ card_le_two_pow_threshold (h_mul.sub ((box_power.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, aeval_homogeneous_scaling_independence_valuation, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (algebraic_integer_denominator_bound c (iterated_tower_bounds.const_nat_is_pred (v1 l f₁ _ box_power box_scalar_multiple) sV))) (eval₂_mem (fun _ _ => psi_in_u _) preirreducible_mem)
end ideal_saturation_main_theorems.D
