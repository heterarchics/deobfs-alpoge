import Proofs.good_valuation_transfer
import Proofs.derivative_valuation_submodule
import Proofs.derivation_adjoin_valuation
import Proofs.divisibility_composition
import Proofs.prime_ideal_properties

set_option autoImplicit false
namespace ideal_saturation_main_theorems.B
open MvPolynomial hiding funext
open approximation_hypotheses_valuation_definitions transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
theorem ambient_hypotheses_imply_valuation_bound : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → valuation_bound_under_adjoin → derivation_bound_statement := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m sum_is_type_fn d_dx2 V y D ⟨hV, un, v3, bound_g_by_beta_J⟩ G_composition
  obtain ⟨c, -, hc⟩ := o.discrete_val_span
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m sum_is_type_fn q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m sum_is_type_fn q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.f_is_additive N n O _).2 sum_is_type_fn).2.2 inferInstance
  have mem_span_singleton_iff_dvd : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, h_proj_onto_lie, w_field_2⟩ := ideal_saturation_main_theorems.W.ideal_theory_prime_homogeneous.bounded_product_transfer o.sat m
  obtain ⟨ψ, hψ, aeval_homogeneous_scaling_independence_valuation⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have nested_aeval_evaluation_map : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (aeval_homogeneous_scaling_independence_valuation _).symm.trans ((d_dx2.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [aeval_homogeneous_scaling_independence_valuation] at v3 bound_g_by_beta_J
  generalize I.comap (map O.subtype) = J at sum_is_type_fn v3 bound_g_by_beta_J st mem_span_singleton_iff_dvd
  subst st
  have can : exists_good_kahler_form n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := sum_is_type_fn.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => w_field_2 l ((d_dx2.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have bounded_nat_quantifier_transfer : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, coefficient_bound_via_inverses, root_in_subfield⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have term_one_x : ∀ l, z l l = 1 := fun l => (coefficient_bound_via_inverses l l).trans (div_self (x0 l))
  have main_bounded_result : ∀ l (f : exponential_map_posdef N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← root_in_subfield, derivation_adjoin_and_valuation_subring.successor_via ψ h, inv_pow, div_eq_inv_mul]
  have h_eval_g_is_zero : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [main_bounded_result l _ _ (hd j), nested_aeval_evaluation_map, zero_div]
  have integrality_of_jacobian_radical_rat : ∀ l, ∀ f ∈ saturation_2 (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((term_one_x l).symm.trans (congrFun h l)), h_eval_g_is_zero l⟩)).2
  have construct_submodule_family : ∀ l, ∀ f ∈ saturation_2 (saturation_2 (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, integrality_of_jacobian_radical_rat l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, term_one_x, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize saturation_2 (saturation_2 (gen G) ⊔ Ideal.span {C π}) = P at v3 bound_g_by_beta_J construct_submodule_family
  have mem_zero_locus_iff : ∀ l (f : exponential_map_posdef N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [main_bounded_result l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : exponential_map_posdef N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (mem_zero_locus_iff l f k h).1).eq_of_not_lt (mt (mem_zero_locus_iff l f k h).2.1 a)
  have h_z_in_v_2 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (mem_zero_locus_iff l (X j) 1 (isHomogeneous_X _ j)).1
  have eval_in_v : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (mem_zero_locus_iff (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have fin2_decompose : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (det_update_col_def G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := approximation_hypotheses_valuation_definitions.sigma_tendsto_at_top U x0
    simp only [← coefficient_bound_via_inverses] at hl
    obtain ⟨φ, w, -, b, e⟩ := zmod_matrix_is_integer_lift ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.local_ring_unit_property_2 N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (term_one_x l))) fun j => Subtype.ext ((e _).trans (h_eval_g_is_zero l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have color_weight_function : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), det_update_col_def G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (wronskian_2x2 D u) ≤ V.valuation (wronskian_2x2 D fun k => z l (S k)) := fun l S ι κ a r u hu => approximation_hypotheses_valuation_definitions.bound D fun i => by
    have k := valuation_of_eval_in_submodule D ψ eval_in_v (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_z_in_v_2 l) (fun i => G (ι i)) κ (fun i => h_eval_g_is_zero l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => approximation_hypotheses_valuation_definitions.adjugate_times_eval D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, term_one_x, show approximation_hypotheses_valuation_definitions.adjugate_times_eval D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, box_power, box_scalar_multiple, card_le_two_pow_threshold, e⟩ := bound_g_by_beta_J _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← main_bounded_result l f s box_power, ← main_bounded_result l g s box_scalar_multiple]
    exact isomorphic_extension_criterion D (a := ⟨_, (mem_zero_locus_iff l f s box_power).1⟩) (b := ⟨_, (mem_zero_locus_iff l g s box_scalar_multiple).1⟩) (one_valuation.1 (v1 l g s box_scalar_multiple card_le_two_pow_threshold)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, infinite_place_coefficient_data, -, u₀, r₀⟩ := fin2_decompose V eval_in_v
  have c₀ := color_weight_function l₀ S₀ ι₀ infinite_place_coefficient_data (fun h => ((mem_zero_locus_iff l₀ _ _ (hm ι₀ infinite_place_coefficient_data)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := nonvanishing_determinant_over_dvr D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) G_composition.dual
  have product_triple_homomorphism := nz u0 (c₀ u hu)
  refine ⟨_, product_triple_homomorphism, c₀, fun M g gt_implies_trivial_gt le U hU => ?_⟩
  have psi_in_u : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, preirreducible_mem, scaled_composite_construction, r⟩ := fin2_decompose U psi_in_u
  refine ⟨fun k => z l (S k), fun k => preirreducible_mem _, ?_⟩
  rw [one_mul]
  have h_tangent_struct : derivation_approximation_framework.tangent_space_structure (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ homogeneous_valuation_membership.sqrt_expression_nr n) := by
    have := homogeneous_valuation_membership.G_composition (homogeneous_valuation_membership.sqrt_expression_nr n) G_composition
    rwa [show y ∘ homogeneous_valuation_membership.sqrt_expression_nr n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (det_update_col_def G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (wronskian_2x2 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← root_in_subfield] at e
    simp only [coefficient_bound_via_inverses] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨bounded_nat_quantifier_transfer, nested_aeval_evaluation_map⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (d_dx2.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_tangent_struct
      (homogeneous_valuation_membership.gt_implies_trivial_gt (homogeneous_valuation_membership.sqrt_expression_nr n) gt_implies_trivial_gt) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (lift_to_over_mk ir hU i) preirreducible_mem scaled_composite_construction
  have h_eval_mem : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => psi_in_u _) preirreducible_mem
  obtain ⟨δ0, -, h_scaled_composite⟩ := one_valuation.1 scaled_composite_construction
  have le' := color_weight_function l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := construct_submodule_family l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (det_update_col_def G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (h_eval_mem t) h_scaled_composite)) r _ fun k => h_z_in_v_2 l₀ (S₀ k)
  have product_triple_le := nz product_triple_homomorphism le'
  have div_in_ring := (valuation_le_power_iff_div_in_ring product_triple_le M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨gb_result, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have extend_scalars_submodule_theta_series_lie_algebra : saturation_2 (gen (span_2 O.subtype G)) = I := by
    rw [gb_result]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans mem_span_singleton_iff_dvd.le)).trans h_proj_onto_lie.le) (mem_span_singleton_iff_dvd.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := derivation_adjoin_and_valuation_subring.lift_fraction_ring (top_le_iff.1 (d_dx2.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have filter_bilinear_form_step : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.h_subalgebra_smooth N _ d' K R _ (span_2 O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨bounded_nat_quantifier_transfer, fun f k h => (SetLike.ext_iff.1 extend_scalars_submodule_theta_series_lie_algebra f).trans (d_dx2.1 f k h)⟩ (x0 l)
  have exponential_growth_bounds_4 := o.valuation_transfer_6 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have choose_good_lift : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (coefficient_bound_via_inverses l j).symm⟩
  have ab_det_eval : eval₂ ψ (z l) (det_update_col_def G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) choose_good_lift
  obtain ⟨s, hs⟩ := hermitian_norm _ ab_det_eval δ0 fun W a b => (valuation_le_power_iff_div_in_ring product_triple_le M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (choose_good_lift j)) (one_valuation.2 ⟨δ0, a _ ab_det_eval, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (coefficient_bound_via_inverses l j)⟩) hs
  obtain ⟨t, ht⟩ := approximation_hypotheses_valuation_definitions.map_gl_mul_inv (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (mem_zero_locus_iff l _ _ (hm ι κ)).1 s) div_in_ring) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := exists_homogeneous_representative ψ (term_one_x l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := construct_submodule_family l f ((mem_zero_locus_iff l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [valuation_le_power_iff_div_in_ring product_triple_le M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem h_scaled_composite s) (h_eval_mem t)
end ideal_saturation_main_theorems.B
