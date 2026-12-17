import Proofs.valuation_bound_submodule_2
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter reduction_valuation_roth Submodule
noncomputable section
instance trivial_extension_instance : good_ring 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem eventually_prime_reduction_valuation_finite_generation : ∀ᶠ p in approximation_transfer_3, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem filter_ne_bot : approximation_transfer_3.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem norm_one_residue_norm_map : reduction_mod_W W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem residue_map_surjective_residue_ring_homomorphism : Function.Surjective (reduction_mod_W W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem reduction_map_compat_algebraMap [Algebra K K'] [o : CompatibleResidueMapClass W W'] (a : K) : algebraMap (residue_field_of_W W) (residue_field_of_W W') (reduction_mod_W W a) = reduction_mod_W W' (algebraMap K K' a) := o.monomial_X_mul_ball_containment.2 a
end

variable {W : def_bounded_approximation_arrays_2 𝕜} (full_closure_structure_instance : reduction_preserves_module_structure 𝕜) (hW : GoodValuationFamily W)
include full_closure_structure_instance hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [good_ring 𝕜 K] [Algebra 𝕜 K'] [good_ring 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem eventually_reduction_preserves_prod (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)],
    map_stab (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, map_stab (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(full_closure_structure_instance W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, norm_one_residue_norm_map, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((full_closure_structure_instance W hW K K').2.2.2 _ _ (f i) (finset_prod_finitely_generated s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem eventually_reduction_preserves_span_power {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)],
    map_stab (W K p) (W K' p) (span K s ^ j) = span _ (reduction_mod_W (W K' p) '' s) ^ j := by
  filter_upwards [eventually_reduction_preserves_prod full_closure_structure_instance hW (Finset.range j) fun _ => fg_span (R := K) f, (full_closure_structure_instance W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : dimension_parameters} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [good_ring 𝕜 Ω] [Algebra 𝕜 Y] [good_ring 𝕜 Y] [Algebra 𝕜 R] [good_ring 𝕜 R] [Algebra 𝕜 L] [good_ring 𝕜 L] {S : construction_data_foundations ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [good_ring 𝕜 Ω] [Algebra 𝕜 Y] [good_ring 𝕜 Y] [Algebra 𝕜 R] [good_ring 𝕜 R] in
variable (S) in
theorem g_ideal_decomposition_mod_p (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W 𝕜 p) (W L p)], map_stab (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (reduction_mod_W (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (reduction_mod_W (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((full_closure_structure_instance W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (finset_prod_finitely_generated Finset.univ g)).1, eventually_reduction_preserves_span_power full_closure_structure_instance hW 𝕜 f j,
    eventually_reduction_preserves_prod full_closure_structure_instance hW Finset.univ g, eventually_all.2 fun i => eventually_reduction_preserves_span_power full_closure_structure_instance hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [construction_data_foundations.G, a.1, b, c, Set.image_insert_eq, norm_one_residue_norm_map, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem valuation_reduced_set [IsScalarTower 𝕜 Ω L] (rat : eventually_prime_field_condition) (sec : span_product_decomposition_foundations) (specialization_to_alg_closed_extension : existence_of_bounding_finset 𝕜) (h : S.valid_encoding_structure_conditional_midpoint_protocol 𝕜) {a n e s c r : ℕ} (f : S.normalization_structure a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W 𝕜 p) (W L p)] [CompatibleResidueMapClass (W Ω p) (W L p)] C, p_basis_structure p (reduction_mod_W (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (residue_field_of_W (W Ω p)) (C '' (map_stab (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        map_stab (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      map_stab (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.predicate_closed_under_iterate
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in approximation_transfer_3, ∃ β, compatible_ring_hom_pair (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (full_closure_structure_instance W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.monomial_X_mul_ball_containment⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (full_closure_structure_instance W hW Ω R).1, (full_closure_structure_instance W hW Ω Y).1, (full_closure_structure_instance W hW Y R).1, (full_closure_structure_instance W hW 𝕜 Ω).1, (full_closure_structure_instance W hW 𝕜 Y).1,
    (full_closure_structure_instance W hW 𝕜 R).1, specialization_to_alg_closed_extension W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop), eventually_prime_reduction_valuation_finite_generation,
    g_ideal_decomposition_mod_p full_closure_structure_instance hW S ι X (ν.q * s) a, g_ideal_decomposition_mod_p full_closure_structure_instance hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    eventually_reduction_preserves_prod full_closure_structure_instance hW Finset.univ fun i => (S_E_finitely_generated (S := S) n a).map (ι i).toLinearMap,
    ((full_closure_structure_instance W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (full_closure_structure_instance W hW Ω R).2.2.1 _ (Set.finite_range X),
    eventually_reduction_preserves_span_power full_closure_structure_instance hW Ω fx c, eventually_reduction_preserves_span_power full_closure_structure_instance hW Ω fx (s + c)] with p hβ one_le_I1 three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2 K_Co_le n0_pow3_le_no no_divides_two_pow sp relative_trdeg_of_embeddings hp g1 g2 eta2_over_eta3_cubed box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨⟨_⟩, -⟩ := one_le_Co_choice_cardinality_bounds_2
  obtain ⟨⟨_⟩, -⟩ := K_Co_le
  obtain ⟨⟨_⟩, -⟩ := n0_pow3_le_no
  obtain ⟨⟨_⟩, _, _⟩ := no_divides_two_pow
  obtain ⟨S', ok, triple_y_one_one_y_inv, cylinder_indicator, eval_mv_poly_map, ex, exponential_bound_k_bounded_field_degree_framework⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → residue_field_of_W (W R p) →ₐ[residue_field_of_W (W Ω p)] residue_field_of_W (W L p), ∀ i g, ι' i (reduction_mod_W _ g) = reduction_mod_W _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := residue_map_surjective_residue_ring_homomorphism _ c
      rw [reduction_map_compat_algebraMap, reduction_map_compat_algebraMap]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (residue_field_of_W (W 𝕜 p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_map_surjective_residue_ring_homomorphism _ c
    rw [reduction_map_compat_algebraMap, reduction_map_compat_algebraMap, reduction_map_compat_algebraMap, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (residue_field_of_W (W L p)) ∘ S'.t = reduction_mod_W _ ∘ algebraMap Ω L ∘ S.t := by
    rw [cylinder_indicator]
    exact funext fun i => reduction_map_compat_algebraMap _ _
  have gb_result : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (residue_field_of_W (W 𝕜 p)) (reduction_mod_W _ ∘ X) j j' =
      span _ (insert 1 (Set.range (reduction_mod_W (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (reduction_mod_W (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ reduction_mod_W _ ∘ X = reduction_mod_W _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [construction_data_foundations.G, e1, e2]
  have eZ : reduction_mod_W (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change reduction_mod_W _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [eval_mv_poly_map, Function.comp_apply, reduction_map_compat_algebraMap, hι']
  have eval_at_point_derivation_wronskian_galois_invariance : S'.V = span _ (reduction_mod_W (W R p) '' Set.range S.x) := by rw [construction_data_foundations.V, ex, Set.range_comp]
  have := sec ν p a n hp (residue_field_of_W (W 𝕜 p)) _ _ _ S' ok (relative_trdeg_of_embeddings hp _ _ _ _ S' ok triple_y_one_one_y_inv) (residue_field_of_W (W L p)) m ι' l (reduction_mod_W _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [eval_at_point_derivation_wronskian_galois_invariance, Set.range_comp, ← box_scalar_multiple.1, ← card_le_two_pow_threshold, ← complex_expression_le_bound, ← box_power.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← gb_result, ← gb_result, ← ex, this, eta2_over_eta3_cubed]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exponential_bound_k_bounded_field_degree_framework, map_stab, map_stab, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule

namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter reduction_valuation_roth Submodule valuation_bound_submodule
theorem main_inequality_reduction : main_theorem_implication_chain_foundations 𝕜 := by
  rintro existence_of_constant_main rat sec ⟨W, hW⟩ full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2 specialization_to_alg_closed_extension con val cut valuation_discriminant_bound_in_char_zero ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, h_witness_58⟩ hs hX
    hb binomial_poly_def
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have reindex_multiset_element := (eventually_all_finset _).2 fun r hr => valuation_reduced_set full_closure_structure_instance hW ι rat sec specialization_to_alg_closed_extension h f hX (hI r hr)
  have fU := finset_prod_finitely_generated Finset.univ fun i => (S_E_finitely_generated (S := S) n a).map (ι i).toLinearMap
  have constraint_function := S_G_finitely_generated (k := 𝕜) (S := S) ι X (ν.q * s) a
  have vanishing_condition_set := fun r => S_G_finitely_generated (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have implies_hecke_eigenvec_and_sl2_triple_3 := fun O u i D fr monomial_weight w e => alternant_sum (O := O) (u := u) (D := D) (i := i) ι valuation_discriminant_bound_in_char_zero h fr monomial_weight hs hb binomial_poly_def (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in approximation_transfer_3, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have prob_ind_bounds : good_function_structure_probabilistic_independence_bounds W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [reindex_multiset_element, (full_closure_structure_instance W hW Ω L).1] with p valuation_subalgebra_mul_closed o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((full_closure_structure_instance W hW Ω L).2.1 p U (C g)).1 ((valuation_subalgebra_mul_closed r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ h_witness_58 hs constraint_function vanishing_condition_set
  obtain ⟨M, ⟨⟨quadratic_form_expr, iterated_schwartz_lemma_alg_closed, ceil_ratio_k⟩, extended_model⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    good_function_structure_probabilistic_independence_bounds W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ h_witness_58 hs constraint_function vanishing_condition_set M₀ Ω U f₀ fU g₀ prob_ind_bounds⟩
  refine ⟨M, le_antisymm (span_le.2 iterated_schwartz_lemma_alg_closed) ?_, fun g hg O u i D fr monomial_weight => ?_⟩
  · have h_extended_model_2 : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := quadratic_form_expr
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := filter_ne_bot
    obtain ⟨p, valuation_subalgebra_mul_closed, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, large_exponent_constant, degree_formula_local_embedding_approximation, pp, gp, j, r, hr, hj⟩ := (reindex_multiset_element.and ((full_closure_structure_instance W hW Ω L).1.and ((full_closure_structure_instance W hW 𝕜 L).1.and
      (((full_closure_structure_instance W hW Ω L).2.2.2 _ _ fU h_extended_model_2).1.and (((reduction_preserves_trace_and_discriminant_foundations_2 W hW L L).2 _ _ D₀ h_witness_58).and (eventually_prime_reduction_valuation_finite_generation.and (Eventually.and ceil_ratio_k hp))))))).exists
    obtain ⟨D', fr', -⟩ := degree_formula_local_embedding_approximation
    obtain ⟨C, hC⟩ := existence_of_constant_main p (residue_field_of_W (W 𝕜 p)) _ _ _ D' pp fr'
    refine large_exponent_constant.2.2 ((valuation_subalgebra_mul_closed r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, value_group_of_family O (ι j ∘ X) ^ a)
    obtain ⟨kronecker_delta_index, al⟩ := implies_hecke_eigenvec_and_sl2_triple_3 O u i D fr monomial_weight w e
    refine (val W hW L _ _ D₀ s _ I _ h_witness_58 hs constraint_function vanishing_condition_set M O u i D w quadratic_form_expr ceil_ratio_k fr monomial_weight kronecker_delta_index al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 quadratic_form_expr
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (extended_model ⟨quadratic_form_expr.of_le lt.le, Set.Subset.trans lt.le iterated_schwartz_lemma_alg_closed, g'⟩ a1.le) a1.not_ge
end transcendence_bounded_freeness.char_zero_reduction_valuation
