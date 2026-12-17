import Proofs.lie_algebra_approximation
import Proofs.transcendence_basis_transfer
import Proofs.prime_gap_discriminant_conjecture
import Proofs.transcendence_valuation_bounds_2
import Proofs.coefficient_action_bound
import Proofs.valuation_height_approximation_4
set_option autoImplicit false
noncomputable section

section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem structural_property_transfer (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (weight_div_mul_left : pair_product_compatibility_axioms) (monotone_growth_cond : good_uniformization_hypotheses.galois_module_decomposition) : mv_polynomial_prime_divisibility_solution → field_extension_bound_statement → kernel_evaluation_property → existence_of_special_galois_object → index_and_valuation_conditions → valuation_equivalence_under_group_action_height_bounds_and_theta_series_approximation → special_element_action_statement → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_embedding_counting → matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_growth_ordering →
  matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_via_normal_subgroup → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_union_of_parts_number_theoretic_transfer → valuation_subring_alternative := by
  intro h_intro_115 h_param_15 h_intro_132 h_intro_var_2 deg_preserving_emb h_param_11 hA intro_hypothesis_4 h_intro_var_52 intro_var_2 h_bound_17 h_param_16 g r M m n lw R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀ hn₀ h_intro_var_42
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lw
  obtain ⟨C', c1, h_lower_bound_14, weight_equiv_neg, h_intro_var_42⟩ := h_intro_var_42 m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨abs_le_one_cases, subspace_preservation, h_intro_115⟩ := h_intro_115 g r M c1 (Fin n) _ (hB₀.E 10) (approximation_growth_bounds.le_R_implies_le_E 10 hg₀) (approximation_growth_bounds.le_R_implies_le_E 10 hr₀) (approximation_growth_bounds.le_R_implies_le_E 10 h_continuous_bound) weight_equiv_neg
    (approximation_growth_bounds.le_R_implies_le_E 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [approximation_growth_bounds.E_add_cancel] at subspace_preservation h_intro_115
  obtain ⟨cH, h_param_15⟩ := h_param_15 g r M m n lw
  refine ⟨C', (c1 + 1) * abs_le_one_cases + 1 + (c1 + 1) + M + abs_le_one_cases + 1, h_lower_bound_14, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun X => ?_⟩
  by_cases span_of_pair : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (span_of_pair hD.two).elim⟩
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_le_self_pow_4 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_box_exists, h_intro_115⟩ := h_intro_115 (X ^ (c1 + 1)) (span_of_pair.trans h_le_self_pow_4)
  refine ⟨B₀, good_triples_height.R.shift (c := c1 + 1) (hB₀.E 54) (approximation_growth_bounds.E_mono_left (by norm_num) _) (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
    Nat.lt_two_pow_self.le h_box_exists, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_extra_24 one_point_weighted_sum_probabilistic_independence_bounds hu hrk => ?_⟩
  clear h_box_exists h_lower_bound_14 weight_equiv_neg subspace_preservation
  obtain ⟨is_isomorphism_data, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, existence_bound_nat_param⟩ :=
    h_intro_var_42 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD h_extra_24 ((nat_poly_bound_growth_bound_predicates (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)
  replace hC := bound_monotone_in_Y_main hC (nat_poly_bound_growth_bound_predicates (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, affine_transform, R, hP, hG⟩ := h_intro_115 (Fin m) (rename_polynomial_with_factor is_isomorphism_data) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) is_isomorphism_data, by simp [rename_polynomial_with_factor]⟩ hC.matrix_map_subtype
  have hL := deg_preserving_emb g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ s₀ y k β affine_transform R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ exponential_growth_rate (fun u => (β i u).2 I.z) q) → special_point_condition ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ exponential_growth_rate (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨sc_reaches_class, h_class_reach, h_weight_3, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (bound_monotone_in_Y_valuation_equivalence_asymptotics ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have corrected_q_module_map : is_isomorphism_data.totalDegree ≤ X ^ (c1 + 1) := (total_degree_bound_without_X0 hC.nd).trans (by exact_mod_cast hC.matrix_map_subtype.size.1)
  refine .inr ⟨is_isomorphism_data, sc_reaches_class, hC.nd, corrected_q_module_map.trans (nat_poly_bound_growth_bound_predicates (by omega)), h_class_reach, (matrix_quadratic_form_bounds.number_theoretic_transfer.exp_bound_polynomial span_of_pair h_weight_3).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp lam_eq box_dim => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp lam_eq
  have is_linear_in_slot : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (nat_poly_bound_growth_bound_predicates (Nat.le_add_right M (c1 + 1)))
    have b := nat_poly_bound_growth_bound_predicates (Nat.le_add_left (c1 + 1) M)
    have d := nat_poly_bound_growth_bound_predicates (show M + (c1 + 1) + 1 ≤ (c1 + 1) * abs_le_one_cases + 1 + (c1 + 1) + M + abs_le_one_cases + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have covering_condition_weight_decomposition_proximity : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have spec_condition_a : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, scaled_sequence_is_cauchy, forall_D_C_R, h_open_prop, witness_exists_2⟩ := intro_var_2 n s₀ y hP.pos hP.ind
  have uH := witness_exists_2.1
  obtain ⟨q₀, hq₀⟩ := monotone_growth_cond _ _ _ _ 𝒮 Γ hC.matrix_map_subtype.block_to_move_alt hC.matrix_map_subtype.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, span_p_equals_under_integers, exists_integer_valued_element_sharing_kernel⟩ := h_intro_var_2 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ hD hC _ hq₀ scaled_sequence_is_cauchy
  obtain ⟨hφ, hσ, hst⟩ := exists_integer_valued_element_sharing_kernel _ covering_condition_weight_decomposition_proximity (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨eval2_vanishing_specialized, e1⟩ := hφ s hs
  have eT : (fun j => val eval2_vanishing_specialized (T j)) = fun j => val ev (T j) := funext fun j =>
    (fin_succ_equiv_apply (fun j => val eval2_vanishing_specialized (T j)) j).symm.trans (by rw [← e1.1, s1, fin_succ_equiv_apply])
  obtain ⟨-, iU, fL, -, sub, -⟩ := h_param_15 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD covering_condition_weight_decomposition_proximity ok
  obtain ⟨-, -, fl, -⟩ := h_param_15 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have matrix_compatibility_under_map : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) (forall_D_C_R.comap G.j) := fun x => by
    have e : G.j (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => zero_t s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => zero_t s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_p_equals_under_integers (finSuccEquiv n i)
        rw [fin_succ_equiv_apply] at this
        simpa [eval_ring_hom_transcendence_valuation_bounds_3] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (h_open_prop x).1), ?_⟩
    rw [← (h_open_prop x).2, ← e]
    exact (valuations_are_equivalent (RingHom.id 𝕃) G.j (O := forall_D_C_R.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (zero_t s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.commutator_x i).2 u₀ uH
  choose σ σa h_sigma_5 using fun i (γ : Γ) => hσ _ (hC.matrix_map_subtype.block_to_move_alt.u_range_countable _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[kernel_sub T] 𝕃} {q}, NonnegMulHom G c₀ ξ (l ^ n₀) s' q → NonnegMulHom G c₀ ξ l s' q := fun h =>
    compatibility_odd_multiple_reduction (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have matrix_to_pair_linear_map : ∀ i γ, NonnegMulHom G c₀ ξ (l ^ n₀) (σ i γ) (fiber_action_on_point γ.1 (β i u₀)) := fun i γ => compatibility_from_extension spec_condition_a (h_sigma_5 i γ)
  have jet_universe_contains_special_set : ∀ s' : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, NonnegMulHom G c₀ ξ (l ^ n₀) s' (fiber_action_on_point γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : zero_t s₀ y u₀ = w := span_p_equals_under_integers.trans (by simpa only [linear_recurrence_and_polynomial_bounds.alg_equiv_fixes_T] using up.1.symm)
    obtain ⟨β', bound_iterated, rfl⟩ := hP.bounded_iff_threshold u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' bound_iterated
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ compatibility_from_extension spec_condition_a up⟩
  have commutator_x : ∀ i, forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 → special_point_condition ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have inverse_map_roundtrip := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := h_intro_var_52 _ s₀ y _ inverse_map_roundtrip ⟨u₀, uH, fun e => leading_coeff_nonzero_valuation_equivalence_asymptotics hC (hq i) (by
      rw [(ideal_membership_and_aeval hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (witness_exists_2.2.2 _ _ _ _ (matrix_quadratic_form_bounds.number_theoretic_transfer.constant_function_satisfies_analytic_and_growth s₀ y).1 inverse_map_roundtrip (matrix_quadratic_form_bounds.number_theoretic_transfer.constant_function_satisfies_analytic_and_growth s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have main_conclusion_gauss_sum_identities := fun i (γ : Γ) n₁ 𝓗 (h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1) =>
    h_param_11 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ s₀ y k β affine_transform R i γ (κ i) u₀ forall_D_C_R l n₁ 𝓗 hD hC hP witness_exists_2 h
      (commutator_x i h) lp is_linear_in_slot
  have h_gauss_sum_id := fun i γ => main_conclusion_gauss_sum_identities i γ 1
  simp only [pow_one] at h_gauss_sum_id
  let 𝓗 : Fin k → matrix_over (g + r) ℤ → Prop := fun i a => forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', same_charpoly_under_rep l t.isLeft a
    (volume_bound_measure ρ (κ i) (R i) γ' t) ∧ theta_submodule (l ^ n₀) 𝔲 (coordinate_growth_bound false s.2.1) (coordinate_growth_bound true s.2.1) t (volume_bound_measure ρ (κ i) (R i) γ' t)
  have h_approx_conv : ∀ i a b, same_charpoly_under_rep l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', equiv_mod_trans h h2, h3⟩
  choose 𝓑 h_cover_7 using fun i => matrix_quadratic_form_bounds.number_theoretic_transfer.holonomic_decomposition fun ι : G.K l T ξ →ₐ[kernel_sub T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[kernel_sub T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ forall_D_C_R.comap G.j ↔ ι a ∈ forall_D_C_R.comap G.j) ∧ (forall_D_C_R.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      matroid_structure_entropy_decomposition_determinant_4 l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step (forall_D_C_R.comap G.j) s') t
  have sat : ∀ i, truncation_cone_approximation (forall_D_C_R.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (h_cover_7 i ι).1 h
    exact (h_cover_7 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.holonomic_decomposition fun ι : G.K l T ξ →ₐ[kernel_sub T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation _ σ
  have hI' : (⋃ i, Set.range fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := jet_universe_contains_special_set s' h1
      exact ⟨i, γ, (kernel_map_equality_iff (down (matrix_to_pair_linear_map i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have finsupp_of_tuple : ∀ i, (𝓑 i).card * K ≤ abs_le_one_cases * Module.finrank (kernel_sub T) (G.K l T ξ) := fun i => by
    have one_minus_e_in_b : ∀ i' γ, lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (volume_bound_measure ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (h_cover_7 i _).1 h
      have b := valuation_transfer_to_quotient hA lw I (down (matrix_to_pair_linear_map i' γ)) a1
      exact (h_gauss_sum_id i' γ _ (b.1.1 a2) (h_approx_conv i)).1 ((b.2 _ _).1 a3)
    have u := cardinality_bound_intersection_union (K := K) (c' := abs_le_one_cases) group_action_cocycle weight_div_mul_left hA h_bound_17 h_param_16 lw hC lp.pos hq (fun i γ => down (matrix_to_pair_linear_map i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := one_minus_e_in_b i' a ha
        refine predicate_transfer_by_translation (hF i (commutator_x i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', k_leq_R_bound, card_le_two_pow_T⟩ := one_minus_e_in_b i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := factorization_through_product ρ t (γ * a⁻¹)
        have := equiv_mod_mul_compat a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', equiv_mod_trans (equiv_mod_symm this) k_leq_R_bound, card_le_two_pow_T⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (intro_hypothesis_4 n 𝕃 T hb (G.K l T ξ) _ I₀ matrix_compatibility_under_map hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (kernel_sub T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ abs_le_one_cases * I₀.card * Module.finrank (kernel_sub T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, eval2_vanishing_specialized, forall_D_C_R.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      eval_linear_map_equals_eval := fun i => by rw [← e1.2.1 i, existence_bound_nat_param]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    h_intro_132 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ G l hD hC lo ok, matrix_compatibility_under_map, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨mem_of_int_mul p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      mem_of_int_mul p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => finsupp_of_tuple i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact nat_poly_bound_growth_bound_predicates (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.holonomic_decomposition fun ι : G.K (l ^ n₀) T ξ →ₐ[kernel_sub T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation _ σ
    obtain ⟨ι, h1, h2⟩ := (intro_hypothesis_4 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ matrix_compatibility_under_map hI₁).1 (lift_zmod_equidistribution_approximation _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := jet_universe_contains_special_set s₁ h3
    have b := valuation_transfer_to_quotient hA lw I v h2
    have b' := valuation_transfer_to_quotient (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun drop_prefix_x => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (h_cover_7 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((h_gauss_sum_id i γ _ ac (h_approx_conv i)).2 ⟨ac, γ, equiv_mod_refl, (main_conclusion_gauss_sum_identities i γ n₀ _ ac isLeft_substitution).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((main_conclusion_gauss_sum_identities i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 drop_prefix_x
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel MvPolynomial
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (product_card_bound_analytic_combinatorics)
variable {g r M m : ℕ}
theorem section_I_consequence (h : matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_continuous_bound : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : extended_configuration_data g r M m) t, presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, h_bound_32, H⟩ := h m R₀ hB₀ hm₀
  have h_card_triple_bounded := good_triples_height.R.card_triple_param_bounded_by_E hB₀ hg₀ hr₀ h_continuous_bound
  obtain ⟨c', c_exists, hc⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (Fintype.card (coefficient_sum_type g r M) + 1))).pow c)
  refine ⟨c', (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hB₀ ?_) (by norm_num); rw [c_exists]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h c0_prime_bound one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨Y, one_le_y_x, h_zero_set_cover⟩ : ∃ Y, Y = X + (Fintype.card (coefficient_sum_type g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X c0_prime_bound).trans one_point_weighted_sum_probabilistic_independence_bounds⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, integer_matrix_properties f D B → integer_matrix_properties f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_zero_set_cover _ (((p.mono d le_rfl).sub_2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := integer_matrix_properties.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (product_card_bound_analytic_combinatorics T I.u)) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (product_card_bound_analytic_combinatorics T I.u')) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub_2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub_2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q_bracket_bound, pm_identity, ev_negation_identity, h1, h2, h3, h4, q⟩
    refine ⟨q_bracket_bound, pm_identity, ev_negation_identity, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (integer_matrix_properties.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := ev_negation_identity c
      have := ev_negation_identity (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem existence_bounded_exponent_for (n c2 abs_le_one_cases linear_bound_coefficient main_result_final R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : abs_le_one_cases ≤ R₀) (h_b3_prop : linear_bound_coefficient ≤ R₀)
    (b₆ : main_result_final ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ shifted_power_bound n c2 X ^ main_result_final → N ≤ (X + l) ^ abs_le_one_cases →
    isomorphism_property_F n c2 linear_bound_coefficient X l ((X + l) ^ abs_le_one_cases) N ≤ X ^ c := by
  have hR : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ (cubic_polynomial_derivation_existence_localization n) := ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const _).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth
  have hK : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ (unit_inverse_in_group n c2) := ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow c2).mul (hR.mul (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (n + 4)).add
    (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow c2).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).mul hR)).pow n))).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)
  have hY : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ (shifted_power_bound n c2) := (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add hK).pow c2).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow c2)).add approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth
  have hl : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ fun X => shifted_power_bound n c2 X ^ main_result_final := hY.pow main_result_final
  have hW := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add hl).pow abs_le_one_cases
  obtain ⟨W_divisibility_four, poly_growth_bound, hW⟩ : ∃ c, c ≤ approximation_growth_bounds.E 1 R₀ ∧ approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds c fun X => (X + shifted_power_bound n c2 X ^ main_result_final) ^ abs_le_one_cases := by
    refine ⟨_, ?_, hW⟩
    exact (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2)).pow linear_bound_coefficient
  have hD := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, c_exists, hc⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (((hW.mul hD).add (hW.mul (hE.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)))).add
    (((hE.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul hD)).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth)).add hl)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow c2)
  refine ⟨c, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hB₀ ?_) (by norm_num); rw [c_exists]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ abs_le_one_cases ≤ (X + shifted_power_bound n c2 X ^ main_result_final) ^ abs_le_one_cases := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ abs_le_one_cases = W at h4
  unfold isomorphism_property_F lift_to_zmod_p_pow
  beta_reduce
  gcongr
theorem main_parametric_subspace_theorem (h_mul_le_9 : linear_recurrence_and_polynomial_bounds.valuation_subring_bound_transcendence_valuation_bounds) (hST : linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation) (h_lv_zero : valuation_subring_alternative) (hH : algebraic_field_extension_bound) (h_jet_ext_local : valuation_transfer_property_height_bounds_and_theta_series_approximation) (h_val_galois_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois) (w_reduction_descent : matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system)
    (h_good_element : schmidt_subspace_bound_height_bounds_and_theta_series_approximation) (hW : flat_instance_indexed_norm_entropy_fiber) (hP : matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_prime_gap_conjecture) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_continuous_bound : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (hypothesis_3 : algebraic_closure_interpolation_property g r M R₀) :
    ∃ C c : ℕ, C ≤ approximation_growth_bounds.E 10 R₀ ∧ c ≤ approximation_growth_bounds.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ approximation_growth_bounds.E 22 (approximation_growth_bounds.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) (t : padic_matrix_convergence g r M)
    (T₁ T₂ : triplet_structure (g + r)) (𝔲 : Sub r) (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ), data_bundle_almost_complex_lattice_automorphic I C t (fun i => y i) X Z T ξ ev N → shift_le_x I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → Module.finrank ℚ (lie_subalgebra_construction 𝔲 T₁) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 T₂) → main_conjunction_structure 𝔲 (X ^ c) B T₁ T₂ t ∨
    p_adic_condition k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → symplectic_family_condition (l ^ n) (theta_submodule (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (units_map_matrix (l ^ n) c₀ T₁)
          (units_map_matrix (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_lower_bound_14, beta_prop, h_lv_zero⟩ := h_lv_zero g r M m n lv R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀ hn₀ hypothesis_3
  obtain ⟨abs_le_one_cases, subspace_preservation, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀ hn₀
  obtain ⟨linear_bound_coefficient, coefficient_bound, h_mul_le_9⟩ := h_mul_le_9 n R₀ hB₀ hn₀
  obtain ⟨main_result_final, term_wpsurp, hP⟩ := hP R₀ hB₀
  obtain ⟨c, h_bound_32, hc⟩ := existence_bounded_exponent_for n c2 abs_le_one_cases linear_bound_coefficient main_result_final _ (hB₀.E 54) (approximation_growth_bounds.le_R_implies_le_E 54 hn₀) beta_prop (approximation_growth_bounds.up subspace_preservation) (approximation_growth_bounds.up coefficient_bound) (approximation_growth_bounds.up term_wpsurp)
  rw [approximation_growth_bounds.E_add_cancel] at h_bound_32
  refine ⟨C, c, h_lower_bound_14, h_bound_32, fun X => ?_⟩
  obtain ⟨B₀, h_box_exists, h_lv_zero⟩ := h_lv_zero X
  refine ⟨B₀, h_box_exists, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat one_point_weighted_sum_probabilistic_independence_bounds MX witt_trunc_lift rk => ?_⟩
  clear h_box_exists h_lower_bound_14 h_bound_32 beta_prop subspace_preservation coefficient_bound term_wpsurp
  have span_of_pair := hd.two
  have norm_inv_two_complex_le_one : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X span_of_pair 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_lv_zero L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (unit_inverse_in_group n c2 X) hd hat (norm_inv_two_complex_le_one.trans one_point_weighted_sum_probabilistic_independence_bounds) witt_trunc_lift rk with h | ⟨J, sc_reaches_class, left_kernel_of_one_minus_eps, matrix_j_def, h_class_reach, h_sc_reaches, hl⟩
  · exact .inl (bound_monotone_in_Y_valuation_equivalence_asymptotics h (by exact_mod_cast norm_inv_two_complex_le_one) le_rfl)
  right
  obtain ⟨l, lp, x0_2, box_nat, lam_eq⟩ := hP (shifted_power_bound n c2 X) sc_reaches_class (span_of_pair.trans (Nat.le_add_left _ _)) h_class_reach
    (h_sc_reaches.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have doubly_stoch_matrix_field : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) x0_2
  obtain ⟨n₀, e, G, eval2_vanishing_specialized, O, B, n0, hd', ok, hto, hU, sep, matrix_compatibility_under_map, hBc, sat, hB⟩ := hl l lp lam_eq
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) x0_2)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ eval2_vanishing_specialized N G l hd' odd ok
  obtain ⟨-, -, adjoin_finite_dim, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ eval2_vanishing_specialized N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X span_of_pair l _ box_nat hN
  have triangular_action_conditions : 0 < Module.finrank (kernel_sub T) (G.K l T ξ) := Module.finrank_pos
  have vanishing_propagation : 0 < (X + l) ^ abs_le_one_cases := pow_pos (by omega) _
  have exists_bounded_array : X ^ abs_le_one_cases ≤ (X + l) ^ abs_le_one_cases := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, combined_map_first_component, hψ, h_combined_map⟩ := h_mul_le_9 L T hd'.mod.basis κ x ((X + l) ^ abs_le_one_cases) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono exists_bounded_array (pow_le_pow_right₀ one_le_two exists_bounded_array)) left_kernel_of_one_minus_eps matrix_j_def sep matrix_compatibility_under_map sat
    (product_power_inequality_height_bound_thue_siegel triangular_action_conditions vanishing_propagation hBc)
  have total_coeff_degree : linear_recurrence_and_polynomial_bounds.degree_2 T (ψ : L) ≤ Module.finrank (kernel_sub T) (G.K l T ξ) := norm_le_total_norm _ ψ
  generalize Module.finrank (kernel_sub T) (G.K l T ξ) = N₁ at hF triangular_action_conditions hψ h_combined_map total_coeff_degree
  generalize (X + l) ^ abs_le_one_cases = W at hF vanishing_propagation hψ h_combined_map
  have def_adjoint_commutator : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : N₁ * W * cubic_polynomial_derivation_existence_localization n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubic_polynomial_derivation_existence_localization; ring
  rw [def_adjoint_commutator] at hψ
  change lattice_reindexing_linear_maps T (ψ : L) _ (2 ^ lift_to_zmod_p_pow n linear_bound_coefficient X W N₁) at hψ
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at h_combined_map
  unfold isomorphism_property_F at hF
  have zero_pos_def : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_combined_map zero_pos_def
  generalize lift_to_zmod_p_pow n linear_bound_coefficient X W N₁ = E at hF hψ
  have x0 : val eval2_vanishing_specialized (ψ : L) ≠ 0 := fun e => combined_map_first_component (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval2_vanishing_specialized ψ D E N₁ Z hd'.mod.indep hψ total_coeff_degree (by omega) (by omega) e))
  have z0 : val eval2_vanishing_specialized (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((integer_matrix_properties.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have germ_valuation_axioms : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w_reduction_descent m _ L _ X Z T ξ eval2_vanishing_specialized N ψ D _ hd'.mod germ_valuation_axioms hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have x_d_pos : 0 < X * D := Nat.mul_pos (by omega) zero_pos_def
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine wt_monotone (valuation_subring_additive hW ((hW k).2.1 _ p0) (h_good_element k (Fin m) y (y I.z) (val eval2_vanishing_specialized ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ one_le_two)) (Nat.mul_pos x_d_pos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_valuation_subring_4 ⟨rotated_exponential, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_lt_one_comap_iff, e, valuation_lt_one_comap_iff, map_natCast] at this
    have h_y_in_o_2 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ rotated_exponential i)
    refine h_val_galois_bound m n L _ X Z T ξ eval2_vanishing_specialized N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 matrix_compatibility_under_map
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_y_in_o_2 fun σ h1 h2 => ?_
    exact h_combined_map _ ((hB σ h1).2 (h_jet_ext_local g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ eval2_vanishing_specialized N (l ^ n₀) _ G _ O' (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_y_in_o_2
      (hM O' e l n₀ lp doubly_stoch_matrix_field n0 (u l (Dvd.intro_left _ rfl))) (over_invariant_under_field_equiv matrix_compatibility_under_map σ) ((valuation_lt_one_comap_iff _ O _).2 h1) h2 (hB σ h1).1))
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have nonvanishing_log_representation : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) choice_q_H_pi_bound
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 x_d_pos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := real_linear_bound (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have cancellation_mod_three := log_le_pow_bound (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have existence_bound_nat_param : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem assembled_main_implication : linear_recurrence_and_polynomial_bounds.nonvanishing_or_extension_property_transcendence_valuation_bounds → linear_recurrence_and_polynomial_bounds.valuation_subring_bound_transcendence_valuation_bounds → linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation → matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound → valuation_subring_alternative → algebraic_field_extension_bound → valuation_transfer_property_height_bounds_and_theta_series_approximation → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois → matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system → schmidt_subspace_bound_height_bounds_and_theta_series_approximation → flat_instance_indexed_norm_entropy_fiber →
  matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_prime_gap_conjecture → number_field_valuation_alternative := by
  intro h2 h_mul_le_9 hST h_filter_cond_2 h_lv_zero hH h_jet_ext_local h_val_galois_bound w_reduction_descent h_good_element hW hP g r M m lv R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀ hypothesis_3
  obtain ⟨c1, weight_equiv_neg, hR⟩ := section_I_consequence h_filter_cond_2 g r M m R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀
  obtain ⟨C, spectrum_map_comp_3, h_lower_bound_14, ackermann_bound⟩ : ∃ C, c1 ≤ C ∧ C ≤ approximation_growth_bounds.E 56 R₀ ∧ approximation_growth_bounds.E 56 R₀ ≤ C := ⟨_, approximation_growth_bounds.up weight_equiv_neg, le_rfl, le_rfl⟩
  obtain ⟨C', h_growth_bound_11, h2⟩ := h2 m C _ (hB₀.E 56) (approximation_growth_bounds.le_R_implies_le_E 56 hm₀) h_lower_bound_14
  rw [approximation_growth_bounds.E_add_cancel] at h_growth_bound_11
  obtain ⟨c, c_exists, hc⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const M)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (2 * (g + r)))).pow C').pow (C + 1)
  have h_bound_32 : c ≤ approximation_growth_bounds.E 66 R₀ := (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 61) hB₀ ?_) (by norm_num); rw [c_exists]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
  clear c_exists
  refine ⟨approximation_growth_bounds.E 10 R₀, c, approximation_growth_bounds.E_mono_left (by norm_num) _, h_bound_32, fun P lie_adjoint_and_bilinear_forms => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz witt_trunc_lift rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P lie_adjoint_and_bilinear_forms
  have h0 := ht_nonneg_height_degree_bounds_3 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, germ_at_zero, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, mod, eval_homogeneous_division_equivalence⟩
  · have h_main_conjunction : 0 < G.natAbs := Int.natAbs_pos.2 germ_at_zero
    refine .inr (wt_monotone ((hW k).2.1 _ h_main_conjunction) (fun O ⟨rotated_exponential, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.aeval_in_subfield O rotated_exponential Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_pow_bound (a := P ^ c) h_main_conjunction (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have span_of_pair : 2 ≤ X := by omega
  obtain ⟨differential_matrix_data, cn, h_height_bound, h_height_bound_40, derivation_valuation_transfer_from_hypotheses⟩ := main_parametric_subspace_theorem h_mul_le_9 hST h_lv_zero hH h_jet_ext_local h_val_galois_bound w_reduction_descent h_good_element hW hP g r M m n lv (lw_implies_positive_valuation_height_approximation lv) R₀ hB₀ hg₀ hr₀ h_continuous_bound hm₀
    (nm.le.trans hm₀) hypothesis_3
  obtain ⟨abs_val_le_pow, h_valuation_transfer_3, derivation_valuation_transfer_from_hypotheses⟩ := derivation_valuation_transfer_from_hypotheses X
  have hC := h_height_bound_40.trans ackermann_bound
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds _)).trans hc
  rcases derivation_valuation_transfer_from_hypotheses L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨span_of_pair, mod, eval_homogeneous_division_equivalence, hR _ L _ _ X _ T ξ ev N' I t mod span_of_pair (up _ spectrum_map_comp_3)
    (is_predicate_monotone_in_X (algebraMap k ℂ) his h_height_bound (by omega)), z0⟩ hat
    (up _ hC) (by omega) witt_trunc_lift rk with h | h
  · exact .inl (bound_monotone_in_Y_valuation_equivalence_asymptotics h top (approximation_growth_bounds.up (good_triples_height.R.shift (hB₀.E 66) (approximation_growth_bounds.E_mono_left (by norm_num) _) h_bound_32
      ((adjoint_kernel_and_exponential_coordinate_bounds.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) h_valuation_transfer_3)))
  · exact .inr (wt_monotone h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt compose_polynomial_with_arg hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
