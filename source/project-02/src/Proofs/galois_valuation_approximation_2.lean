module
public import Proofs.galois_valuation_approximation_4
public import Proofs.galois_fixed_field_member
public import Proofs.twisted_derivation_descent

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace galois_valuation_approximation_2

theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem iterate_bound_under_domination {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => g_dominates_identity_bounded_complexity_framework left_kernel_of_one_minus_eps.1 x) hi b).trans (left_kernel_of_one_minus_eps.2 b)

theorem iterate_triple_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have fiber_product_construction : id ≤ G := fun x => g_dominates_identity_bounded_complexity_framework hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem relation_monotone_in_degree_degree_monotonicity_and_splitting {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.setup_satisfies_conditions g θ) :
    S.setup_satisfies_conditions g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor.mono h, poly_vanishing_at_theta⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem pred_monotone_in_g {S : number_field_setup} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.pointed_stalk_hom L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.good_tuple_condition_transcendence_setup g δ o b T) : S.good_tuple_condition_transcendence_setup g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem main_approximation_existence_galois_valuation_approximation_3 {G G' : ℕ → ℕ} (hAC : polynomial_map_valuation) (hIS : def_main_prop_9) (left_kernel_of_one_minus_eps : level_relation 1 G G')
    (hT : hypotheses G) (hRS : polynomial_root_preservation G) (abs_fp_eq_fp : derivation_decomposition_derivation_height_main G) (h_holomorphic_inv : polynomial_root_transfer_derivation_height_main G)
    (S : number_field_setup) (g : ℕ) (θ : S.k) (hS : S.setup_satisfies_conditions g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (morphism_evaluation_at_points : S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀) (h_mem_z_2 : S.lifted_data_construction Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, bounded_height_number_field_structure (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.pointed_stalk_hom S.E) (Y_sum_component : Fin (S.r + 1) → S.E), s.compatibility_condition_extension_data_boundedness Y_sum_component →
        (∀ l, bounded_algebraic_dependence (G^[4] g) fun _ : Unit => Y_sum_component l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.base_tag_true τ s)).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.base_point_condition o' y ∧
          (∀ l, bounded_dependence_with_constant (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.gen_element_of_index_schanuel_main_existence b o' y D') =
              n • ∑ b, Γ.lam i b • S.derivation_component D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.base_tag_true τ s)).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            def_valuation_dominance S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := left_kernel_of_one_minus_eps.1
  have h_intro_var_49 : has_nat_size.number_field_p_adic_transfer G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, h_q_bound, hA⟩ :=
    main_existence_theorem_galois_valuation_approximation_3 hAC hG hT hRS abs_fp_eq_fp h_holomorphic_inv S g θ hS K₀ Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points h_mem_z_2 Ω C P o ξ Γ
  refine ⟨q, hqb, h_q_bound, fun s Y_sum_component hs unique_derivation_implies_homogeneous_irreducibility cone_satisfaction => ?_⟩
  obtain ⟨A, h_result_12, h_card_eq_2, h_nonzero_3, h_adjoint_eq, h_prop_12, a_in_o⟩ := hA s Y_sum_component hs unique_derivation_implies_homogeneous_irreducibility cone_satisfaction
  choose! a' option_elim_int def_delta_applied_term is_unit_preserved_under_ring_map hya h_analytic_on_nhd_2 hsa using h_adjoint_eq
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 h_result_12
  let e := A.equivFin
  have eventually_self : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => g_dominates_identity_bounded_complexity_framework hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, psi_lt_bound, hzs⟩ := number_field_setup.finite_sum_approximation_pos S h_intro_var_49 hG (relation_monotone_in_degree_degree_monotonicity_and_splitting eventually_self hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => def_delta_applied_term (e.symm i).1) (fun i => h_analytic_on_nhd_2 _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have h_sum_eq_total : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (is_unit_preserved_under_ring_map _ (e.symm i).2).symm
  have h_support_subset_8 : (∑ a ∈ A, a).compatibility_condition_extension_data_boundedness fun l => algebraMap C Ω (z l) := by
    rw [← h_sum_eq_total]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) psi_lt_bound
  have h_product_rule_2 : S.ω.base_point_condition o' fun l => algebraMap C Ω (z l) :=
    derivation_decomposition.algebra_map_preserves_order (IsScalarTower.toAlgHom S.k C Ω) hz
  have h_iterate_bound_42 := iterate_triple_bound hG g
  refine ⟨A.card, o', z, hn, h_card_eq_2.trans (iterate_bound_under_domination left_kernel_of_one_minus_eps (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact iterate_bound_under_domination left_kernel_of_one_minus_eps (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have coefficients_realizable_as_mvpolynomials : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (coefficients_realizable_as_mvpolynomials p) (coefficients_realizable_as_mvpolynomials p')
    apply galois_fixed_field_membership_galois_valuation_approximation_3 (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have sigma_fixes_xi : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have dg_deg_bot_eq : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => h_nonzero_3 σ sigma_fixes_xi a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.map_injective_hahn_series_coefficients_and_embeddings S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.pointed_stalk_hom Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.map_injective_hahn_series_coefficients_and_embeddings S.homogeneous _ h
      rw [dg_deg_bot_eq] at hs
      have h_sum_fixed : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have h_aeval_eq : (∑ a ∈ A, a).compatibility_condition_extension_data_boundedness fun l => σ (algebraMap C Ω (z l)) := by
        rw [← h_sum_fixed]; exact S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : Ω →ₐ[S.k] Ω) h_support_subset_8
      obtain ⟨c, -, hc⟩ := h_support_subset_8.kernel_eq_image_pi_smul h_aeval_eq
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' h_eq_16 i
    rw [twisted_derivations.derivation_algebra_map_commute S.ω Γ.lam o' z D' D h_eq_16 i]
    have frame_derivative_formula : ∀ b, S.ω.gen_element_of_index_schanuel_main_existence b o' (fun l => algebraMap C Ω (z l)) D = S.derivation_component D (∑ a ∈ A, a) b := fun b => by
      rw [number_field_setup.derivation_component, S.G.p_map_decomposition S.homogeneous b (D.restrictScalars S.k) h_support_subset_8 h_product_rule_2]
      rfl
    have hsum : ∀ b, S.derivation_component D (∑ a ∈ A, a) b = ∑ a ∈ A, S.derivation_component D a b := fun b => map_sum _ _ _
    simp only [frame_derivative_formula, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => h_prop_12 a ha D i
  · intro O hE pred_trace
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ h_support_subset_8).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := a_in_o O hE pred_trace a ha
    exact (hH a x hx).2 hxI

end galois_valuation_approximation_2

end valuation_height_bounds_3.derivation_height_main
