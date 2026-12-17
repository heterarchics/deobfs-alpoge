module
public import Proofs.algebraic_independence_approx
public import Proofs.specialization_transcendence
public import Proofs.polynomial_map_valuation
public import Proofs.transcendental_shift_equiv
public import Proofs.twisted_derivation_galois
public import Proofs.homogeneous_vanishing_group
public import Proofs.ramification_preservation
public import Proofs.galois_valuation_approximation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace galois_valuation_approximation_2

private theorem phi_monotone_in_g {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.setup_satisfies_conditions g θ) :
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

private theorem valuation_condition_monotone_in_degree_galois_valuation_approximation_3 {S : number_field_setup} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.pointed_stalk_hom L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.good_tuple_condition_transcendence_setup g δ o b T) : S.good_tuple_condition_transcendence_setup g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem symm_then_equiv_is_id {S : number_field_setup} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.pointed_stalk_hom L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings S.homogeneous]
  refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a)) ?_
  convert gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a using 1
  funext l
  simp

theorem map_const_galois_equiv_commute {S : number_field_setup} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.pointed_stalk_hom Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.compatibility_condition_extension_data_boundedness ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.pointed_stalk_hom S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.base_tag_true τ s)) =
      P - S.const Ω (S.base_tag_true (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.mulVec_mul_assoc, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings S.homogeneous, S.G.map_map_composition_hahn_series_coefficients_and_embeddings S.homogeneous, hc]


theorem evaluation_vector_unique_at_one {S : number_field_setup} {L : Type} [Field L] [Algebra S.k L] {a : S.G.pointed_stalk_hom L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.compatibility_condition_extension_data_boundedness x) (hy : a.compatibility_condition_extension_data_boundedness y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem derivation_sub_linearity {S : number_field_setup} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.pointed_stalk_hom K) :
    S.derivation_component D (A - B) = S.derivation_component D A - S.derivation_component D B := by
  funext a
  simp [number_field_setup.derivation_component, map_sub]

private theorem derivation_const_is_zero_transcendence_setup {S : number_field_setup} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.pointed_stalk_hom S.E) : S.derivation_component D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous p
  have hm := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.base_point_condition o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [tensor_product_transcendence_degree.aeval_alg_hom_commute, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.submodule_2 S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.p_map_decomposition S.homogeneous b _ hm hfo]
  simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]

private theorem support_contains_epsilon (hAC : polynomial_map_valuation) {S : number_field_setup} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.pointed_stalk_hom Ω} {H : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (hH : S.lifted_data_construction δ = H) (h_diff_implies_strict : H ≤ S.stabilizer_subgroup_transcendence_setup P) (hε : δ.zero_preserving_map S.E ε) : S.structure_equivalence_section_bundle_quotient P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_base_change_polynomial P
  have hst : S.stabilizer_subgroup_transcendence_setup P = S.stabilizer_subgroup_transcendence_setup P₀ := by
    rw [← hP₀, number_field_setup.stabilizer_subgroup_transcendence_setup, number_field_setup.stabilizer_subgroup_transcendence_setup, S.degree_invariant_under_map]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P₀) ε := by
    have h1 := (S.equivalence_iff δ ε).2 hε
    rw [hH] at h1
    intro q e hq h_homogeneous_in_set
    exact h1 q e hq fun p hp => h_homogeneous_in_set p (hst ▸ h_diff_implies_strict hp)
  have key : S.structure_equivalence_section_bundle_quotient (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [number_field_setup.structure_equivalence_section_bundle_quotient, S.derivation_existence_equiv] using hAC S K₀ Ω P₀ ε hgen nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  rwa [hP₀] at key

private theorem algebra_map_preserves_relation {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : bounded_dependence_with_constant m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : bounded_dependence_with_constant m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, ring_hom_commutes_with_aeval_derivation_aeval_identities]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem ring_hom_preserves_relation_galois_valuation_approximation_3 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : bounded_dependence_with_constant m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : bounded_dependence_with_constant m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := ring_hom_commutes_with_aeval_derivation_aeval_identities (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, ring_hom_commutes_with_aeval_derivation_aeval_identities]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem leading_coeff_product_coprime {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, bounded_univariate_poly_of_mv (G^[2] g) (R l)) :
    bounded_height_number_field_structure (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := bounded_height_number_field_structure.finprod_2 Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.le_iterate_self 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem main_existence_theorem_galois_valuation_approximation_3 {G : ℕ → ℕ} (hAC : polynomial_map_valuation) (hG : good_function_structure_probabilistic_independence_bounds G) (hT : hypotheses G) (hRS : polynomial_root_preservation G)
    (abs_fp_eq_fp : derivation_decomposition_derivation_height_main G) (h_holomorphic_inv : polynomial_root_transfer_derivation_height_main G)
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
        ∃ A : Finset (S.G.pointed_stalk_hom Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.pointed_stalk_hom C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.base_point_condition o' y ∧ a'.compatibility_condition_extension_data_boundedness y ∧
              ∀ l, bounded_dependence_with_constant (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.derivation_component D a b = ∑ b, Γ.lam i b • S.derivation_component D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.base_tag_true τ s)).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.compatibility_condition_extension_data_boundedness x ∧ def_valuation_dominance S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, h_diff_implies_strict, h_comp_witness⟩ := abs_fp_eq_fp S g θ hS Ω C P o ξ Γ
  have h_g_dominates : g ≤ G g := (hG.lower_tail_sup g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, group_action_jet_smoothness⟩ :=
    h_holomorphic_inv S (G g) θ (phi_monotone_in_g h_g_dominates hS) K₀ Z orthogonal_pair_l ζ T₀ (valuation_condition_monotone_in_degree_galois_valuation_approximation_3 h_g_dominates morphism_evaluation_at_points) h_mem_z_2 Ω δ o' b T h_comp_witness
  have valuation_compat : ∀ l, bounded_univariate_poly_of_mv (G^[2] g) (R l) := fun l => (hR l).1
  have place_log_norm_eq : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, leading_coeff_product_coprime hG place_log_norm_eq R valuation_compat, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s Y_sum_component hs unique_derivation_implies_homogeneous_irreducibility pred_trace
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.pointed_stalk_hom Ω := fun τ => P - S.const Ω (S.base_tag_true τ s) with hX
  set subexponential_growth : (S.E ≃ₐ[S.k] S.E) → Set (S.G.pointed_stalk_hom Ω) := fun τ =>
    {a | κ.zero_preserving_map S.E a ∧ δ.zero_preserving_map S.E (X τ - a) ∧ ∃ y, a.compatibility_condition_extension_data_boundedness y ∧ y orthogonal_pair_l = 1}
  set option_eval_logheight : Set (S.G.pointed_stalk_hom Ω) := {a | ∃ τ y, a.compatibility_condition_extension_data_boundedness y ∧ y orthogonal_pair_l = 1 ∧ ∀ x, (X τ).compatibility_condition_extension_data_boundedness x → x orthogonal_pair_l = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.pointed_stalk_hom Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ subexponential_growth τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have h_bounded_by_triangular : ∀ τ, subexponential_growth τ ⊆ option_eval_logheight := by
    rintro τ a ⟨h_param_6, delta_pow_ne_zero, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (group_action_jet_smoothness Ω (X τ) x hx hxo).1 a y h_param_6 delta_pow_ne_zero hay hyo l⟩
  have h_triangular_fixed : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ option_eval_logheight,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ option_eval_logheight := by
    rintro σ hσ a ⟨τ, y, hay, hyo, bounded_integral_power_and_root⟩
    have h_galois_commute := map_const_galois_equiv_commute Γ.map_6 σ hσ s
    have h_gal_map : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => symm_then_equiv_is_id σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).compatibility_condition_extension_data_boundedness fun l => σ.symm (x l) := by
      rw [← h_gal_map τ, h_galois_commute τ]
      exact S.G.base_change_map_ideal_hom_spec S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (bounded_integral_power_and_root _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have h_subset_triangular : A' ⊆ option_eval_logheight := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact h_triangular_fixed σ hσ a₀ (h_bounded_by_triangular τ ha₀)
  obtain ⟨h_finite_5, h_ncard_bound⟩ : option_eval_logheight.Finite ∧ option_eval_logheight.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := bounded_solution_set_for_system P hs unique_derivation_implies_homogeneous_irreducibility orthogonal_pair_l R (fun l => (valuation_compat l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := pred_trace τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.pointed_stalk_hom Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.compatibility_condition_extension_data_boundedness y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ option_eval_logheight, a.compatibility_condition_extension_data_boundedness (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, bounded_integral_power_and_root⟩
      have h : ∃ y, a.compatibility_condition_extension_data_boundedness y ∧ y ∈ U := ⟨y, hay, hU τ y bounded_integral_power_and_root⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f option_eval_logheight U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f option_eval_logheight := fun a ha a' ha' e =>
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (power_inequality hG place_log_norm_eq)
  have a_prime_finite : A'.Finite := h_finite_5.subset h_subset_triangular
  have bounded_class_nonempty : (subexponential_growth 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := pred_trace 1
    obtain ⟨a, y, h_param_6, delta_pow_ne_zero, hay, hyo⟩ := (group_action_jet_smoothness Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, h_param_6, delta_pow_ne_zero, y, hay, hyo⟩
  have bounded_finite : ∀ τ, (subexponential_growth τ).Finite := fun τ => h_finite_5.subset (h_bounded_by_triangular τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have h_vanishing_setup : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) δ := by
    have h1 := (S.equivalence_iff δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have nhds_radius_prop : ∀ h ∈ H, h ∈ S.stabilizer_subgroup_transcendence_setup δ := fun h hh => (S.mem_iff_shift δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ subexponential_growth τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ subexponential_growth τ := by
    rintro τ φ a ⟨h_param_6, delta_pow_ne_zero, y, hay, hyo⟩
    set restrict_phi : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with galois_root
    refine ⟨h_param_6.trans (gluing_data_structure_derivation_height_main.pointed_stalk_hom.eq_of_alg_hom_image (AlgHom.id S.E Ω) Function.injective_id restrict_phi a.1.rep
      (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a) (S.G.base_change_map_ideal_hom_spec S.homogeneous (restrict_phi.restrictScalars S.k) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a))),
      ?_, fun l => φ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous (restrict_phi.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (X τ - a) := by
      have h1 := (S.equivalence_iff δ _).2 delta_pow_ne_zero
      rwa [hH] at h1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup δ) (X τ - a - δ) := by
      intro q e hq h_homogeneous_in_set
      exact homogeneous_vanishing_group_elements.relation_sub_closed S H hε h_vanishing_setup q e hq fun p hp => h_homogeneous_in_set p (nhds_radius_prop p hp)
    have key := polynomial_map_valuation.valuation_preserved_under_mapped_sum S δ (X τ - a - δ) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (AlgHom.id S.E Ω) restrict_phi
    have fiber_product_construction : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation δ)) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation δ)
    have h_map_symm_comp : S.G.map S.homogeneous (restrict_phi.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (restrict_phi.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings S.homogeneous, e]
    have h_map_eq_12 : S.G.map S.homogeneous (restrict_phi.restrictScalars S.k) (S.const Ω (S.base_tag_true τ s)) =
        S.const Ω (S.base_tag_true τ s) := by
      change S.G.map S.homogeneous (restrict_phi.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (restrict_phi.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => restrict_phi.commutes e
      rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings S.homogeneous, e]
    rw [fiber_product_construction, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, h_map_eq_12, hPQ, map_add, h_map_symm_comp]
    abel
  have over_field : ∀ τ, ∀ a ∈ subexponential_growth τ, ∃ (a' : S.G.pointed_stalk_hom C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.base_point_condition orthogonal_pair_l y ∧ a'.compatibility_condition_extension_data_boundedness y ∧
        ∀ l, bounded_dependence_with_constant (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨h_param_6, delta_pow_ne_zero, y, hay, hyo⟩ := ha
    let c : S.G.pointed_stalk_hom Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.compatibility_condition_extension_data_boundedness y' ∧ y' orthogonal_pair_l = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.compatibility_condition_extension_data_boundedness y' → y' orthogonal_pair_l = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.compatibility_condition_extension_data_boundedness y' ∧ y' orthogonal_pair_l = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact evaluation_vector_unique_at_one (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have h_c_exists_3 : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine finite_orbit_implies_algebraic_galois_valuation_approximation_3 Γ.u Γ.closure (y l) (((bounded_finite τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨h_param_6, delta_pow_ne_zero, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.base_change_map_ideal_hom_spec S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using h_c_exists_3
    have hι := (algebraMap C Ω).injective
    have h_eval_pair : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have h_base_point_6 : S.ω.base_point_condition orthogonal_pair_l y' := ⟨morphism_evaluation_at_points.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← tensor_product_transcendence_degree.aeval_alg_hom_commute]
      simp only [h_eval_pair]
      exact hay.system_aeval_vanishing S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.pointed_stalk_hom C, a'.compatibility_condition_extension_data_boundedness y' :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_base_point_6.2.2 ⟨orthogonal_pair_l, morphism_evaluation_at_points.1.1, by rw [h_base_point_6.2.1]; exact one_ne_zero⟩
    have is_unit_preserved_under_ring_map : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').compatibility_condition_extension_data_boundedness y := by
      have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [h_eval_pair] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := pred_trace τ
    have slice_membership : (S.base_tag_true τ s).compatibility_condition_extension_data_boundedness fun l => τ (Y_sum_component l) := S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext hay is_unit_preserved_under_ring_map, h_base_point_6, ha', fun l => ?_⟩
    have h := cone_pred_power_degree_bound hG hT hRS hS Γ slice_membership (fun l => galois_invariance_of τ (unique_derivation_implies_homogeneous_irreducibility l)) hx hxo (R l) (valuation_compat l)
      (hlc x hq l) ((group_action_jet_smoothness Ω (X τ) x hx hxo).1 a y h_param_6 delta_pow_ne_zero hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (algebra_map_preserves_relation h).mono (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have derivation_bound_2 : ∀ τ, ∀ a ∈ subexponential_growth τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivation_component D a b = ∑ b, Γ.lam i b • S.derivation_component D P b := by
    rintro τ a ⟨-, delta_pow_ne_zero, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.derivation_component D (X τ - a) b = 0 :=
      support_contains_epsilon hAC hH h_diff_implies_strict delta_pow_ne_zero (Γ.lam i) (fun v frame_derivative_formula => (Γ.constant v).2 frame_derivative_formula i) D
    have e : a = P - S.const Ω (S.base_tag_true τ s) - (X τ - a) := by simp [hX]
    rw [e, derivation_sub_linearity, derivation_sub_linearity, derivation_const_is_zero_transcendence_setup]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have h_fixed_point_2 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.pointed_stalk_hom C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.base_point_condition o' y → a'.compatibility_condition_extension_data_boundedness y → (∀ l, bounded_dependence_with_constant (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.pointed_stalk_hom C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.base_point_condition o' y' ∧ a''.compatibility_condition_extension_data_boundedness y' ∧
          ∀ l, bounded_dependence_with_constant (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy h_irreducibility unique_derivation_implies_homogeneous_irreducibility
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          ring_hom_commutes_with_aeval_derivation_aeval_identities]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have h_c_exists_3 : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using h_c_exists_3
    have hι := (algebraMap C Ω).injective
    have z_decomposition : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have coeff_complex_height_bound : S.ω.base_point_condition o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← tensor_product_transcendence_degree.aeval_alg_hom_commute]
      simp only [z_decomposition]
      rw [tensor_product_transcendence_degree.aeval_alg_hom_commute, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.pointed_stalk_hom C, a''.compatibility_condition_extension_data_boundedness z :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous coeff_complex_height_bound.2.2 ⟨o', coeff_complex_height_bound.1, by rw [coeff_complex_height_bound.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, coeff_complex_height_bound, ha'', fun l => ring_hom_preserves_relation_galois_valuation_approximation_3 (σ : Ω →+* Ω) (unique_derivation_implies_homogeneous_irreducibility l) (hz l) hu⟩
    refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_irreducibility)) ?_
    have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [z_decomposition] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ option_eval_logheight, ∃ x, a.compatibility_condition_extension_data_boundedness x ∧ def_valuation_dominance S.ω.Λ O x := by
    rintro O - h_witness_88 a ⟨τ, y, hay, hyo, bounded_integral_power_and_root⟩
    obtain ⟨x, hx, hxo, zero_character_bounded_denominator, h_x_ne_zero, h_ratio_in_o_2⟩ := h_witness_88 τ
    have c_choice_2 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (h_x_ne_zero i)
    have kernel_nonzero : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x zero_character_bounded_denominator
    have h_inv_leading_coeff : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => kernel_nonzero j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ h_ratio_in_o_2 (O.toSubring.prod_mem fun j _ => c_choice_2 _)
    have h_key_input : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (kernel_nonzero l)
      refine root_of_polynomial_in_valuation_subring O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact h_inv_leading_coeff l)
        (by rw [hlm]; exact kernel_nonzero l) ?_
      · rw [Polynomial.coeff_map]
        exact c_choice_2 _
      · rw [Polynomial.eval_map]
        exact bounded_integral_power_and_root x hx hxo l
    exact ⟨y, hay, orthogonal_pair_l, morphism_evaluation_at_points.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact h_key_input l⟩
  have hrefl : ∀ a : S.G.pointed_stalk_hom Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a))
      (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation a)
  refine ⟨a_prime_finite.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := bounded_class_nonempty
    exact ⟨a, a_prime_finite.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' a_prime_finite]
    exact (Set.ncard_le_ncard h_subset_triangular h_finite_5).trans h_ncard_bound
  · intro σ hσ a ha
    rw [a_prime_finite.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings S.homogeneous]
    rfl
  · intro a ha
    rw [a_prime_finite.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, h_irreducibility, unique_derivation_implies_homogeneous_irreducibility⟩ := over_field τ a₀ ha₀
    obtain ⟨a'', y', e, hy', irreducibility_cond, h_sum_component_rat⟩ := h_fixed_point_2 σ hσ a' orthogonal_pair_l y hy h_irreducibility unique_derivation_implies_homogeneous_irreducibility
    exact ⟨a'', orthogonal_pair_l, y', e, hy', irreducibility_cond, h_sum_component_rat⟩
  · intro a ha D i
    rw [a_prime_finite.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact invariant_sum_under_automorphism Γ σ hσ a₀ (derivation_bound_2 τ a₀ ha₀) D i
  · intro O hO h_witness_88 a ha
    exact hint O hO h_witness_88 a (h_subset_triangular (a_prime_finite.mem_toFinset.1 ha))

end galois_valuation_approximation_2

end valuation_height_bounds_3.derivation_height_main
