module
public import Proofs.valuation_poly_annihilation
public import Proofs.bounded_height_property
public import Proofs.derivation_height_nonvanishing
public import Proofs.algebraic_independence_approx
public import Proofs.poly_coefficient_norms
public import Proofs.coeff_sum_submultiplicative_2
public import Proofs.transcendence_basis_extension_2
public import Proofs.algebraic_independence_eval
public import Proofs.algebraic_independence_vanishing
public import Proofs.derivation_schur_vanishing
public import Proofs.schur_vanishing_degree_bound
public import Proofs.height_algebra_map_bound
public import Proofs.local_uniformization
public import Proofs.derivation_transcendence_3
public import Proofs.scalar_subgroup_bound
public import Proofs.aeval_scalar_extension
public import Proofs.derivation_algebraic_transfer
public import Proofs.scaled_approximation
public import Proofs.galois_automorphism_equivariance
public import Proofs.derivation_vanishes_eta
public import Proofs.stability_subgroup_diff
public import Proofs.schmidt_height_invariance
public import Proofs.bounded_height_extension

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding schur_vanishing_and_height_bounds
theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem degree_bound_aeval_2 {G : ℕ → ℕ} (hG : has_nat_size.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, bounded_dependence_with_constant g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : bounded_height_number_field_structure g q) : bounded_dependence_with_constant (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, has_nat_size.coefficient_norm_and_ball_containment.constant_one_genericity.mono (Nat.zero_le g), by simp, by simp⟩

theorem algebra_map_composition_property {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : def_specialization E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem approx_bound_unit_implies {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : bounded_algebraic_dependence g fun _ : Unit => c) : bounded_dependence_with_constant g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem real_chain_inequality_bound {y f r1 c1 s S₁ f₁ c2 D₁ matrix_divisibility_implies_subspace_preservation L four_element_fin_vector : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (rational_in_zmultiples_implies_zero : 0 ≤ f)
    (hf : f ≤ four_element_fin_vector) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (norm_inv_two_complex_le_one : 0 ≤ c2) (obtain_extra : D₁ ≤ matrix_divisibility_implies_subspace_preservation * L) (hL : 1 ≤ L) :
    y ≤ four_element_fin_vector * (r1 * (c1 * (1 + c2 * (1 + matrix_divisibility_implies_subspace_preservation)))) * L := by
  have h1 : s ≤ c2 * (1 + matrix_divisibility_implies_subspace_preservation) * L := by
    have approximation_bound_transfer : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + matrix_divisibility_implies_subspace_preservation * L) := mul_le_mul_of_nonneg_left (by linarith) norm_inv_two_complex_le_one
    have h3 : c2 * (1 + matrix_divisibility_implies_subspace_preservation * L) ≤ c2 * (1 + matrix_divisibility_implies_subspace_preservation) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + matrix_divisibility_implies_subspace_preservation)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ four_element_fin_vector * (r1 * (c1 * ((1 + c2 * (1 + matrix_divisibility_implies_subspace_preservation)) * L))) := by
    have reduction_coordinate_height_dichotomy : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ four_element_fin_vector * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf reduction_coordinate_height_dichotomy
      _ ≤ four_element_fin_vector * (r1 * (c1 * ((1 + c2 * (1 + matrix_divisibility_implies_subspace_preservation)) * L))) := by
        have h_c_sq_bound : 0 ≤ four_element_fin_vector := rational_in_zmultiples_implies_zero.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = four_element_fin_vector * (r1 * (c1 * (1 + c2 * (1 + matrix_divisibility_implies_subspace_preservation)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem exact_metric_extension {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') (hT : hypotheses G)
    (bound_result_2 : algebraic_independence_and_fast_growing_iterates G G') (h_log_height_8 : existence_of_good_extension G) (bounded_lie_approx : iterated_function_field_independence G) (hFE : transcendence_basis_existence_derivation_height_main G)
    (h_intro_41 : galois_fixed_subgroup_scalar_multiple G) (h_cast_nonneg_2 : intermediate_field_existence_derivation_height_main G) (h_kernel_bound_3 : valuation_ring_witness G) (mult_eval_graded_ideal : schwarz_lemma_auxiliary_bound G)
    (analytic_bound : number_field_discriminant_bound_derivation_height_main G) (S : number_field_setup) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.good_point_condition_good_points_derivations o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : abelian_function_data σ)
    (bounded_dependence_14 : ∀ i, field_extension_data g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.pointed_stalk_hom S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (h_stabilizer_comap : P.is_pull_family σ) (hn : n ≠ 0) (hz : (n • P).compatibility_condition_extension_data_boundedness fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) (Q : S.G.pointed_stalk_hom S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.subgroup_transfer_condition (G'' (g + finrank ℚ F)) H ∧ Q.compatibility_condition_extension_data_boundedness (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).is_pull_family σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨hlt, -, -, tower_growth_result, hsum, -⟩ := growth_hierarchy_axioms_holds G hG
  set d := finrank ℚ F with h_diff_def
  obtain ⟨o, x, hx, hPx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  have h_x_decomposition : ∀ i, aeval x (σ i) = 0 := (hPx.membership_iff_range_subset hσ).1 h_stabilizer_comap
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_omega_cond, hξ, sigma_fixes_xi, hbasis, h_spec_prop, hspec, h_subsolution⟩ :=
    transcendence_basis_extension_schur_vanishing_and_height_bounds hG bound_result_2 S hS bounded_dependence_14 hx h_x_decomposition (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨matrix_transform_vanishing, h_meromorphic_entries⟩ : ∃ matrix_transform_vanishing : S.G.pointed_stalk_hom Ω, matrix_transform_vanishing.compatibility_condition_extension_data_boundedness ξ :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.good_tuple_condition_transcendence_setup m matrix_transform_vanishing o ξ T := ⟨hξ, h_meromorphic_entries, hbasis.1, h_spec_prop⟩
  have local_smoothness_2 : S.setup_satisfies_conditions m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have is_match_at : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => tower_growth_result i j m m hij le_rfl
  have wronskian_valuation_bounds : m ≤ G m := (hlt m).le
  obtain ⟨K₀, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, Z, orthogonal_pair_l, h_q, T₀, morphism_evaluation_at_points, h_mem_z_2⟩ := h_log_height_8 S m θ local_smoothness_2 K o₁ ζ hgen
  have prod_in_weight_submodule : S.good_element_transcendence_setup (G m) θ := ⟨local_smoothness_2.mono wronskian_valuation_bounds, hΛ, K₀, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, Z, orthogonal_pair_l, h_q, T₀, morphism_evaluation_at_points, h_mem_z_2⟩
  obtain ⟨Ψ⟩ := hFE S m θ local_smoothness_2 Ω matrix_transform_vanishing o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have h_finrank_eq_3 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [h_finrank_eq_3]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [h_finrank_eq_3]
    have h1 : finrank S.k F ≤ d := by
      rw [h_diff_def, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans wronskian_valuation_bounds))
  obtain ⟨V, R, hV, h_v_bound_2, r_nonneg, h_eventually_bound_2, h_transform_exists⟩ := h_intro_41 S (G m) θ prod_in_weight_submodule Ω matrix_transform_vanishing o ξ T Ψ F₀ inferInstance hF₀
  have localization_eq : ∀ e, e ≤ G^[50] m → not_algebraically_independent_wrt_bound e ξ T x := fun e he => from_nonvanishing hspec hbasis.1 fun H hH hW => by
    have h := h_subsolution (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.base_tag_true τ (n • P) = n • P := by
    intro τ hτ
    have h := group_law_equivariant_under_automorphism S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have algebra_map_injective_3 : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.base_tag_true τ P - P) ∈ Ψ.H :=
    h_transform_exists P x n hPx (localization_eq _ (is_match_at 2 50 (by norm_num))) hn hfix
  have exponential_inverse_for_level_two : m ≤ G^[2] m := is_match_at 0 2 (by norm_num)
  obtain ⟨o', index_map_2, T', transcendence_result, dual_tangent_schmidt, h_last_component_37⟩ := iterated_transcendence_construction hT bounded_lie_approx hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans exponential_inverse_for_level_two)) (hSP.mono exponential_inverse_for_level_two) hbasis r_nonneg h_eventually_bound_2
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (is_match_at 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := h_cast_nonneg_2 S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • matrix_transform_vanishing) o' index_map_2 T' transcendence_result dual_tangent_schmidt
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, h_compat_residue, y, h_factorial_bound_2, hy, hint⟩ := h_kernel_bound_3 S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z orthogonal_pair_l h_q T₀
    (morphism_evaluation_at_points.mono (is_match_at 1 5 (by norm_num))) h_mem_z_2 Ω C (R • matrix_transform_vanishing) o' index_map_2 Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', transcendence_result.1.1, by rw [transcendence_result.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_construction, h_weighted_sum_4, weighted_sum⟩ := derivation_weighted_sum_construction S C Γ hN nn h_compat_residue y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, h_in_or_inv, h_phi_eq_alpha, hunit, hloc⟩ := growth_bound_local_lipschitz ξ x hspec
  have h_bounded_dependence_35 : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → bounded_dependence_with_constant e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => nonvanishing_under_size_bound (localization_eq e he) hbasis.1 φ hloc a hs h0
  let EB : alg_indep_data_algebraic_independence_bounding := ⟨Ω, T, fun t : T => ξ t, (S.alg_indep_over_E_iff_Q _).1 hbasis.1⟩
  have h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G := hT.1.1
  have log_height_comp : P.compatibility_condition_extension_data_boundedness fun l => φ ⟨ξ l, h_in_or_inv l⟩ := by
    convert hPx using 1
    exact funext h_phi_eq_alpha
  obtain ⟨scaled_approx_pair, h_scaled_approx_preserved⟩ := scaled_approximation_preservation S φ hunit h_in_or_inv h_meromorphic_entries log_height_comp R transcendence_result.2.1 transcendence_result.1.2.1 fun a l implies_hecke_eigenvec_and_sl2_triple_3 => by
    have kernel_nonzero : index_map_2 l ≠ 0 := right_ne_zero_of_mul_eq_one implies_hecke_eigenvec_and_sl2_triple_3
    have ha : (a : Ω) = (index_map_2 l)⁻¹ := eq_inv_of_mul_eq_one_left implies_hecke_eigenvec_and_sl2_triple_3
    refine h_bounded_dependence_35 a (G^[4] m) (is_match_at 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero kernel_nonzero)
    rw [ha]
    exact ((h_extra_48 EB _ _ _ (h_last_component_37 l) (h_last_component_37 l)).2.2.2.1 : bounded_dependence_with_constant (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_condition_5, -⟩ := hS
    exact h_condition_5.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => index_map_2 t
  let EB' : alg_indep_data_algebraic_independence_bounding := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) index_map_2
  have h_pow_le_pow : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (is_match_at 5 6 (by norm_num))
  have h_good_tuple_2 : EB'.good_tuple_structure_truncated_gauge_approximation (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := is_match_at 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.algebraic_independence_transfer_transcendence_setup (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono h_pow_le_pow
  have hquot : ∀ j l, bounded_rational_expression (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ h_good_tuple_2 ((algebraic_independence_sum_extension _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose semiconj_map countable_alg_closed hqa hqb h_q_ne_zero_2 h_cover_witness using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨index_map_2 l, scaled_approx_pair l⟩
  let galois_orbit_finiteness_3 : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨index_map_2 l, scaled_approx_pair l⟩
  let section_map : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have h_complexity_bound_2 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval galois_orbit_finiteness_3 q : A) : Ω) = aeval W' q := fun q => by
    have h := ring_hom_commutes_with_aeval_adic_valuation_main_theorems A.val.toRingHom galois_orbit_finiteness_3 q
    have e : A.val.toRingHom ∘ galois_orbit_finiteness_3 = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have h_aeval_commute : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval galois_orbit_finiteness_3 q) = aeval section_map q := fun q => by
    have h := ring_hom_commutes_with_aeval_adic_valuation_main_theorems φ.toRingHom galois_orbit_finiteness_3 q
    have e : φ.toRingHom ∘ galois_orbit_finiteness_3 = section_map := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have h_bounded_dependence_13 : ∀ l, bounded_dependence_with_constant (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.algebraic_independence_transfer_transcendence_setup (hS.mono (hgk 7)) _
    · exact (h_last_component_37 l).mono (is_match_at 3 7 (by norm_num))
  have phi_injective_3 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval galois_orbit_finiteness_3 q) ≠ 0 := fun q hq h0 =>
    h_bounded_dependence_35 _ (G^[8] m) (is_match_at 8 50 (by norm_num))
      (by rw [h_complexity_bound_2, ← hsucc 7]; exact degree_bound_aeval_2 hT.1.2.1 EB W' h_bounded_dependence_13 q hq) (by rw [h_complexity_bound_2]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (phi_injective_3 _ (hqb j l) (h_q_ne_zero_2 j l))
    have hu' : ((u : A) : Ω) = aeval W' (countable_alg_closed j l) := by rw [hu, h_complexity_bound_2]
    have e : algebraMap C Ω (y j l) = ((aeval galois_orbit_finiteness_3 (semiconj_map j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, h_complexity_bound_2, ← h_cover_witness j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval section_map (semiconj_map j l) / aeval section_map (countable_alg_closed j l) := fun j l => by
    have hb := phi_injective_3 _ (hqb j l) (h_q_ne_zero_2 j l)
    rw [h_aeval_commute] at hb
    rw [eq_div_iff hb, ← h_aeval_commute, ← h_aeval_commute, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_complexity_bound_2, h_complexity_bound_2, mul_comm]
    exact h_cover_witness j l
  let finset_lam_image : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ finset_lam_image
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_condition_5, -⟩ := hS
    exact h_condition_5.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : bounded_finset_derivation_height_main (G^[7] m) V₁ := by
    have is_homogeneous_2 : bounded_finset_derivation_height_main (G^[6] m) finset_lam_image := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have entropy_bound_2 : S.ω.g ≤ G^[5] m := hg1.trans (is_match_at 0 5 (by norm_num))
        calc finset_lam_image.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp entropy_bound_2).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.bounded_algebraic_dependence_2 ib.1 ib.2).1.mono h_pow_le_pow
    have h_bounded_derivation_height : bounded_finset_derivation_height_main (G^[6] m) V := hV.mono (is_match_at 2 6 (by norm_num))
    exact (h_bounded_derivation_height.stab_union is_homogeneous_2).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨h_nf_result, q1_nat_degree, obtain_result_9⟩ := analytic_bound (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with h_adjoin_def_3
  have hH : Ψ.H ≤ S.stabilizer_subgroup_transcendence_setup (R • matrix_transform_vanishing) := subgroup_le_smul S Ψ.le Ψ.exists_mth_root_in_idele_group r_nonneg
  have h_exists_x_2 : x' o' = 1 := by
    change φ ⟨index_map_2 o', scaled_approx_pair o'⟩ = 1
    rw [show (⟨index_map_2 o', scaled_approx_pair o'⟩ : A) = 1 from Subtype.ext transcendence_result.1.2.1, map_one]
  have specialization : def_specialization S.E index_map_2 x' := algebra_map_composition_property A φ index_map_2 scaled_approx_pair
  have h_t_in_f1 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine intermediate_field_galois_characterization F₁ fun τ hτ => ?_
    let tau_algebra_equiv : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have h_tau_fixed : tau_algebra_equiv ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := algebra_map_injective_3 tau_algebra_equiv h_tau_fixed fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.base_tag_true tau_algebra_equiv (R • P) = R • P + R • (S.base_tag_true tau_algebra_equiv P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have h_destructured_2 : (R • P + R • (S.base_tag_true tau_algebra_equiv P - P)).compatibility_condition_extension_data_boundedness fun l => τ (x' l) := by
      rw [← hact]
      exact group_law_equivariant_under_automorphism S tau_algebra_equiv h_scaled_approx_preserved
    have h_weight_component : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := tau_algebra_equiv.commutes θ
    have h_remaining_22 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval section_map q) := fun q => by
      have h := ring_hom_commutes_with_aeval_adic_valuation_main_theorems (τ : S.E →+* S.E) section_map q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ section_map := funext fun i => by
        rcases i with _ | l
        · exact h_weight_component.symm
        · rfl
      rw [show τ (aeval section_map q) = (τ : S.E →+* S.E) (aeval section_map q) from rfl, h, e]
    have hbx : aeval section_map (countable_alg_closed j l) ≠ 0 := by rw [← h_aeval_commute]; exact phi_injective_3 _ (hqb j l) (h_q_ne_zero_2 j l)
    have key := reduce_ratio_well_defined S C Γ hH Ψ.exists_mth_root_in_idele_group (y j l).2 (by rw [mul_comm]; exact h_cover_witness j l) h_scaled_approx_preserved specialization
      hs h_destructured_2 (by rw [h_exists_x_2, map_one]) hbx (by rw [h_remaining_22]; exact (map_ne_zero _).2 hbx)
    rw [h_remaining_22, h_remaining_22] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have h_degree_bound_50 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := h_pow_le_pow; omega
    have h2 : N ≤ G^[6] m := h_factorial_bound_2.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have h_iterate_growth : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (is_match_at 6 7 (by norm_num))
  obtain ⟨hh, h_bounded_poly, h_log_height_eval, h_inductive_result_2⟩ := mult_eval_graded_ideal S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn h_compat_residue
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_degree_bound_50 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h_iterate_growth)
    (fun i => (Γ.bounded_algebraic_dependence_2 i.1 i.2).1.mono (h_pow_le_pow.trans (is_match_at 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h_iterate_growth, (hy j).2.2.1, fun D i => h_construction j D i⟩) h_weighted_sum_4
  have h_bounded_dep_34 : ∀ j l, bounded_dependence_with_constant (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ h_bounded_dependence_13 ⟨semiconj_map j l, countable_alg_closed j l, hqa j l, hqb j l, h_q_ne_zero_2 j l, h_cover_witness j l⟩
  have h_theta_in : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have lam_in_f1 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, h_theta_in⟩ (Sum.elim (fun ib => ⟨_, lam_in_f1 ib.1 ib.2⟩) fun j_invariant_like => ⟨_, h_t_in_f1 j_invariant_like.1 j_invariant_like.2⟩)
  let lexicographic_value_group : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have h_lex_value_in_a : ∀ i, algebraMap C Ω (lexicographic_value_group i) ∈ A := fun i => by
    rcases i with _ | (ib | j_invariant_like)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA j_invariant_like.1 j_invariant_like.2
  have h_phi_eq_2 : ∀ i, φ ⟨_, h_lex_value_in_a i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | j_invariant_like)
    · have e : (⟨_, h_lex_value_in_a none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, h_lex_value_in_a (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have h_struct_equiv_2 : zero_preserving_map lexicographic_value_group x₁ := by
    intro f hf
    refine eq_of_alg_hom_image A φ (fun i => algebraMap C Ω (lexicographic_value_group i)) h_lex_value_in_a x₁ h_phi_eq_2 f ?_
    have h := ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap C Ω) lexicographic_value_group f
    rw [hf, map_zero] at h
    exact h.symm
  have bounded_dependence_iterate_2 : ∀ i, bounded_dependence_with_constant (G^[8] m) EB.y (algebraMap C Ω (lexicographic_value_group i)) := fun i => by
    rcases i with _ | (ib | j_invariant_like)
    · change bounded_dependence_with_constant _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraic_independence_transfer_transcendence_setup (hS.mono (hgk 8)) _
    · change bounded_dependence_with_constant _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.bounded_algebraic_dependence_2 ib.1 ib.2).1
      refine approx_bound_unit_implies _ ⟨H, h0, hb.mono (h_pow_le_pow.trans (is_match_at 6 8 (by norm_num))), ?_⟩
      have h := ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact h_bounded_dep_34 j_invariant_like.1 j_invariant_like.2
  have aeval_ne_zero_2 : aeval x₁ hh ≠ 0 := by
    have sym_implies : aeval (fun i => algebraMap C Ω (lexicographic_value_group i)) hh ≠ 0 := by
      have h := ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap C Ω) lexicographic_value_group hh
      change aeval (algebraMap C Ω ∘ lexicographic_value_group) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 h_log_height_eval
    have hmem : aeval (fun i => algebraMap C Ω (lexicographic_value_group i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (lexicographic_value_group i)) hh = ((aeval (fun i => (⟨_, h_lex_value_in_a i⟩ : A)) hh : A) : Ω) :=
        (ring_hom_commutes_with_aeval_adic_valuation_main_theorems A.val.toRingHom (fun i => (⟨_, h_lex_value_in_a i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := h_bounded_dependence_35 ⟨_, hmem⟩ (G^[9] m) (is_match_at 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact degree_bound_aeval_2 hT.1.2.1 EB _ bounded_dependence_iterate_2 hh (h_bounded_poly.mono (hsucc 7 ▸ le_rfl))) sym_implies
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, h_lex_value_in_a i⟩ : A)) hh :=
      Subtype.ext (ring_hom_commutes_with_aeval_adic_valuation_main_theorems A.val.toRingHom (fun i => (⟨_, h_lex_value_in_a i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := ring_hom_commutes_with_aeval_adic_valuation_main_theorems φ.toRingHom (fun i => (⟨_, h_lex_value_in_a i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, h_lex_value_in_a i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext h_phi_eq_2
    rw [h2, e2, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := h_inductive_result_2 F₁ x₁ h_struct_equiv_2 aeval_ne_zero_2 ∅ fun v _ => ⟨⟨0, hN⟩,
    trivial_partition_finite_place hΛ v (o := h_compat_residue ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (h_compat_residue ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have h_card_bound_35 : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have analytic_approx : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (is_match_at 0 7 (by norm_num)))
    have n_le_iterate_2 : N ≤ G^[6] m := h_factorial_bound_2.trans (hsucc 5).le
    have pow_expand : S.r + 1 ≤ G^[6] m := hr1.trans (is_match_at 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ n_le_iterate_2 pow_expand).2.1
    have z_sub_x_ne_zero : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ analytic_approx h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (is_match_at 1 8 (by norm_num))
    exact (hsum 8 m _ _ z_sub_x_ne_zero h1).1
  choose numerator_index_type_filtered_submodule_main_theorem h_scaling_2 h_height_bound_43 radius_bound_2 using fun l => schmidt_height_bound_multivariate hT hG S Ψ r_nonneg C Γ y weighted_sum EB.indep h_card_bound_35
    (fun j l => (h_bounded_dep_34 j l).mono (is_match_at 8 9 (by norm_num))) (fun l => (Ψ.map_6.2.2 l).mono (is_match_at 1 9 (by norm_num))) l
  obtain ⟨A', h_le_a, φ', h_subalg_extension_hom, group_morphism_eq_of_hom_eq⟩ := subalgebra_extension_homomorphism (localization_eq (G m) (is_match_at 1 50 (by norm_num))) A φ hunit h_in_or_inv
    h_phi_eq_alpha EB.indep Ψ.η Ψ.map_6.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, h_subalg_extension_hom l⟩
  have h_xi_in_a_prime : ∀ l, ξ l ∈ A' := fun l => h_le_a (h_in_or_inv l)
  have h_phi_eq_x : ∀ l, φ' ⟨ξ l, h_xi_in_a_prime l⟩ = x l := fun l => (group_morphism_eq_of_hom_eq ⟨ξ l, h_in_or_inv l⟩).trans (h_phi_eq_alpha l)
  have aeval_vanishes : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := algebra_map_composition_property A' φ' Ψ.η h_subalg_extension_hom (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have h_place_height : e o = 1 := by
    have h := aeval_vanishes (X o - 1) (by simp [Ψ.map_6.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.pointed_stalk_hom S.E, Q.compatibility_condition_extension_data_boundedness e :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous (fun i => aeval_vanishes _ (Ψ.map_6.1.2.2 i))
      ⟨o, Ψ.map_6.1.1, by rw [h_place_height]; exact one_ne_zero⟩
  have h_compat_bounded_3 : P.compatibility_condition_extension_data_boundedness fun l => φ' ⟨ξ l, h_xi_in_a_prime l⟩ := by
    convert hPx using 1
    exact funext h_phi_eq_x
  obtain ⟨hPQ, h_parity_preserving⟩ := difference_in_stability_subgroup S φ' h_meromorphic_entries Ψ.map_6.2.1 h_xi_in_a_prime h_subalg_extension_hom Ψ.frobenius_twisted_eq Ψ.le hσ ((h_meromorphic_entries.membership_iff_range_subset hσ).2 sigma_fixes_xi) h_compat_bounded_3 hQ
  let q_parameter : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, h_t_in_f1 q.1 q.2⟩
  let y_coord : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have ring_hom_comp_eq : A.val.toRingHom.comp (aeval y_coord).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [y_coord])
  have h_ring_hom_comp : φ.toRingHom.comp (aeval y_coord).toRingHom = (aeval fun q => (q_parameter q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [y_coord, q_parameter, t])
  have r_expression : ∀ l, (numerator_index_type_filtered_submodule_main_theorem l).eval₂ (aeval fun q => (q_parameter q : S.E)).toRingHom (e l) = 0 := fun l => by
    let a_prime_map : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, h_le_a (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval a_prime_map).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [a_prime_map])
    have h2 : φ'.toRingHom.comp (aeval a_prime_map).toRingHom = (aeval fun q => (q_parameter q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact group_morphism_eq_of_hom_eq ⟨_, hyA q.1 q.2⟩)
    have h0 : (numerator_index_type_filtered_submodule_main_theorem l).eval₂ (aeval a_prime_map).toRingHom ⟨Ψ.η l, h_subalg_extension_hom l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (numerator_index_type_filtered_submodule_main_theorem l) (aeval a_prime_map).toRingHom A'.val.toRingHom ⟨Ψ.η l, h_subalg_extension_hom l⟩
      rw [h1] at h
      exact h.trans (radius_bound_2 l))
    have h3 := Polynomial.hom_eval₂ (numerator_index_type_filtered_submodule_main_theorem l) (aeval a_prime_map).toRingHom φ'.toRingHom ⟨Ψ.η l, h_subalg_extension_hom l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have h_iterate_bound_17 : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have h_intro_var_53 : ∀ l, ∃ k, aeval q_parameter ((numerator_index_type_filtered_submodule_main_theorem l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := h_height_bound_43 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval y_coord ((numerator_index_type_filtered_submodule_main_theorem l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((numerator_index_type_filtered_submodule_main_theorem l).coeff k) := RingHom.congr_fun ring_hom_comp_eq _
    have hw : ∀ q : Fin N × Fin (S.r + 1), bounded_dependence_with_constant (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (h_bounded_dep_34 q.1 q.2).mono (is_match_at 8 11 (by norm_num))
    have hb : bounded_height_number_field_structure (G^[11] m) ((numerator_index_type_filtered_submodule_main_theorem l).coeff k) := ((h_scaling_2 l).2 k).mono h_iterate_bound_17
    have hsz' := degree_bound_aeval_2 hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have log_height_upper_bound_height_bounds_and_monotonicity : bounded_dependence_with_constant (G^[12] m) EB.y ((aeval y_coord ((numerator_index_type_filtered_submodule_main_theorem l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have kernel_nonzero := h_bounded_dependence_35 _ (G^[12] m) (is_match_at 12 50 (by norm_num)) log_height_upper_bound_height_bounds_and_monotonicity (by rw [hc]; exact hk)
    have frame_derivative_formula : φ (aeval y_coord ((numerator_index_type_filtered_submodule_main_theorem l).coeff k)) = algebraMap F₁ S.E (aeval q_parameter ((numerator_index_type_filtered_submodule_main_theorem l).coeff k)) := by
      have h := RingHom.congr_fun h_ring_hom_comp ((numerator_index_type_filtered_submodule_main_theorem l).coeff k)
      rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap F₁ S.E) q_parameter]
      exact h
    rw [frame_derivative_formula, h0, map_zero] at kernel_nonzero
    exact kernel_nonzero rfl
  obtain ⟨F', bounded_height_ext_2, evaluate_y_over_D, hyv, h_extension_bound, bounded_height_ext⟩ := simultaneous_bounded_height_extension hT.2.2.2.2.2.2.1 F₁ q_parameter e numerator_index_type_filtered_submodule_main_theorem h_scaling_2 h_intro_var_53 r_expression
  have h_q_exists_8 : Q.compatibility_condition_extension_data_boundedness fun l => (evaluate_y_over_D l : S.E) := by
    have h : (fun l => (evaluate_y_over_D l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, h_growth_hierarchy, -⟩ := growth_hierarchy_axioms_holds G' hJ'.1
  have h_g_le_g_2 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_growth_hierarchy 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_growth_hierarchy 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((is_match_at i 50 hi).trans h_omega_cond).trans (h_g_le_g_2 _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have h_finrank_bound_5 : finrank F F₁ ≤ G^[8] m := q1_nat_degree.trans (hsucc 7).le
  have h_iterate_bound_3 : S.r + 1 ≤ G^[11] m := hr1.trans (is_match_at 0 11 (by norm_num))
  have h_g_le_n_2 : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left h_iterate_bound_17 _).trans (hsum 11 m _ _ le_rfl h_iterate_bound_3).2.2.1
  have h_witness_81 : finrank F F' ≤ G^[13] m :=
    h_extension_bound.trans ((Nat.mul_le_mul_right _ (h_finrank_bound_5.trans (is_match_at 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl h_g_le_n_2).2.1)
  have h_iterate_bound_15 : m ≤ G^[7] m := is_match_at 0 7 (by norm_num)
  have iterate_bound_8 : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans h_iterate_bound_15)).1)
  have h_finrank_mul : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have h_finrank_mul_3 : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have h_iterated_growth : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have h_sub_ne_zero : finrank ℚ F₁ ≤ G^[9] m := by
      rw [h_finrank_mul]
      exact (hsum 8 m _ _ (hdm.trans (is_match_at 0 8 (by norm_num))) h_finrank_bound_5).2.1
    exact (hsum 9 m _ _ (is_match_at 7 9 (by norm_num)) h_sub_ne_zero).1
  have h_witness_58 : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (is_match_at 1 9 (by norm_num))
  have h_g_iter_bound : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have ackermann_10_realization : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ h_witness_58 iterate_bound_8).1
    have h_quotient_mul_zero : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ h_iterated_growth (ackermann_10_realization.trans (is_match_at 10 11 (by norm_num)))).2.1
    have h_growth_bound_16 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (h_witness_58.trans (is_match_at 9 12 (by norm_num))) h_quotient_mul_zero).1
    have h_ineq_6 : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (h_g_iter_bound.trans (is_match_at 12 13 (by norm_num))) h_growth_bound_16).2.1
    have iterates_bound : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (is_match_at 0 14 (by norm_num))) h_ineq_6).2.1
    have h_iter_bound : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (is_match_at 0 13 (by norm_num))) le_rfl).2.1
    have h_sum_component := (hsum 15 m _ _ (h_iter_bound.trans (is_match_at 14 15 (by norm_num))) iterates_bound).2.1
    exact h_sum_component.trans (hto 16 (by norm_num))
  have h_approx_bound_16 : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ diophantine_approximation_height_bounds.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, diophantine_approximation_height_bounds.ht (q_parameter q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have h_f1_ne_zero : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, diophantine_approximation_height_bounds.ht (q_parameter q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (q_parameter q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ h_f1_ne_zero]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := real_chain_inequality_bound bounded_height_ext (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [h_finrank_mul_3]; exact_mod_cast Nat.mul_le_mul_left d h_witness_81)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => h_approx_bound_16 _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) obtain_result_9 hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.size_sub_inequality
  refine ⟨Ψ.H, Q, F', bounded_height_ext_2, evaluate_y_over_D, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, matrix_transform_vanishing - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.frobenius_twisted_eq]; rfl⟩, h_q_exists_8, hPQ, h_parity_preserving, h_witness_81.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
