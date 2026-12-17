module
public import Proofs.derivation_height_nonvanishing
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem approximation_monotone_galois_descent_and_iterated_approximation {S : number_field_setup} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.pointed_stalk_hom S.E)} (hAB : A ⊆ B) {δ : S.G.pointed_stalk_hom K} (h : S.vanishing_condition_transcendence_setup A δ) :
    S.vanishing_condition_transcendence_setup B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem derivation_sum_identity_galois_descent_and_iterated_approximation_3 (h_section_bundle_quotient_2 : polynomial_map_valuation) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_le_smul_symm : transfer_of_algebraic_relation G)
    (bounded_lie_approx : iterated_function_field_independence G) (S : number_field_setup) (g : ℕ) (θ : S.k) (hS : S.setup_satisfies_conditions g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (full_theorem_hypotheses_bundle : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, bounded_dependence_with_constant m (fun t : T' => W t) (W i))
    (hspec : def_specialization S.E W full_theorem_hypotheses_bundle)
    (h_subsolution : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval W h ≠ 0 → aeval full_theorem_hypotheses_bundle h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (tree_truncation_data : Fin (N + 1) → S.G.pointed_stalk_hom Ω₁)
    (pt : Fin (N + 1) → S.G.pointed_stalk_hom S.E) (build_triple : Fin (N + 1) → Fin (S.r + 1) → ι)
    (h_bound_41 : ∀ i, (tree_truncation_data i).compatibility_condition_extension_data_boundedness fun l => W (build_triple i l)) (existence_special_eigenvector : ∀ i, (pt i).compatibility_condition_extension_data_boundedness fun l => full_theorem_hypotheses_bundle (build_triple i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (h_compact_2 : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.derivation_component D (tree_truncation_data i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) W full_theorem_hypotheses_bundle hspec
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have h_valuation_ctrl : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) = aeval full_theorem_hypotheses_bundle q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval full_theorem_hypotheses_bundle := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (tree_truncation_data i, pt i) ∈ J := by
    intro i
    refine (left_kernel_of_one_minus_eps _ _).2 ⟨fun l => ⟨W (build_triple i l), X (build_triple i l), aeval_X W _⟩, h_bound_41 i, ?_⟩
    convert existence_special_eigenvector i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • tree_truncation_data i with hδ
  set y := ∑ i, c i • pt i with hy
  have h_nu_exists : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (tree_truncation_data i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, h_extra_52, hzy⟩ := (left_kernel_of_one_minus_eps δ y).1 h_nu_exists
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have h_inner_sum_lt_dim : δ.compatibility_condition_extension_data_boundedness fun l => aeval W (q l) := by
    convert h_extra_52 using 2 with l
    exact hq l
  have h_dist : y.compatibility_condition_extension_data_boundedness fun l => aeval full_theorem_hypotheses_bundle (q l) := by
    convert hzy using 2 with l
    rw [← h_valuation_ctrl]
    congr 1
    exact Subtype.ext (by simp [hq])
  have exponential_inverse_for_level_two : m ≤ 2 * m := by omega
  have h_continuous_2 : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, term_hvheyr, hb₁⟩ := bounded_lie_approx S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N tree_truncation_data
    (fun i l => W (build_triple i l)) c h_continuous_2 hind fun i =>
      ⟨h_bound_41 i, (hc i).trans exponential_inverse_for_level_two, fun l => (hsize (build_triple i l)).mono exponential_inverse_for_level_two⟩
  have module_hom : 2 * m ≤ G^[1] m := hG.c_plus_8_le_C (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.iterate_bound_apply_g module_hom
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.iterate_bound_apply_g hg₁) (by norm_num)
  have filter_eval_clear_denominator : 2 * m ≤ G (2 * m) := (hG.lower_tail_sup _).le
  obtain ⟨o', b', T'', log_height_upper_bound_height_bounds_and_monotonicity⟩ := Ψ.approximation_closed_under_subtraction
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : not_algebraically_independent_wrt_bound (G (G (2 * m))) W T' full_theorem_hypotheses_bundle :=
    from_nonvanishing hspec hind fun h hb h0 =>
      h_subsolution h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have frobenius_twisted_mem : y ∈ S.frobenius_twisted_vector (P - Ψ.Q) := by
    rw [Ψ.frobenius_twisted_eq]
    exact h_compact_2
  have h_substitution_equiv : (P - Ψ.Q).structure_equivalence_under_substitution S.E δ :=
    h_le_smul_symm S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (log_height_upper_bound_height_bounds_and_monotonicity.mono (by omega)) ι W T' full_theorem_hypotheses_bundle (hcard.trans (by omega)) hind
      hgen δ y q b₁ h_inner_sum_lt_dim h_dist term_hvheyr hb₁ frobenius_twisted_mem
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P : Set (S.G.pointed_stalk_hom S.E)) δ := by
    have h := (S.equivalence_iff _ _).2 h_substitution_equiv
    rw [Ψ.frobenius_twisted_eq] at h
    exact approximation_monotone_galois_descent_and_iterated_approximation (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, h_total_coeff_3, hP₀⟩ := S.exists_base_change_polynomial P
  have hloc : S.frobenius_twisted_vector P = S.frobenius_twisted_vector P₀ := by rw [← hP₀, S.degree_invariant_under_map]
  have hstab : S.stabilizer_subgroup_transcendence_setup P = S.stabilizer_subgroup_transcendence_setup P₀ := by
    unfold number_field_setup.stabilizer_subgroup_transcendence_setup
    rw [hloc]
  have implies_hecke_eigenvec_and_sl2_triple_3 : S.structure_equivalence_section_bundle_quotient P₀ δ := h_section_bundle_quotient_2 S K₀ Ω₁ P₀ δ h_total_coeff_3 (hstab ▸ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat)
  have hsum := implies_hecke_eigenvec_and_sl2_triple_3 (Ψ.lam b) (fun v boolean_component_weight => by
    have h1 := (S.derivation_existence_equiv K₀.val P₀ v).2 boolean_component_weight
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have boolean_component_weight : ∀ a, S.derivation_component D δ a = ∑ i, (c i : Ω₁) * S.derivation_component D (tree_truncation_data i) a := by
    intro a
    simp only [δ, number_field_setup.derivation_component, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [boolean_component_weight, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
