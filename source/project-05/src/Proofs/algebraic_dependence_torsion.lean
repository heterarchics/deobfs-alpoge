module
public import Proofs.derivation_height_nonvanishing
public import Proofs.algebraic_torsion_lifting
public import Proofs.algebraic_independence_approx
public import Proofs.transcendence_basis_extension
public import Proofs.bounded_dependence_predicates
public import Proofs.poly_coefficient_encoding

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding gluing_data_structure_derivation_height_main

namespace transitive_implication

private theorem approx_bound_unit_implies {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : bounded_algebraic_dependence e fun _ : Unit => x) : bounded_dependence_with_constant e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem algebraic_indep_char_zero_converse {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : bounded_dependence_with_constant e y x) (halg : IsAlgebraic ℚ x)
        :
    bounded_algebraic_dependence e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := derivations_and_power_series_independence.algebraic_independence_bounding.bounded_dependence_predicates.algebraic_element_from_independent hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem is_algebraic_in_extension (S : number_field_setup) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem algebraic_dependence_from_torsion {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (bound_result_2 : algebraic_independence_and_fast_growing_iterates
    G G')
    (bounded_lie_approx : iterated_function_field_independence G) (h_le_smul_symm : transfer_of_algebraic_relation G) (S : number_field_setup) {g : ℕ} {θ : S.k} (hA : S.good_element_transcendence_setup g θ)
        {n : ℕ}
    {u : S.G.pointed_stalk_hom S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (norm_sq_eq_2 : n • u = 0)
    (huy : u.compatibility_condition_extension_data_boundedness y) (hyb : y b = 1) (l : Fin (S.r + 1)) : bounded_algebraic_dependence (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have place_log_norm_eq : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.base_point_condition b y := ⟨hA.2.1 b, hyb, fun i => huy.system_aeval_vanishing S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, subgroup_index_finite, hξ, -, hbasis, hsize, hspec, h_subsolution⟩ :=
    schur_vanishing_and_height_bounds.transcendence_basis_extension_schur_vanishing_and_height_bounds hG bound_result_2 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.setup_satisfies_conditions m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.alg_indep_over_E_iff_Q _).1 hbasis.1
  have m_le_gm : m ≤ G m := (hG.lower_tail_sup m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.pointed_stalk_hom Ω, P.compatibility_condition_extension_data_boundedness ξ :=
    pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have finrank_eq_card_x : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (place_log_norm_eq.trans hgm)
  obtain ⟨o₁, z, -, h_z_bound, hzs⟩ := bounded_lie_approx S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using finrank_eq_card_x)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at h_z_bound
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.difference_approximation hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := unit_vector_lifting S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have h_intro_var_32 : S.good_tuple_condition_transcendence_setup (G m) (0 : S.G.pointed_stalk_hom Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => approx_bound_unit_implies _ ?_⟩
    refine algebraic_indep_char_zero_converse hy (hcs l) ?_
    rw [← he l]
    exact is_algebraic_in_extension S (e l)
  have scaled_lambda_le_2 : G (G m) ≤ G^[50] m := hG.lift_iterate_monotone (i := 2) (by norm_num) le_rfl
  have hgen : not_algebraically_independent_wrt_bound (G (G m)) ξ T y := by
    refine from_nonvanishing hspec hbasis.1 fun H hH kernel_nonzero => ?_
    have h := h_subsolution (rename some H) ((hH.rename _).mono scaled_lambda_le_2) (by rw [aeval_rename]; exact kernel_nonzero)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := scalar_multiple_representation_lift S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.frobenius_twisted_vector (0 : S.G.pointed_stalk_hom Ω) := by rw [norm_sq_eq_2]; exact zero_in_image S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := h_le_smul_symm S (G m) Ω Ω (0 : S.G.pointed_stalk_hom Ω) o₂ c ∅ (by omega) h_intro_var_32 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' h_z_bound hzs hloc
  have h_remaining_assumption : n • P = 0 := triviality_from_base_field S h0
  have halg := algebraic_element_from_torsion S hP hξ hn h_remaining_assumption l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have specialization_transfer_preservation_polynomial_evaluation_and_n : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    algebraic_indep_char_zero_converse hy (hsize l) (by rw [← ht]; exact is_algebraic_in_extension S t)
  refine ⟨p, hp, hpb.mono ((hG.le_iterate_self 50 m).trans subgroup_index_finite), ?_⟩
  rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end transitive_implication

open transitive_implication in
theorem module_main_2 : transitive_implication := by
  intro G G' G'' left_kernel_of_one_minus_eps hJ' hT bound_result_2 bounded_lie_approx h_le_smul_symm S g θ hA
  have hG' : good_function_structure_probabilistic_independence_bounds G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := existence_small_set hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.thousand_le_double_iterate g).trans (hG'.lift_iterate_monotone (by norm_num) le_rfl))
    exact (hG'.iterate_le_bounded_iterate h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.lift_iterate_monotone (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng norm_sq_eq_2 huy hyb l
  exact (hV _).2 (algebraic_dependence_from_torsion left_kernel_of_one_minus_eps.1 hT bound_result_2 bounded_lie_approx h_le_smul_symm S hA hn hng norm_sq_eq_2 huy hyb l)

end valuation_height_bounds_4.derivation_height_main
