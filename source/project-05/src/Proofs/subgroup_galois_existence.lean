module
public import Proofs.derivation_height_nonvanishing
public import Proofs.root_approx_coefficients
public import Proofs.galois_valuation_approximation_3
public import Proofs.homogeneous_vanishing_relations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem add_subgroup_closed_under_finset_sum {S : number_field_setup} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.pointed_stalk_hom M)
    {a₀ : S.G.pointed_stalk_hom M} (h₀ : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) a₀)
    (hf : ∀ i ∈ s, S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (f i)) :
    S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (0 : S.G.pointed_stalk_hom M) := by
    simpa using galois_valuation_approximation_2.homogeneous_vanishing_group_elements.relation_sub_closed S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using galois_valuation_approximation_2.homogeneous_vanishing_group_elements.relation_sub_closed S H ha
    (galois_valuation_approximation_2.homogeneous_vanishing_group_elements.relation_sub_closed S H h0 hb)

theorem main_existence_theorem {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (h_holomorphic_inv : polynomial_root_transfer_derivation_height_main G) (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.pointed_stalk_hom K₀} {orthogonal_pair_l : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (morphism_evaluation_at_points : S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀) (h_mem_z : S.frobenius_twisted_vector Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.pointed_stalk_hom L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.good_tuple_condition_transcendence_setup g δ o b T) {H : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (hH : S.frobenius_twisted_vector δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.pointed_stalk_hom Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.pointed_stalk_hom S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.base_point_condition o' y ∧ Ψ.compatibility_condition_extension_data_boundedness y ∧ ∀ l, bounded_dependence_with_constant (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have place_log_norm_eq : S.r + 1 ≤ g := hD.2.2.2.1
  have h_intro_var_38 : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  have h_valuation_norm : size_bound_class.polynomial_restriction_existence G := hT.1.2.2.2.2.2.2.2.2.1
  set mapped_hom := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with h_x_def
  have hx : mapped_hom.compatibility_condition_extension_data_boundedness x := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) morphism_evaluation_at_points.2.1
  have hxo : x orthogonal_pair_l = 1 := by simp [h_x_def, morphism_evaluation_at_points.1.2.1]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (galois_valuation_approximation_2.ring_hom_commutes_with_aeval_derivation_aeval_identities (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, group_action_jet_smoothness⟩ := h_holomorphic_inv S g θ hS K₀ Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points h_mem_z L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨bounded_integral_power_and_root, hex⟩ := group_action_jet_smoothness Ω mapped_hom x hx hxo
  have h_map_ne_bot : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.pointed_stalk_hom Ω) :=
    {η | κ.structure_equivalence_under_substitution S.E η ∧ δ.structure_equivalence_under_substitution S.E (mapped_hom - η) ∧ ∃ y, η.compatibility_condition_extension_data_boundedness y ∧ y orthogonal_pair_l = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.compatibility_condition_extension_data_boundedness y → y orthogonal_pair_l = 1 → y ∈ U := by
    rintro η ⟨hκη, h_shifted_bound, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h_map_ne_bot l), Polynomial.IsRoot, Polynomial.eval_map]
    exact bounded_integral_power_and_root η y hκη h_shifted_bound hy hyo l
  have co_intertwining : ∀ η ∈ A, ∃ y, η.compatibility_condition_extension_data_boundedness y ∧ y orthogonal_pair_l = 1 := fun η hη => hη.2.2
  choose! cayley_transform_cayley_transform_exponential h_smul_eq_2 h_cayley using co_intertwining
  have hmaps : Set.MapsTo cayley_transform_cayley_transform_exponential A U := fun η hη => hyU η hη _ (h_smul_eq_2 η hη) (h_cayley η hη)
  have hinj : Set.InjOn cayley_transform_cayley_transform_exponential A := fun η hη η' eta_bound e =>
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (h_smul_eq_2 η hη) (e ▸ h_smul_eq_2 η' eta_bound)
  have h_good_sequence : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := h_good_sequence.toFinset
  set Ψ := ∑ η ∈ Af, η
  have h_card_eq_2 : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A h_good_sequence).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn cayley_transform_cayley_transform_exponential hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have house_pow_le_pow_house : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.lower_tail_sup g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.lift_iterate_monotone (by norm_num) le_rfl
  obtain ⟨h_complexity_nn, y₀, h_nonneg_expression, h_delta_nonneg, hy0, y_ne_zero⟩ := hex inferInstance hlc
  have h_nonneg_17 : h_complexity_nn ∈ Af := h_good_sequence.mem_toFinset.2 ⟨h_nonneg_expression, h_delta_nonneg, y₀, hy0, y_ne_zero⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨h_complexity_nn, h_nonneg_17⟩
  have closure_tower_base : ∀ η ∈ Af, S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (mapped_hom - η) := fun η hη => by
    have h1 := (S.equivalence_iff δ (mapped_hom - η)).2 (h_good_sequence.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (Af.card • mapped_hom - Ψ) := by
    have e : Af.card • mapped_hom - Ψ = ∑ η ∈ Af, (mapped_hom - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact add_subgroup_closed_under_finset_sum Af _ (closure_tower_base h_complexity_nn h_nonneg_17) closure_tower_base
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.pointed_stalk_hom S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) mapped_hom = mapped_hom + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs map_homogeneous_eq
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.pointed_stalk_hom Ω, P.structure_equivalence_under_substitution S.E (S.G.map S.homogeneous φ P) := fun P =>
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.eq_of_alg_hom_image (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P) (S.G.base_change_map_ideal_hom_spec S.homogeneous φ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, h_shifted_bound, y, hy, hyo⟩ := h_good_sequence.mem_toFinset.1 hη
      rw [h_good_sequence.mem_toFinset]
      have obtain_result_7 : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (S.G.map S.homogeneous φ (mapped_hom - η)) := by
        have h1 := (S.equivalence_iff δ _).2 (h_shifted_bound.trans (hspec (mapped_hom - η)))
        rwa [hH] at h1
      have h_final_bound := divisibility_closure_condition.add_const_preserves_relation S H obtain_result_7 (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (mapped_hom - η) + S.const Ω (-s) = mapped_hom - S.G.map S.homogeneous φ η := by
        rw [map_sub, map_homogeneous_eq, map_neg]
        abel
      rw [e] at h_final_bound
      refine ⟨hκη.trans (hspec η), (S.equivalence_iff δ _).1 (by rw [hH]; exact h_final_bound),
        fun l => φ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous φ hy, by simp [hyo]⟩
    have h_zero_locus_prop : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.exp_map_injective S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.exp_map_injective S.homogeneous φ e).symm
      _ = Ψ := by rw [h_zero_locus_prop]
  set imag_part : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ imag_part := by
    have h1 : AlgebraicIndependent S.E imag_part :=
      morphism_evaluation_at_points.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (number_field_setup.alg_indep_over_E_iff_Q S imag_part).1 h1
  let lie_algebra_map_structure : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := T₀, y := imag_part, indep := hind }
  have hxs : ∀ l, bounded_dependence_with_constant g imag_part (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := morphism_evaluation_at_points.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) imag_part) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) imag_part) P = 0
    rw [e]
    exact (galois_valuation_approximation_2.ring_hom_commutes_with_aeval_derivation_aeval_identities (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : bounded_height_number_field_structure (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (bounded_poly_closure_properties_holds (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have h_deg : ∀ l i, bounded_dependence_with_constant (G (G g)) imag_part (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (h_intro_var_38 lie_algebra_map_structure (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.lower_tail_sup g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have bounded_dep_cayley : ∀ η ∈ Af, ∀ l, bounded_dependence_with_constant (G^[4] g) imag_part (cayley_transform_cayley_transform_exponential η l) := fun η hη l => by
    have eta_bound := h_good_sequence.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (cayley_transform_cayley_transform_exponential η l) = 0 := by
      rw [Polynomial.eval_map]
      exact bounded_integral_power_and_root η _ eta_bound.1 eta_bound.2.1 (h_smul_eq_2 η eta_bound) (h_cayley η eta_bound) l
    have total_coeff_degree : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.lower_tail_sup (G g)).le)
    have h1 := algebraic_element_is_ramified h_valuation_norm lie_algebra_map_structure (h_map_ne_bot l) total_coeff_degree (h_deg l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have alg_dep_matroid_closure : S.setup_satisfies_conditions (G^[4] g) θ := hS.mono (hG.le_iterate_self 4 g)
  obtain ⟨o', z, hz, relation_val_eq, hzs⟩ := number_field_setup.finite_sum_approximation_pos S h_intro_var_38 hG alg_dep_matroid_closure hind hn
    (fun i => (Af.equivFin.symm i : S.G.pointed_stalk_hom Ω)) (fun i => cayley_transform_cayley_transform_exponential (Af.equivFin.symm i))
    (fun i => h_smul_eq_2 _ (h_good_sequence.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => bounded_dep_cayley _ (Af.equivFin.symm i).2 l)
  have weighted_sum_eq_2 : ∑ i, (Af.equivFin.symm i : S.G.pointed_stalk_hom Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.pointed_stalk_hom Ω))]
    exact Finset.sum_coe_sort Af id
  rw [weighted_sum_eq_2] at relation_val_eq
  refine ⟨Af.card, Ψ, o', z, hn, h_card_eq_2.trans house_pow_le_pow_house, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hinv, hz, relation_val_eq, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.lift_iterate_monotone (by omega) le_rfl

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
