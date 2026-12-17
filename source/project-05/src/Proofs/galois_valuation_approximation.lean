module
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace galois_valuation_approximation_2
theorem root_of_polynomial_in_valuation_subring {L : Type} [Field L] (O : ValuationSubring L) (p : Polynomial L)
    (hp : ∀ k, p.coeff k ∈ O) (hl : p.leadingCoeff⁻¹ ∈ O) (h0 : p.leadingCoeff ≠ 0) {z : L} (hz : p.eval z = 0) : z ∈ O := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial O, q.map (algebraMap O L) = p :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  have hqz : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
    exact hz
  have hint := isIntegral_leadingCoeff_smul q z hqz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hlc : (q.leadingCoeff : L) = p.leadingCoeff := by
    rw [← hq, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  have hzeq : z = p.leadingCoeff⁻¹ * (w : L) := by
    have : (w : L) = q.leadingCoeff • z := hw
    rw [this, Algebra.smul_def]
    change z = p.leadingCoeff⁻¹ * ((q.leadingCoeff : L) * z)
    rw [hlc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [hzeq]
  exact O.mul_mem _ _ hl w.2

theorem ring_hom_commutes_with_aeval_derivation_aeval_identities {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem galois_invariance_of {S : number_field_setup} (τ : S.E ≃ₐ[S.k] S.E) {m : ℕ} {e : S.E}
    (h : bounded_algebraic_dependence m fun _ : Unit => e) : bounded_algebraic_dependence m fun _ : Unit => τ e := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := ring_hom_commutes_with_aeval_derivation_aeval_identities (τ : S.E →+* S.E) (fun _ : Unit => e) H
  rw [hz, map_zero] at h1
  exact h1.symm

private theorem homogeneous_poly_root_bound {E : Type} [Field E] [CharZero E] {m : ℕ} {H : MvPolynomial Unit ℤ}
    (hH : H ≠ 0) (hb : bounded_height_number_field_structure m H) :
    ∃ Z : Finset E, Z.card ≤ m ∧ ∀ e : E, aeval (fun _ : Unit => e) H = 0 → e ∈ Z := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ e : E, aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
    intro e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm
  have hp0 : p ≠ 0 := fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h))
  have total_coeff_degree : p.natDegree ≤ m := by
    have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
      rw [hp]
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
          MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
        MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
    rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  set q := p.map (Int.castRingHom E)
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom E).injective_int).2 hp0
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans
    (Polynomial.natDegree_map_le.trans total_coeff_degree)), fun e he => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots zero_character_bounded_denominator, Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq,
    ← Polynomial.aeval_def, ← homogeneous_form_eval_diophantine_approximation_main_2]
  exact he

theorem bounded_solution_set_for_system {S : number_field_setup} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) {s : S.G.pointed_stalk_hom S.E} {Y_sum_component : Fin (S.r + 1) → S.E} (hs : s.compatibility_condition_extension_data_boundedness Y_sum_component)
    {m : ℕ} (unique_derivation_implies_homogeneous_irreducibility : ∀ l, bounded_algebraic_dependence m fun _ : Unit => Y_sum_component l) (orthogonal_pair_l : Fin (S.r + 1))
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) {d : ℕ} (hd : ∀ l, (R l).natDegree ≤ d)
    (pred_trace : ∀ τ : S.E ≃ₐ[S.k] S.E, ∃ x, (P - S.const Ω (S.base_tag_true τ s)).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧
      ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ U : Finset (Fin (S.r + 1) → Ω), U.card ≤ m ^ (S.r + 1) * d ^ (S.r + 1) ∧
      ∀ (τ : S.E ≃ₐ[S.k] S.E) (y : Fin (S.r + 1) → Ω),
        (∀ x, (P - S.const Ω (S.base_tag_true τ s)).compatibility_condition_extension_data_boundedness x → x orthogonal_pair_l = 1 → ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) →
        y ∈ U := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose H h_alg_indep_apply h_second_component_16 h_coeff_degree_3 using unique_derivation_implies_homogeneous_irreducibility
  choose definable_by_bounded_degree_polynomials hZc digit_weighted_surjective using fun l => homogeneous_poly_root_bound (E := S.E) (h_alg_indep_apply l) (h_second_component_16 l)
  choose x hx hxo hxl using pred_trace
  let Y : (Fin (S.r + 1) → S.E) → Finset (Fin (S.r + 1) → Ω) := fun z =>
    if h : ∃ τ : S.E ≃ₐ[S.k] S.E, (fun l => τ (Y_sum_component l)) = z then
      Fintype.piFinset fun l => ((R l).map (aeval (x (Classical.choose h))).toRingHom).roots.toFinset
    else ∅
  refine ⟨(Fintype.piFinset definable_by_bounded_degree_polynomials).biUnion Y, Finset.card_biUnion_le.trans ?_, fun τ y bounded_integral_power_and_root => ?_⟩
  · have hY : ∀ z, (Y z).card ≤ d ^ (S.r + 1) := fun z => by
      simp only [Y]
      split_ifs with h
      · rw [Fintype.card_piFinset]
        calc ∏ l, _ ≤ ∏ _l : Fin (S.r + 1), d := Finset.prod_le_prod' fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans (hd l)))
          _ = d ^ (S.r + 1) := by simp
      · simp
    have morphism_evaluation_at_points : (Fintype.piFinset definable_by_bounded_degree_polynomials).card ≤ m ^ (S.r + 1) := by
      rw [Fintype.card_piFinset]
      calc ∏ l, (definable_by_bounded_degree_polynomials l).card ≤ ∏ _l : Fin (S.r + 1), m := Finset.prod_le_prod' fun l _ => hZc l
        _ = m ^ (S.r + 1) := by simp
    calc ∑ z ∈ Fintype.piFinset definable_by_bounded_degree_polynomials, (Y z).card ≤ ∑ _z ∈ Fintype.piFinset definable_by_bounded_degree_polynomials, d ^ (S.r + 1) :=
          Finset.sum_le_sum fun z _ => hY z
      _ = (Fintype.piFinset definable_by_bounded_degree_polynomials).card * d ^ (S.r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ (S.r + 1) * d ^ (S.r + 1) := Nat.mul_le_mul_right _ morphism_evaluation_at_points
  · have hz : (fun l => τ (Y_sum_component l)) ∈ Fintype.piFinset definable_by_bounded_degree_polynomials := Fintype.mem_piFinset.2 fun l => digit_weighted_surjective l _ (by
      have h1 := ring_hom_commutes_with_aeval_derivation_aeval_identities (τ : S.E →+* S.E) (fun _ : Unit => Y_sum_component l) (H l)
      rw [h_coeff_degree_3 l, map_zero] at h1
      exact h1.symm)
    refine Finset.mem_biUnion.2 ⟨_, hz, ?_⟩
    have h : ∃ τ' : S.E ≃ₐ[S.k] S.E, (fun l => τ' (Y_sum_component l)) = fun l => τ (Y_sum_component l) := ⟨τ, rfl⟩
    simp only [Y, dif_pos h]
    have hτ' : S.base_tag_true (Classical.choose h) s = S.base_tag_true τ s := by
      have h1 : (S.base_tag_true (Classical.choose h) s).compatibility_condition_extension_data_boundedness fun l => (Classical.choose h) (Y_sum_component l) :=
        S.G.base_change_map_ideal_hom_spec S.homogeneous _ hs
      rw [Classical.choose_spec h] at h1
      exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hs)
    rw [Fintype.mem_piFinset]
    intro l
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (x (Classical.choose h))).toRingHom
      (hxl (Classical.choose h) l)
    have kernel_nonzero : (R l).map (aeval (x (Classical.choose h))).toRingHom ≠ 0 := fun h0 =>
      hxl (Classical.choose h) l (by rw [h0, Polynomial.leadingCoeff_zero] at hlm; exact hlm.symm)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot, Polynomial.eval_map]
    have hx' := hx (Classical.choose h)
    rw [hτ'] at hx'
    exact bounded_integral_power_and_root _ hx' (hxo _) l

theorem iterated_growth_inequality_galois_valuation_approximation_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g r : ℕ} (hr : r + 1 ≤ g) :
    (G^[4] g) ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G^[20] g := by
  set M := G^[4] g with matrix_def_proof
  have h_vec_mul_zero_2 : g ≤ M := hG.le_iterate_self 4 g
  have h2 : G^[2] g ≤ M := hG.lift_iterate_monotone (by norm_num) le_rfl
  have hM : M ^ (r + 1) ≤ G M :=
    ((Nat.pow_le_pow_left (by omega : M ≤ M + 2) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 M)
  have h5 : G M = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  calc M ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G M * G M := Nat.mul_le_mul hM ((Nat.pow_le_pow_left h2 _).trans hM)
    _ ≤ (G M + 2) ^ 2 := by nlinarith
    _ ≤ (G M + 2) ^ (G M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G M) := hG.2 _
    _ = G^[6] g := by rw [h5, ← Function.iterate_succ_apply' G 5 g]
    _ ≤ G^[20] g := hG.lift_iterate_monotone (by norm_num) le_rfl

end galois_valuation_approximation_2

end valuation_height_bounds_4.derivation_height_main
