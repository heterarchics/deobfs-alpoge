module
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace galois_valuation_approximation_2

private theorem ramification_preserved_under_algebra_map {E L τ : Type} [CommRing E] [CommRing L] [Algebra E L] {m : ℕ} {e : E}
    (h : bounded_algebraic_dependence m fun _ : Unit => e) (y : τ → L) : bounded_dependence_with_constant m y (algebraMap E L e) := by
  obtain ⟨μ, hμ, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap E L e) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap E L ∘ fun _ => e := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem algebraic_element_is_ramified {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (hRS : polynomial_root_preservation G) {S : number_field_setup} {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) {s : S.G.pointed_stalk_hom S.E} {Y_sum_component : Fin (S.r + 1) → S.E}
    (hs : s.compatibility_condition_extension_data_boundedness Y_sum_component) (unique_derivation_implies_homogeneous_irreducibility : ∀ l, bounded_algebraic_dependence (G^[4] g) fun _ : Unit => Y_sum_component l) {orthogonal_pair_l : Fin (S.r + 1)}
    {x : Fin (S.r + 1) → Ω} (hx : (P - S.const Ω s).compatibility_condition_extension_data_boundedness x) (hxo : x orthogonal_pair_l = 1)
    (R : Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (hR : poly_of_mv_poly_bounded_bounded_model_framework (G^[2] g) R)
    (r_nonneg : aeval x R.leadingCoeff ≠ 0) {z : Ω} (hz : R.eval₂ (aeval x).toRingHom z = 0)
    (hzC : IsAlgebraic (gen fun i => algebraMap C Ω (Γ.u i)) z) :
    bounded_dependence_with_constant (G^[19] g) (fun i => algebraMap C Ω (Γ.u i)) z := by
  classical
  have log_height_rational_bound : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  set u' : Fin Γ.a → Ω := fun i => algebraMap C Ω (Γ.u i)
  set v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim u' fun t : Γ.T => ξ t with hv'
  have boolean_component_weight : AlgebraicIndependent ℚ v := Γ.basis.1
  have hcard := Γ.card
  have hTcard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.lift_iterate_monotone hij le_rfl
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_self i g
  have h_witness := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hs
  obtain ⟨-, w, -, hw, hws⟩ := S.difference_approximation_leq log_height_rational_bound (hg 4) hS boolean_component_weight Γ.map_4 h_witness
    (fun l => (Γ.size l).mono (hg 4)) fun l => by
      simpa using ramification_preserved_under_algebra_map (L := Ω) (unique_derivation_implies_homogeneous_irreducibility l) v
  obtain ⟨c, hc, hxw⟩ := hw.kernel_eq_image_pi_smul hx
  have hw0 : w orthogonal_pair_l ≠ 0 := by
    intro h0
    have := congrFun hxw orthogonal_pair_l
    simp [h0, hxo] at this
  have hxl : ∀ l, x l = w l / w orthogonal_pair_l := by
    intro l
    have h1 := congrFun hxw l
    have h2 := congrFun hxw orthogonal_pair_l
    simp only [Pi.smul_apply, smul_eq_mul, hxo] at h1 h2
    rw [h1, eq_div_iff hw0]
    linear_combination (-(w l)) * h2
  have nat_cast_mul_eq : 1 ≤ G^[5] g := (by omega : 1 ≤ g).trans (hg 5)
  have hxs : ∀ l, bounded_dependence_with_constant (G^[6] g) v (x l) := by
    intro l
    have := number_field_setup.ratio_of_growing_elements log_height_rational_bound boolean_component_weight w hws (a := X l) (b := X orthogonal_pair_l) ((poly_variable_degree_bound l).mono nat_cast_mul_eq)
      ((poly_variable_degree_bound orthogonal_pair_l).mono nat_cast_mul_eq) (by simpa using hw0)
    rw [hxl l, show G^[6] g = G (G^[5] g) from Function.iterate_succ_apply' G 5 g]
    simpa using this
  have hcoeff : ∀ k, bounded_dependence_with_constant (G^[7] g) v (aeval x (R.coeff k)) := by
    intro k
    have := number_field_setup.ratio_of_growing_elements log_height_rational_bound boolean_component_weight x hxs ((hR.2 k).mono (hmono 2 6 (by norm_num))) (one_is_approximable_at_every_degree _)
      (by simp)
    rw [show G^[7] g = G (G^[6] g) from Function.iterate_succ_apply' G 6 g]
    simpa using this
  let E : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := boolean_component_weight }
  have h_card_embeddings : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[7] g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := hg 7
    omega
  have h_r_ne_zero_2 : R.map (aeval x).toRingHom ≠ 0 := by
    intro h0
    apply r_nonneg
    have := congrArg (fun p => Polynomial.coeff p R.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hzs : bounded_dependence_with_constant (G^[8] g) v z := by
    have := hRS E (G^[7] g) (R.map (aeval x).toRingHom) z h_card_embeddings h_r_ne_zero_2
      ((Polynomial.natDegree_map_le).trans (hR.1.trans (hmono 2 7 (by norm_num))))
      (fun i => by simpa [Polynomial.coeff_map] using hcoeff i) (by rw [Polynomial.eval_map]; exact hz)
    rwa [show G^[8] g = G (G^[7] g) from Function.iterate_succ_apply' G 7 g]
  have hui : ∀ i, bounded_dependence_with_constant (G^[8] g) v (u' i) := by
    intro i
    refine ⟨X none - X (some (Sum.inl i)), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp [hv']⟩
    have h2 : 2 ≤ G^[8] g := by
      rw [Function.iterate_succ_apply']
      exact ((by omega : 2 ≤ G^[7] g + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 _)
    exact ((poly_variable_degree_bound _).sub_2 (poly_variable_degree_bound _)).mono h2
  have not_indep_x := hT.1.2.2.1 E (G^[8] g) (Option (Fin Γ.a)) (fun o => o.elim z u')
    ⟨(h_card_embeddings.trans (hmono 7 8 (by norm_num))), by
      rw [Fintype.card_option, Fintype.card_fin]
      have := hg 8
      omega, fun o => by
      rcases o with _ | i
      · exact hzs
      · exact hui i⟩
    (fun hind => (AlgebraicIndependent.option_iff.1 hind).2
      (IntermediateField.isAlgebraic_adjoin_iff.1 hzC))
  exact bounded_algebraic_dependence.mono ((show G (G^[8] g) = G^[9] g from (Function.iterate_succ_apply' G 8 g).symm) ▸
    hmono 9 19 (by norm_num)) not_indep_x

end galois_valuation_approximation_2

end valuation_height_bounds_4.derivation_height_main
