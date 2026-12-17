import Mathlib
import Proofs.affine_map_compatibility
import Proofs.valuation_transcendence_bounds
import Proofs.namespace_membership
import Proofs.adic_valuation_bounds
import Proofs.valuation_degree_torsion
import Proofs.shifted_sum_polynomial_factor
import Proofs.weierstrass_p_valuation
import Proofs.derivation_compat

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.valuation_transcendence_bounds

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section filtered_ring_structure_witt_verschiebung_filtration

theorem aeval_natDegree_le_totalDegree_valuation_transcendence_bounds (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem aeval_nonzero_transcendental (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have eval_rename_sum_inr_eq_aeval_map : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [eval_rename_sum_inr_eq_aeval_map, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem adjoinSimple_gen_transcendental {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem integral_degree_bound_valuation_transcendence_bounds {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (fatou_component : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have h_alg_indep_apply : H ≠ 0 := aeval_nonzero_transcendental G hG _ (adjoinSimple_gen_transcendental hl)
  have aeval_vanishes : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← fatou_component, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, h_alg_indep_apply, aeval_vanishes⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ aeval_vanishes) h_alg_indep_apply).trans (aeval_natDegree_le_totalDegree_valuation_transcendence_bounds G _)

end filtered_ring_structure_witt_verschiebung_filtration

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem valuation_algebraMap_eq_one_valuation_transcendence_bounds (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem valuation_torsion_point_bound (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (h_last_bound_2 : l ≠ 0)
    (l_ne_one : l ≠ 1) (T : (augmented_label l).toAffine.Point) (n : ℕ) (hn : 0 < n) (norm_eq_self : n • T = 0) (hT : T ≠ 0) :
    V.valuation (X_sub_C_ne_zero_2 T) ≤ max 1 (V.valuation l) := by
  have h := elliptic_torsion_conjecture.C.main_result_16 E V.ValueGroup V.valuation l h_last_bound_2 l_ne_one T n hn norm_eq_self hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := valuation_algebraMap_eq_one_valuation_transcendence_bounds V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem membership_valuation_transcendence_bounds (V : ValuationSubring E) {l : E} (h_l_in_v : l ∈ V) (T : (augmented_label l).toAffine.Point)
    (hx : X_sub_C_ne_zero_2 T ∈ V) : elliptic_torsion_conjecture.V.point_y_coordinate T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) h_l_in_v))
        (pow_mem hxV 2))) (mul_mem h_l_in_v hxV)
    have fatou_component := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at fatou_component
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 fatou_component)

end Int

section Main

theorem finite_map_addSubgroup {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem congruence_valuation_transcendence_bounds {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 q_times_H1_times_exp_le_H1_pi : Ω} (h : l1 = q_times_H1_times_exp_le_H1_pi)
    (h_last_bound_2 : q_times_H1_times_exp_le_H1_pi ≠ 0) (l_ne_one : q_times_H1_times_exp_le_H1_pi ≠ 1) (C1 c1_subgroup : AddSubgroup (augmented_label l1).toAffine.Point) [Finite C1]
    (height_zero_one_bound : c1_subgroup ≤ C1) (iterated_tower_bounds : (augmented_label q_times_H1_times_exp_le_H1_pi).toAffine.Point) [Finite (AddSubgroup.zmultiples iterated_tower_bounds)]
    (x_point : AddSubgroup (augmented_label q_times_H1_times_exp_le_H1_pi).toAffine.Point) (h_height_bound_14 : x_point ≤ AddSubgroup.zmultiples iterated_tower_bounds)
    (add_order_eq_n : to_fin_conversion l1 C1 = to_fin_conversion q_times_H1_times_exp_le_H1_pi (AddSubgroup.zmultiples iterated_tower_bounds))
    (h_tuple_eq_3 : tuple_l_a_P_Q_R l1 C1 = tuple_l_a_P_Q_R q_times_H1_times_exp_le_H1_pi (AddSubgroup.zmultiples iterated_tower_bounds))
    (hc : Nat.card c1_subgroup = Nat.card x_point) :
    product_linear_factors_elliptic_torsion_conjecture l1 C1 = product_linear_factors_elliptic_torsion_conjecture q_times_H1_times_exp_le_H1_pi (AddSubgroup.zmultiples iterated_tower_bounds) ∧ product_linear_factors_elliptic_torsion_conjecture l1 c1_subgroup = product_linear_factors_elliptic_torsion_conjecture q_times_H1_times_exp_le_H1_pi x_point := by
  subst h
  have hC := elliptic_torsion_conjecture.V.subgroup_uniqueness_from_invariants Ω l1 h_last_bound_2 l_ne_one C1 (AddSubgroup.zmultiples iterated_tower_bounds) add_order_eq_n h_tuple_eq_3
  subst hC
  exact ⟨rfl, by rw [subgroup_eq_of_same_card_zmultiples iterated_tower_bounds c1_subgroup x_point height_zero_one_bound h_height_bound_14 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem two_smul_zero {l : E} (h_last_bound_2 : l ≠ 0) : 2 • origin_point l h_last_bound_2 = 0 := by
  have hneg : -origin_point l h_last_bound_2 = origin_point l h_last_bound_2 := by
    rw [origin_point, Point.neg_some]
    congr 1
    simp [negY, augmented_label]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem order_degree_bound {l : E} (hl : Transcendental F l) (T : (augmented_label l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (valuation_bound_submodule_2 : 0 < N) (valuation_subring_integral_2 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, X_sub_C_ne_zero_2 T, elliptic_torsion_conjecture.V.point_y_coordinate T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, tuple_l_a_P_Q_R l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have h_last_bound_2 := transcendental_implies_nonzero_valuation_transcendence_bounds hl
  have l_ne_one := transcendental_implies_ne_one hl
  set C := AddSubgroup.zmultiples T with h_c_def_3
  have h_meet_step : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, valuation_bound_submodule_2, h_meet_step⟩).finite_zmultiples
  have base_change_eq : to_fin_conversion l C = N := by rw [to_fin_conversion, Nat.card_zmultiples, hN]
  obtain ⟨G2, term_tkluxt, modular_difference_expression_derivative, global_presentation_existence_conjecture_trivial⟩ := hG 2 (by decide)
  obtain ⟨valuation_power_algebraic, field_descent_to_valuation, h_poly_expr, h_projection_2⟩ := hG 3 (by decide)
  obtain ⟨form_preservation_diophantine, h_implication_2, term_vfrcxt, h_four_le_v⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := integral_degree_bound_valuation_transcendence_bounds hl G2 term_tkluxt _ global_presentation_existence_conjecture_trivial
  obtain ⟨-, degree_bound_result⟩ := integral_degree_bound_valuation_transcendence_bounds hl valuation_power_algebraic field_descent_to_valuation _ h_projection_2
  obtain ⟨-, h_transcendence⟩ := integral_degree_bound_valuation_transcendence_bounds hl form_preservation_diophantine h_implication_2 _ h_four_le_v
  set normalized_ratio_power : IntermediateField F⟮l⟯ E := F⟮l⟯⟮tuple_l_a_P_Q_R l C 2⟯ ⊔ F⟮l⟯⟮tuple_l_a_P_Q_R l C 3⟯ ⊔ F⟮l⟯⟮tuple_l_a_P_Q_R l C 4⟯ with h_normalized_ratio
  have hδ : Module.finrank F⟮l⟯ normalized_ratio_power ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans modular_difference_expression_derivative) (degree_bound_result.trans h_poly_expr)) (h_transcendence.trans term_vfrcxt)
      _ = M ^ 3 := by ring
  have h_mem_normalized_ratio_power : l ∈ normalized_ratio_power := by
    have := normalized_ratio_power.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have h_tuple_in_ratio : ∀ i, tuple_l_a_P_Q_R l C i ∈ normalized_ratio_power := by
    intro i
    fin_cases i
    · simpa [tuple_l_a_P_Q_R] using h_mem_normalized_ratio_power
    · simp only [tuple_l_a_P_Q_R, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) h_mem_normalized_ratio_power) (sub_mem h_mem_normalized_ratio_power (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮tuple_l_a_P_Q_R l C 2⟯ ≤ normalized_ratio_power) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮tuple_l_a_P_Q_R l C 3⟯ ≤ normalized_ratio_power) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮tuple_l_a_P_Q_R l C 4⟯ ≤ normalized_ratio_power) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → X_sub_C_ne_zero_2 T ∈ V := by
    intro V hF h_l_in_v
    have h := valuation_torsion_point_bound V hF h_last_bound_2 l_ne_one T N valuation_bound_submodule_2 h_meet_step valuation_subring_integral_2
    rw [max_eq_left ((V.valuation_le_one_iff l).2 h_l_in_v)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (X_sub_C_ne_zero_2 T) := (integral_criterion_via_valuation_subrings_valuation_transcendence_bounds hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (elliptic_torsion_conjecture.V.point_y_coordinate T) :=
    (integral_criterion_via_valuation_subrings_valuation_transcendence_bounds fun V hF h_l_in_v => membership_valuation_transcendence_bounds V h_l_in_v T (hxV V hF h_l_in_v)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({X_sub_C_ne_zero_2 T, elliptic_torsion_conjecture.V.point_y_coordinate T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({X_sub_C_ne_zero_2 T, elliptic_torsion_conjecture.V.point_y_coordinate T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, pi_ne_zero_3, hw, h_ne_zero_5⟩ := exists_weighted_element hl hfin
  obtain ⟨z, hz⟩ := spec_val_eq_phi (w := w) h_last_bound_2
  have norm_nonneg_z : 0 < z := by rw [hz] at h_ne_zero_5; exact_mod_cast h_ne_zero_5
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg norm_nonneg_z.le]
  have wl_pos : 0 < wl := by omega
  obtain ⟨e, he0, complex_sign_to_zmod2, π, h_level, pi_ne_zero_2, hπ⟩ := minimal_prime_element_existence hw hwl wl_pos normalized_ratio_power
  have hdesc : ∀ C0 : AddSubgroup (augmented_label l).toAffine.Point, C0 ≤ C →
      ∀ i, (product_linear_factors_elliptic_torsion_conjecture l C).coeff i ∈ normalized_ratio_power ∧ (product_linear_factors_elliptic_torsion_conjecture l C0).coeff i ∈ normalized_ratio_power := by
    intro C0 valuation_compat_4 i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let intermediate_field_2 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      normalized_ratio_power.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨trivial_namespace_member, h_injective_7, h_torsion_member⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) valuation_compat_4
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ intermediate_field_2.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ normalized_ratio_power := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ intermediate_field_2 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup intermediate_field_2, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, second_component_5⟩ := (IntermediateField.mem_map normalized_ratio_power).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using second_component_5)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ intermediate_field_2.fixingSubgroup →
        ((product_linear_factors_elliptic_torsion_conjecture l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (product_linear_factors_elliptic_torsion_conjecture l C).map ι ∧
        ((product_linear_factors_elliptic_torsion_conjecture l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (product_linear_factors_elliptic_torsion_conjecture l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ normalized_ratio_power, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map normalized_ratio_power).2 ⟨z, hz, rfl⟩)
      obtain ⟨h_sigma_in_tepq, h_trivial_ns, h_trivial_membership⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have h_sigma_fix_2 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l h_mem_normalized_ratio_power
      have h_map_ne_zero_3 : ι l ≠ 0 := (map_ne_zero ι).2 h_last_bound_2
      have h_ne_one_2 : ι l ≠ 1 := fun h => l_ne_one (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map trivial_namespace_member) := finite_map_addSubgroup C trivial_namespace_member
      haveI : Finite ((C.map trivial_namespace_member).map h_sigma_in_tepq) := finite_map_addSubgroup _ h_sigma_in_tepq
      haveI : Finite (C0.map trivial_namespace_member) := finite_map_addSubgroup C0 trivial_namespace_member
      haveI : Finite ((C0.map trivial_namespace_member).map h_sigma_in_tepq) := finite_map_addSubgroup _ h_sigma_in_tepq
      have map_zmultiples_eq : C.map trivial_namespace_member = AddSubgroup.zmultiples (trivial_namespace_member T) := AddMonoidHom.map_zmultiples trivial_namespace_member T
      haveI : Finite (AddSubgroup.zmultiples (trivial_namespace_member T)) := map_zmultiples_eq ▸ finite_map_addSubgroup C trivial_namespace_member
      have add_order_eq_n : to_fin_conversion ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map trivial_namespace_member).map h_sigma_in_tepq) =
          to_fin_conversion (ι l) (AddSubgroup.zmultiples (trivial_namespace_member T)) := by
        rw [valuation_pullback_formula _ _ h_sigma_in_tepq h_trivial_ns, map_zmultiples_eq]
      have h_tuple_eq_3 : tuple_l_a_P_Q_R ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map trivial_namespace_member).map h_sigma_in_tepq) =
          tuple_l_a_P_Q_R (ι l) (AddSubgroup.zmultiples (trivial_namespace_member T)) := by
        funext i
        rw [indexed_family_commutes_phi _ _ h_sigma_in_tepq h_trivial_membership h_trivial_ns, ← map_zmultiples_eq, indexed_family_commutes_phi _ _ trivial_namespace_member h_torsion_member h_injective_7]
        exact hfix _ (h_tuple_in_ratio i)
      have hcard : Nat.card ((C0.map trivial_namespace_member).map h_sigma_in_tepq) = Nat.card (C0.map trivial_namespace_member) :=
        AddSubgroup.card_map_of_injective h_trivial_ns
      obtain ⟨h1, h2⟩ := congruence_valuation_transcendence_bounds h_sigma_fix_2 h_map_ne_zero_3 h_ne_one_2 ((C.map trivial_namespace_member).map h_sigma_in_tepq) ((C0.map trivial_namespace_member).map h_sigma_in_tepq)
        (AddSubgroup.map_mono (AddSubgroup.map_mono valuation_compat_4)) (trivial_namespace_member T) (C0.map trivial_namespace_member)
        (map_zmultiples_eq ▸ AddSubgroup.map_mono valuation_compat_4) add_order_eq_n h_tuple_eq_3 hcard
      rw [← map_zmultiples_eq, subgroup_map_commutes_phi _ _ h_sigma_in_tepq h_trivial_membership h_trivial_ns, subgroup_map_commutes_phi _ _ trivial_namespace_member h_torsion_member h_injective_7] at h1
      rw [subgroup_map_commutes_phi _ _ h_sigma_in_tepq h_trivial_membership h_trivial_ns, subgroup_map_commutes_phi _ _ trivial_namespace_member h_torsion_member h_injective_7] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have h_submodule_map_zero : w (2 * (to_fin_conversion l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 valuation_bound_submodule_2.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [base_change_eq]; exact this
  obtain ⟨C0, valuation_compat_4, restricted_subgroup_bound, hNe⟩ := elliptic_torsion_conjecture.C.restricted_subgroup_degree_bound_result E w l h_last_bound_2 l_ne_one C normalized_ratio_power.toSubfield e wl h_submodule_map_zero hwl
    wl_pos h_mem_normalized_ratio_power (fun i => (hdesc ⊥ bot_le i).1) complex_sign_to_zmod2
  have h_c0_le_c : C0 ≤ C := fun T' hT' => ((valuation_compat_4 T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) h_c0_le_c
  set γ := elliptic_torsion_conjecture.V.norm_tuple l C0
  have h_intro_2 : γ ∈ normalized_ratio_power := elliptic_torsion_conjecture.C.weierstrass_p_rationality_over_subfield_holds E l h_last_bound_2 l_ne_one C0 restricted_subgroup_bound normalized_ratio_power.toSubfield h_mem_normalized_ratio_power
    (fun i => (hdesc C0 h_c0_le_c i).2)
  have h_w_gamma : w γ = to_fin_conversion l C0 • w l := elliptic_torsion_conjecture.C.valuation_of_weierstrass_p_holds E w l h_last_bound_2 l_ne_one C0
    (fun T' hT' => ((valuation_compat_4 T').1 hT'.1).2.resolve_left hT'.2)
  have w_gamma_eq : w γ = (((to_fin_conversion l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [h_w_gamma, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have h_diag_bound : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at w_gamma_eq; exact WithTop.top_ne_coe w_gamma_eq
  have gamma_factorization : γ = _ := elliptic_torsion_conjecture.C.explicit_formula_for_weierstrass_p_torsion_valuation_bounds_3 E l h_last_bound_2 l_ne_one C0 restricted_subgroup_bound
  have h_nonzero_points_sum : ∀ T' ∈ nonzero_points_set l C0, T' + origin_point l h_last_bound_2 ≠ 0 ∧ (2 * N) • (T' + origin_point l h_last_bound_2) = 0 := by
    intro T' hT'
    have n_smul_t_eq_zero : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_c0_le_c hT'.1)
      rw [smul_comm, h_meet_step, smul_zero]
    refine ⟨fun h => restricted_subgroup_bound ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, n_smul_t_eq_zero, smul_zero, zero_add, mul_comm, ← smul_smul, two_smul_zero, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine integral_criterion_via_valuation_subrings_valuation_transcendence_bounds fun V hF h_l_in_v => ?_
    have hxs : ∀ T' ∈ nonzero_points_set l C0, X_sub_C_ne_zero_2 (T' + origin_point l h_last_bound_2) ∈ V := by
      intro T' hT'
      have h := valuation_torsion_point_bound V hF h_last_bound_2 l_ne_one _ (2 * N) hN2 (h_nonzero_points_sum T' hT').2 (h_nonzero_points_sum T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 h_l_in_v)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [gamma_factorization]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_l_in_v) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have main_implication_one_holds_number_theoretic_transfer : a_le_t_minus_invR_times_J_t_eq_one l ∈ V := by simpa [a_le_t_minus_invR_times_J_t_eq_one] using neg_mem (add_mem (one_mem V) h_l_in_v)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) main_implication_one_holds_number_theoretic_transfer) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine integral_criterion_via_valuation_subrings_valuation_transcendence_bounds fun V hF h_val_subring => ?_
    have h_val_le_one_4 := (V.valuation_le_one_iff _).2 h_val_subring
    have H_product_rule : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h_last_bound_2, map_one]
    have hxs : ∀ T' ∈ nonzero_points_set l C0, X_sub_C_ne_zero_2 (T' + origin_point l h_last_bound_2) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := valuation_torsion_point_bound V hF h_last_bound_2 l_ne_one _ (2 * N) hN2 (h_nonzero_points_sum T' hT').2 (h_nonzero_points_sum T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (X_sub_C_ne_zero_2 (T' + origin_point l h_last_bound_2)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', H_product_rule]
          · rw [max_eq_left h', one_mul]; exact h_val_le_one_4
    have main_implication_one_holds_number_theoretic_transfer : a_le_t_minus_invR_times_J_t_eq_one l * l⁻¹ ∈ V := by
      have : a_le_t_minus_invR_times_J_t_eq_one l * l⁻¹ = -(l⁻¹ + 1) := by rw [a_le_t_minus_invR_times_J_t_eq_one]; field_simp
      rw [this]; exact neg_mem (add_mem h_val_subring (one_mem V))
    have h_span_finite := span_finite l C0
    have e2 : l⁻¹ ^ 2 * γ = (to_fin_conversion l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ nonzero_points_set l C0,
        (2 * (a_le_t_minus_invR_times_J_t_eq_one l * l⁻¹) * (X_sub_C_ne_zero_2 (T' + origin_point l h_last_bound_2) * l⁻¹) + 3 * (X_sub_C_ne_zero_2 (T' + origin_point l h_last_bound_2) * l⁻¹) ^ 2) := by
      rw [gamma_factorization, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_val_subring) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) main_implication_one_holds_number_theoretic_transfer) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := valuation_bound_by_minpoly_degree hl hw hwl wl_pos γ h_diag_bound hint hint' (to_fin_conversion l C0) w_gamma_eq
  have exists_orthogonal_nilpotent_element : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ normalized_ratio_power := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := normalized_ratio_power) ⟨γ, h_intro_2⟩
    rwa [IntermediateField.minpoly_eq] at this
  have h_bound_52 := valuation_bound_by_degree_valuation_transcendence_bounds hw hwl wl_pos normalized_ratio_power e he0 complex_sign_to_zmod2 π h_level pi_ne_zero_2 hπ
  set δ := Module.finrank F⟮l⟯ normalized_ratio_power
  have hα' : to_fin_conversion l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = to_fin_conversion l C * e := by rw [base_change_eq]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end elliptic_torsion_conjecture.L.valuation_transcendence_bounds
