module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
open MvPolynomial

private theorem coeff_natAbs_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ (P + Q).support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
          rw [h]; exact Int.natAbs_add_le _ _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum_of_subset support_add
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm
          refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]
        · symm
          refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]

private theorem height_X_sub_rename_succ {ι : Type} {g : ℕ} {p : MvPolynomial ι ℤ} (hp : main_estimates_and_descent g p) :
    main_estimates_and_descent (g + 1) (X none - rename some p : MvPolynomial (Option ι) ℤ) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hp.1.trans (Nat.le_succ g))
  · rw [sub_eq_add_neg]
    refine (coeff_natAbs_add_le _ _).trans ?_
    have hX : ∑ a ∈ (X none : MvPolynomial (Option ι) ℤ).support,
        ((X none : MvPolynomial (Option ι) ℤ).coeff a).natAbs = 1 := by
      rw [support_X]; simp
    have hr : ∑ a ∈ (-rename some p).support, ((-rename some p).coeff a).natAbs =
        ∑ a ∈ p.support, (p.coeff a).natAbs := by
      rw [support_neg, support_rename_of_injective (Option.some_injective ι),
        Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Option.some_injective ι) h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.coeff_neg, Int.natAbs_neg, coeff_rename_mapDomain _ (Option.some_injective ι)]
    rw [hX, hr, pow_succ]
    have := hp.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem iterate_99_bound {G : ℕ → ℕ} (hG : valuation_structure_valuation_core_properties G) (g : ℕ) : G (g + 1) ≤ G^[99] g := by
  have fiber_product_construction : ∀ b, b + 1 ≤ G b := fun b =>
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  have hmono : Monotone fun m => G^[m] g :=
    fun m n h => Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (fiber_product_construction b)) h g
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1 (fiber_product_construction g)
    _ ≤ G^[99] g := hmono (by norm_num)

private def fraction_ring_mv_polynomial (ι : Type) : Type := FractionRing (MvPolynomial ι ℚ)

private instance (ι : Type) : Field (fraction_ring_mv_polynomial ι) := inferInstanceAs (Field (FractionRing (MvPolynomial ι ℚ)))

private def algebra_map_to_fraction_ring_bounded_complexity_framework (ι : Type) : MvPolynomial ι ℚ →+* fraction_ring_mv_polynomial ι :=
  algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private theorem algebra_map_injective_bounded_complexity_framework_3 (ι : Type) : Function.Injective (algebra_map_to_fraction_ring_bounded_complexity_framework ι) :=
  IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private instance (ι : Type) : CharZero (fraction_ring_mv_polynomial ι) := charZero_of_injective_ringHom (algebra_map_injective_bounded_complexity_framework_3 ι)

private def int_mv_poly_to_fraction_ring (ι : Type) : MvPolynomial ι ℤ →+* fraction_ring_mv_polynomial ι :=
  (algebra_map_to_fraction_ring_bounded_complexity_framework ι).comp (MvPolynomial.map (Int.castRingHom ℚ))

private theorem int_mv_poly_to_fraction_ring_injective (ι : Type) : Function.Injective (int_mv_poly_to_fraction_ring ι) :=
  (algebra_map_injective_bounded_complexity_framework_3 ι).comp (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_ring_hom_map_commute {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (φ ∘ v) P = φ (aeval v P) :=
  (comp_aeval_apply v φ.toIntAlgHom P).symm

private abbrev algebraic_independent_vars_over_rat (ι : Type) [Fintype ι] : alg_indep_data_algebraic_independence_bounding where
  K := fraction_ring_mv_polynomial ι
  τ := ι
  y := int_mv_poly_to_fraction_ring ι ∘ X
  indep := by
    have := (algebraicIndependent_X ι ℚ).map' (f := (algebra_map_to_fraction_ring_bounded_complexity_framework ι).toRatAlgHom) (algebra_map_injective_bounded_complexity_framework_3 ι)
    convert this using 1
    funext i
    simp [int_mv_poly_to_fraction_ring]

private theorem x_none_minus_rename_ne_zero_bounded_complexity_framework {ι : Type} (p : MvPolynomial ι ℤ) :
    (X none - rename some p : MvPolynomial (Option ι) ℤ) ≠ 0 := by
  classical
  intro h0
  have h1 : (X none : MvPolynomial (Option ι) ℤ) = rename some p := sub_eq_zero.mp h0
  have h2 : none ∈ (rename some p).vars := by rw [← h1, vars_X]; exact Finset.mem_singleton_self _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ h2)
  exact Option.some_ne_none i hi

theorem main_result_14 : lift_preserves_prop_m := by
  intro G G' hL hC g ι _ f hι hf
  classical
  have weighted_monomial_function : (algebraic_independent_vars_over_rat ι).good_tuple_structure_truncated_gauge_approximation (g + 1) (fun o => int_mv_poly_to_fraction_ring ι (f o)) := by
    refine ⟨hι.trans (Nat.le_succ g), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]; omega
    · refine ⟨X none - rename some (f o), x_none_minus_rename_ne_zero_bounded_complexity_framework _, height_X_sub_rename_succ (hf o), ?_⟩
      change aeval (fun o' : Option ι => o'.elim (int_mv_poly_to_fraction_ring ι (f o)) (int_mv_poly_to_fraction_ring ι ∘ X))
        (X none - rename some (f o)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact ((aeval_ring_hom_map_commute (int_mv_poly_to_fraction_ring ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))).symm
  obtain ⟨H, h_alg_indep_apply, h_second_component_9, h_coeff_degree_2⟩ := hC (algebraic_independent_vars_over_rat ι) (g + 1) (Option ι) _ weighted_monomial_function (by
    change Fintype.card ι < Fintype.card (Option ι)
    rw [Fintype.card_option]; omega)
  refine ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift h_second_component_9 ((iterate_99_bound hL.1 g).trans (hL.2 g)), ?_⟩
  apply int_mv_poly_to_fraction_ring_injective ι
  rw [map_zero]
  exact (aeval_ring_hom_map_commute (int_mv_poly_to_fraction_ring ι) f H).symm.trans h_coeff_degree_2

end bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
