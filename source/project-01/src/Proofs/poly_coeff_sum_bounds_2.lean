module

public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure.size_bound_class
open MvPolynomial

variable {σ : Type}

private theorem monotone_in_degree_ball_containment_algebraic_dependence {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeff_sum_support_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_sum_subtriangle (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeff_sum_support_subset (support_sub σ P Q),
    ← coeff_sum_support_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← coeff_sum_support_subset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem injective_rename_preserves_coeff_nat_abs_sum {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem degree_bound_of_X_minus_rename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_sum_subtriangle _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [injective_rename_preserves_coeff_nat_abs_sum (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem X_minus_rename_nonzero (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private def int_poly_to_fraction_ring_map_bounded_complexity_framework (σ : Type) :
    MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) _).comp (map (Int.castRingHom ℚ))

private theorem algebra_map_injective_bounded_complexity_framework_2 : Function.Injective (int_poly_to_fraction_ring_map_bounded_complexity_framework σ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp
    (map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_ring_hom_commute_bounded_complexity_framework {ι A B : Type} [CommRing A] [CommRing B] {_ : Algebra ℤ A}
    {_ : Algebra ℤ B} (φ : A →+* B) (w : ι → A) (H : MvPolynomial ι ℤ) :
    aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def fraction_ring_with_algebraic_independent_set (σ : Type) [Fintype σ] : alg_indep_data_algebraic_independence_bounding where
  K := FractionRing (MvPolynomial σ ℚ)
  τ := σ
  y i := int_poly_to_fraction_ring_map_bounded_complexity_framework σ (X i)
  indep := by
    let e : MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ) :=
      { algebraMap (MvPolynomial σ ℚ) _ with
        commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
          ((algebraMap (MvPolynomial σ ℚ) _).comp (algebraMap ℚ _)) (algebraMap ℚ _)) r }
    have hinj : Function.Injective e := IsFractionRing.injective (MvPolynomial σ ℚ) _
    convert (algebraicIndependent_X σ ℚ).map' hinj
    simp only [int_poly_to_fraction_ring_map_bounded_complexity_framework, RingHom.comp_apply, map_X]
    rfl

private theorem degree_bound_aeval_2 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_dependence_with_constant (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, X_minus_rename_nonzero P, degree_bound_of_X_minus_rename hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem growth_function_product_sum_bound {G : ℕ → ℕ} (hG : good_basis_data G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ (b + 2) := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
    _ ≤ G b := hG.2 b

theorem main_result_bounded_complexity_framework_3 : lift_preserves_prop_m := by
  intro G G' hGG' h_param_9 g ι _ f hcard hf
  have hz : (fraction_ring_with_algebraic_independent_set ι).smooth_nonvanishing_theta_structure (g + 1) fun o => int_poly_to_fraction_ring_map_bounded_complexity_framework ι (f o) := by
    refine ⟨hcard.trans (Nat.le_succ g), by simpa using hcard, fun o => ?_⟩
    have h : aeval (fraction_ring_with_algebraic_independent_set ι).y (f o) = int_poly_to_fraction_ring_map_bounded_complexity_framework ι (f o) :=
      (aeval_ring_hom_commute_bounded_complexity_framework (int_poly_to_fraction_ring_map_bounded_complexity_framework ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))
    change bounded_dependence_with_constant (g + 1) _ (int_poly_to_fraction_ring_map_bounded_complexity_framework ι (f o))
    exact h ▸ degree_bound_aeval_2 (fraction_ring_with_algebraic_independent_set ι).y (hf o)
  obtain ⟨H, h_alg_indep_apply, h_second_component_25, hH⟩ := h_param_9 _ (g + 1) _ _ hz
    ((Fintype.card_congr' rfl : Fintype.card (fraction_ring_with_algebraic_independent_set ι).τ = Fintype.card ι).trans_lt
      (by simp))
  refine ⟨H, h_alg_indep_apply, monotone_in_degree_ball_containment_algebraic_dependence ?_ h_second_component_25, algebra_map_injective_bounded_complexity_framework_2 ?_⟩
  · have hG := hGG'.1
    calc G (g + 1) ≤ G^[2] g := hG.1 ((Nat.lt_succ_self _).trans_le
        ((Nat.le_self_pow (by omega) _).trans (hG.2 g))).le
      _ ≤ G^[99] g := Function.monotone_iterate_of_id_le (growth_function_product_sum_bound hG) (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  · rw [map_zero]
    exact (aeval_ring_hom_commute_bounded_complexity_framework _ f H).symm.trans hH

end size_bound_class
end bounded_height_framework_2.V.primcodable_structure
