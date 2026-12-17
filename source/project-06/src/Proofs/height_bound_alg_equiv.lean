module
public import Proofs.algebraic_independence_bounding
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

section section_main_2
variable {σ : Type}

private theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem product_degree_bound_homogenization_degree_bounds_2 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_mul_le P Q
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

private theorem mv_poly_degree_prod {ι : Type} {h : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent h (f i)) : main_estimates_and_descent (s.card * h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have h1 := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_one_polynomial_l1_norm_height (σ := σ)
    unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h1
    simp at h1 ⊢
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact product_degree_bound_homogenization_degree_bounds_2 (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem coeff_sum_alg_equiv_decompose {τ γ : Type} (P : MvPolynomial (τ ⊕ γ) ℤ) (β : τ →₀ ℕ) (δ : γ →₀ ℕ) :
    ((sumAlgEquiv ℤ τ γ P).coeff β).coeff δ = P.coeff (Finsupp.sumElim β δ) := by
  classical
  induction P using MvPolynomial.induction_on generalizing β δ with
  | C a =>
    have key : (0 = Finsupp.sumElim β δ) ↔ (0 = β ∧ 0 = δ) := by
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [← h.1, ← h.2]; ext (b | c) <;> simp⟩
      · ext b; simpa using DFunLike.congr_fun h (Sum.inl b)
      · ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
    rw [sumAlgEquiv_C_inl, coeff_C, coeff_C]
    simp only [key]
    by_cases hβ : 0 = β
    · subst hβ
      by_cases hδ : 0 = δ
      · subst hδ; exact (coeff_C 0 a).trans (by simp)
      · simp only [true_and, ↓reduceIte, hδ]; exact (coeff_C δ a).trans (by simp [hδ])
    · simp [hβ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n ih =>
    rcases n with b | c
    · rw [map_mul, sumAlgEquiv_X_inl, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inl b ∈ (Finsupp.sumElim β δ).support) ↔ b ∈ β.support := by simp
      by_cases hb : b ∈ β.support
      · simp only [hs, hb, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hb]
    · rw [map_mul, sumAlgEquiv_X_inr, mul_comm, coeff_C_mul, mul_comm, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inr c ∈ (Finsupp.sumElim β δ).support) ↔ c ∈ δ.support := by simp
      by_cases hc : c ∈ δ.support
      · simp only [hs, hc, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hc]

private theorem gheight_sumAlgEquiv_coeff {τ γ : Type} {h : ℕ} (P : MvPolynomial (τ ⊕ γ) ℤ) (hP : main_estimates_and_descent h P)
    (β : τ →₀ ℕ) : main_estimates_and_descent h ((sumAlgEquiv ℤ τ γ P).coeff β) := by
  classical
  set Q := (sumAlgEquiv ℤ τ γ P).coeff β
  have hmem : ∀ δ ∈ Q.support, Finsupp.sumElim β δ ∈ P.support := fun δ hδ => by
    rw [mem_support_iff] at hδ ⊢; rwa [← coeff_sum_alg_equiv_decompose]
  have hinj : Function.Injective (Finsupp.sumElim β : (γ →₀ ℕ) → (τ ⊕ γ →₀ ℕ)) := fun δ δ' h => by
    ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
  refine ⟨?_, ?_⟩
  · refine (Finset.sup_le fun δ hδ => ?_).trans hP.1
    refine le_trans ?_ (le_totalDegree (hmem δ hδ))
    rw [Finsupp.sum_sumElim]
    · exact Nat.le_add_left _ _
  · calc ∑ δ ∈ Q.support, (Q.coeff δ).natAbs
        = ∑ m ∈ Q.support.image (Finsupp.sumElim β), (P.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ b _ hab => hinj hab]
          exact Finset.sum_congr rfl fun δ _ => by rw [coeff_sum_alg_equiv_decompose]
      _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
      _ ≤ 2 ^ h := hP.2

private theorem aeval_sum_alg_equiv_commute_bounded_complexity_framework {τ γ L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : τ → K)
    (c : γ → L) (q : MvPolynomial (τ ⊕ γ) ℤ) :
    aeval u (map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ τ γ q)) =
      aeval (Sum.elim u (algebraMap L K ∘ c)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢; simp [hp, hq]
  | mul_X p n ih =>
    simp only [AlgHom.toRingHom_eq_coe] at ih ⊢
    rcases n with b | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, ih]

end section_main_2

section Compare
variable {K : Type} [Field K]

private theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {γ : Type} (w : γ → K)
    (hw : ∀ i, w i ∈ T) (p : MvPolynomial γ ℤ) : aeval w p ∈ T := by
  have h := aeval_algebraMap_apply K (fun i => (⟨w i, hw i⟩ : T)) p
  have hw' : (⇑(algebraMap T K) ∘ fun i => (⟨w i, hw i⟩ : T)) = w := rfl
  rw [hw'] at h
  rw [h]
  exact SetLike.coe_mem _

private theorem linear_indep_coefficient_characterization {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {κ ι γ : Type} [Fintype κ] [Fintype ι]
    (w : γ → K) (hw : ∀ i, w i ∈ T) (e : κ → K) (he : LinearIndependent T e) (Q : MvPolynomial γ ℤ)
    (P : Option ι → κ → MvPolynomial γ ℤ) (v : Option ι → K) (hQ : aeval w Q ≠ 0)
    (boolean_component_weight : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k) (b : ι → K) (hb : ∀ j, b j ∈ T) :
    (∑ j, b j * v (some j) = v none) ↔ ∀ k, ∑ j, b j * aeval w (P (some j) k) = aeval w (P none k) := by
  have key : aeval w Q * (∑ j, b j * v (some j) - v none) =
      ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k := by
    simp only [mul_sub, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, boolean_component_weight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [boolean_component_weight]
  have hmem : ∀ k, ∑ j, b j * aeval w (P (some j) k) - aeval w (P none k) ∈ T := fun k =>
    T.sub_mem (T.sum_mem fun j _ => T.mul_mem (hb j) (aeval_in_valuation_subring_mv_poly_coefficient_bounds T w hw _)) (aeval_in_valuation_subring_mv_poly_coefficient_bounds T w hw _)
  constructor
  · intro h k
    have h0 := Fintype.linearIndependent_iff.mp he (fun k => (⟨_, hmem k⟩ : T)) (by
      simp only [Algebra.smul_def]
      change ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k = 0
      rw [← key, h, sub_self, mul_zero]) k
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  · intro h
    have h0 : aeval w Q * (∑ j, b j * v (some j) - v none) = 0 := by
      rw [key]; exact Finset.sum_eq_zero fun k _ => by rw [h k, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hQ)

private theorem alg_indep_coefficient_reduction {F : Type} [Field F] [Algebra F K] (L : IntermediateField F K)
    {τ γ ι : Type} [Fintype ι] (u : τ → K) (c : γ → K) (hu : AlgebraicIndependent L u) (hc : ∀ i, c i ∈ L)
    (b : ι → K) (hb : ∀ j, b j ∈ L) (P : Option ι → MvPolynomial (τ ⊕ γ) ℤ) :
    (∑ j, b j * aeval (Sum.elim u c) (P (some j)) = aeval (Sum.elim u c) (P none)) ↔
      ∀ β, ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) =
        aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := by
  set supported_by_K_only : γ → L := fun i => ⟨c i, hc i⟩
  set φ := (aeval supported_by_K_only : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom
  set Φ : MvPolynomial τ L := ∑ j, C (⟨b j, hb j⟩ : L) * map φ (sumAlgEquiv ℤ τ γ (P (some j))) -
    map φ (sumAlgEquiv ℤ τ γ (P none))
  have supported_by_k : Sum.elim u (⇑(algebraMap L K) ∘ supported_by_K_only) = Sum.elim u c := rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval u Φ = ∑ j, b j * aeval (Sum.elim u c) (P (some j)) - aeval (Sum.elim u c) (P none) := by
    simp only [Φ, φ, map_sub, map_sum, map_mul, aeval_C, aeval_sum_alg_equiv_commute_bounded_complexity_framework, supported_by_k]
    rfl
  have co_intertwining : ∀ q : MvPolynomial γ ℤ, algebraMap L K (aeval supported_by_K_only q) = aeval c q := fun q =>
    (aeval_algebraMap_apply K supported_by_K_only q).symm
  have hbL : ∀ j, algebraMap L K ⟨b j, hb j⟩ = b j := fun j => rfl
  have hcoeff : ∀ β, algebraMap L K (Φ.coeff β) = ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) -
      aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := fun β => by
    simp only [Φ, φ, coeff_sub, coeff_sum, coeff_C_mul, coeff_map, map_sub, map_sum, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, co_intertwining, hbL]
  constructor
  · intro h β
    have hΦ : Φ = 0 := hu (by rw [map_zero, homogeneous_form_eval_diophantine_approximation_main_2, h, sub_self])
    have := hcoeff β
    rw [hΦ] at this
    simp only [AddMonoidAlgebra.coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  · intro h
    have hΦ : Φ = 0 := by
      refine MvPolynomial.ext _ _ fun β => (algebraMap L K).injective ?_
      rw [hcoeff, h β, sub_self]
      simp
    have := homogeneous_form_eval_diophantine_approximation_main_2
    rw [hΦ, map_zero] at this
    exact (sub_eq_zero.mp this.symm)

end Compare

section Base
variable {K : Type} [Field K] [CharZero K]

private theorem exists_alg_indep_extension {τ γ : Type} (y : τ → K) (c : γ → K) :
    ∃ B J : Set K, B ⊆ Set.range c ∧ J ⊆ B ∪ Set.range y ∧ B ⊆ J ∧
      AlgebraicIndependent ℚ ((↑) : J → K) ∧ (∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) ∧
      ∀ a : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a → IsAlgebraic (Algebra.adjoin ℚ J) a := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c) (by simp)
  obtain ⟨J, left_kernel_of_one_minus_eps, h_bound_cj⟩ := hB.indep.subset_isBasis_of_subset (X := B ∪ Set.range y) Set.subset_union_left
    (by simp)
  have hB' := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp left_kernel_of_one_minus_eps
  refine ⟨B, J, hB'.2.1, hJ'.2.1, h_bound_cj, hJ'.1, fun i => hB'.2.2 _ ⟨i, rfl⟩, fun a ha => ?_⟩
  exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis left_kernel_of_one_minus_eps).mpr
    (IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono Set.subset_union_right) ha)

private theorem alg_indep_extend_through_adjoin {γ : Type} (c : γ → K) (B J : Set K) (h_bound_cj : B ⊆ J)
    (left_kernel_of_one_minus_eps : AlgebraicIndependent ℚ ((↑) : J → K)) (hc : ∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) :
    AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c))
      (fun j : {j : J | (j : K) ∉ B} => ((j : J) : K)) := by
  have h1 := left_kernel_of_one_minus_eps.adjoin_of_disjoint (s := {j : J | (j : K) ∈ B}) (t := {j : J | (j : K) ∉ B})
    (Set.disjoint_left.mpr fun j h1 h2 => h2 h1)
  have h_zero_locus_prop : ((↑) : J → K) '' {j : J | (j : K) ∈ B} = B := by
    ext a; constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha; exact ⟨⟨a, h_bound_cj ha⟩, ha, rfl⟩
  rw [h_zero_locus_prop] at h1
  have h2 := IntermediateField.algebraicIndependent_adjoin_iff.mpr h1
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ B)
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) := by
    refine IntermediateField.isAlgebraic_adjoin fun a ha => ?_
    obtain ⟨i, rfl⟩ := ha
    exact (IntermediateField.isAlgebraic_adjoin_iff.mpr (hc i)).isIntegral
  exact h2.extendScalars _

end Base

section Main

private theorem one_has_property {σ : Type} (h : ℕ) : main_estimates_and_descent h (1 : MvPolynomial σ ℤ) :=
  integrality_degree_monotone_polynomial_homogenization_lift (Nat.zero_le h) (by simpa using mv_poly_degree_prod (σ := σ) (h := h) (∅ : Finset Unit) (fun _ => 1) (by simp))

private theorem approx_bound_monotone_bounded_complexity_framework {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  let ⟨H, hH, hb, he⟩ := hx
  ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

private theorem algebraic_over_adjoin_range {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {v : K} (boolean_component_weight : bounded_dependence_with_constant g y v) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) v := by
  by_contra hT
  have hind := (hy.option_iff_transcendental v).mpr hT
  obtain ⟨H, hH, -, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := boolean_component_weight
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [map_zero]
  apply hind
  rw [map_zero, aeval_map_algebraMap]
  exact house_zero_eq_zero_house_function_and_theta_polynomials

private theorem product_le_growth_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g h : ℕ} (hgh : g ≤ h) :
    ((g + 1) * g + 1) * h ≤ G h := by
  refine le_trans ?_ (hG.2 h)
  have h1 : h ≤ (h + 2) ^ h := (Nat.lt_pow_self (by omega)).le
  have h2 : (h + 2) ^ (h + 2) = (h + 2) ^ h * (h + 2) ^ 2 := pow_add _ _ _
  have h3 : (g + 1) * g + 1 ≤ (h + 2) ^ 2 := by nlinarith
  rw [h2, mul_comm ((h + 2) ^ h)]
  exact Nat.mul_le_mul h3 h1

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem opaque_proposition_instance : lift_preserves_prop_i_bounded_complexity_framework_2 := by
  intro G G' hL h_extra_19 h_intro_var_33 h_intro_ctx cramer_rule_det hSA h_extra_param E g γ ι _ _ c z x hc hz hx h_deformation
  classical
  have hG := hL.1
  have g_dominates_identity_iterate_growth_dominance : ∀ b, b ≤ G b := fun b => le_trans (by omega) (growth_function_lower_bound_b hG b)
  have hg3 := growth_function_lower_bound_b hG g
  obtain ⟨B, J, hBc, h_base_element, h_bound_cj, left_kernel_of_one_minus_eps, h_nonvanishing_2, h_span_condition⟩ := exists_alg_indep_extension E.y c
  have finite_encard : J.Finite := ((Set.finite_range c).union (Set.finite_range E.y)).subset
    (h_base_element.trans (Set.union_subset_union_left _ hBc))
  have : Fintype J := finite_encard.fintype
  have n_d1_card_le_g2 : Fintype.card J ≤ 2 * g := by
    have h1 : Fintype.card J ≤ Fintype.card (Set.range (Sum.elim c E.y)) := by
      apply Set.card_le_card
      refine h_base_element.trans (Set.union_subset (hBc.trans ?_) ?_)
      · rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩
    have h2 := Fintype.card_range_le (Sum.elim c E.y)
    rw [Fintype.card_sum] at h2
    have := hc.1; have := hc.2.1; omega
  let E' : alg_indep_data_algebraic_independence_bounding := { K := E.K, τ := J, y := Subtype.val, indep := left_kernel_of_one_minus_eps }
  have h_eval_pair : ∀ i, bounded_dependence_with_constant (G g) E.y (E.y i) := (h_extra_19 E g x x hx hx).2.2.2.2.1
  have shift_y : ∀ v, bounded_dependence_with_constant g E.y v → bounded_dependence_with_constant (G (G g)) (Subtype.val : J → E.K) v := by
    intro v boolean_component_weight
    refine h_intro_ctx E (G g) (Option J) (fun o => o.elim v Subtype.val) ⟨hc.1.trans (g_dominates_identity_iterate_growth_dominance g), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | ⟨j, hj⟩)
      · exact approx_bound_monotone_bounded_complexity_framework (g_dominates_identity_iterate_growth_dominance g) boolean_component_weight
      · rcases h_base_element hj with h_valuation_bound_7 | ⟨i, rfl⟩
        · obtain ⟨i, rfl⟩ := hBc h_valuation_bound_7
          exact approx_bound_monotone_bounded_complexity_framework (g_dominates_identity_iterate_growth_dominance g) (hc.2.2 i)
        · exact h_eval_pair i
    · rw [left_kernel_of_one_minus_eps.option_iff_transcendental, Subtype.range_coe]
      exact fun hT => hT (h_span_condition v (algebraic_over_adjoin_range E.indep boolean_component_weight))
  set g1 := G (G g) with hg1
  have one_le_g_g : G g ≤ g1 := g_dominates_identity_iterate_growth_dominance _
  set t : Set J := {j : J | (j : E.K) ∉ B}
  set u : t → E.K := fun j => ((j : J) : E.K)
  have hu : AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) u :=
    alg_indep_extend_through_adjoin c B J h_bound_cj left_kernel_of_one_minus_eps h_nonvanishing_2
  have spec_map_comp_eq : ∀ i, c i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_gen_in_adjoin : ∀ a ∈ gen c, a ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := by
    intro a ha
    have hle : gen c ≤ (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact spec_map_comp_eq i)
    exact hle ha
  set w : t ⊕ γ → E.K := Sum.elim u c
  set T := gen w
  have h_w_mem_t : ∀ i, w i ∈ T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_gen_le_t : gen c ≤ T := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h_w_mem_t (.inr i))
  have hyT : ∀ j : J, (j : E.K) ∈ T := by
    intro j
    by_cases h_valuation_bound_7 : (j : E.K) ∈ B
    · obtain ⟨i, hi⟩ := hBc h_valuation_bound_7
      rw [← hi]; exact h_w_mem_t (.inr i)
    · exact h_w_mem_t (.inl ⟨j, h_valuation_bound_7⟩)
  obtain ⟨κ, f, hf, lin_ind_prop, hli⟩ := exists_linearIndependent' T z
  have : Fintype κ := Fintype.ofInjective f hf
  have h_card_pair_sum : Fintype.card κ ≤ g := (Fintype.card_le_of_injective f hf).trans hz.2.1
  set e := z ∘ f
  set v : Option ι → E.K := fun o => o.elim x z
  obtain ⟨a0, ha0⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp h_deformation
  have a_ne_zero : ∑ j, (a0 j : E.K) * z j = x := by rw [← ha0]; rfl
  have h_mem_span_singleton : ∀ m, v m ∈ Submodule.span T (Set.range e) := by
    rw [lin_ind_prop]
    rintro (_ | j)
    · show x ∈ _
      rw [← a_ne_zero]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (⟨(a0 j : E.K), h_gen_le_t (a0 j).2⟩ : T) (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨j, rfl⟩
  have good_tuple_approx : E'.good_tuple_structure_truncated_gauge_approximation g1 e := ⟨by simp only [E']; omega, by omega, fun k => shift_y _ (hz.2.2 (f k))⟩
  have h_bounded_dep : ∀ m, bounded_dependence_with_constant g1 (Subtype.val : J → E.K) (v m) := by
    rintro (_ | j)
    · exact shift_y x hx
    · exact shift_y _ (hz.2.2 j)
  have h_adjoin_le : ∀ m, ∃ Z : κ → E.K, (∀ k, Z k ∈ T ∧ bounded_dependence_with_constant (G g1) (Subtype.val : J → E.K) (Z k)) ∧
      v m = ∑ k, Z k * e k := fun m => hSA E' g1 T κ e (v m) hyT good_tuple_approx (h_bounded_dep m) (h_mem_span_singleton m)
  choose Z morphism_evaluation_at_points h_morphism_eval_2 using h_adjoin_le
  have h_card_subtype_le : Fintype.card t ≤ Fintype.card J := Fintype.card_subtype_le _
  have h_gauge_approximation : E'.good_tuple_structure_truncated_gauge_approximation (G g1) w := by
    have := g_dominates_identity_iterate_growth_dominance g1
    refine ⟨by simp only [E']; omega, ?_, ?_⟩
    · rw [Fintype.card_sum]; have := hc.2.1; have := g_dominates_identity_iterate_growth_dominance g1; omega
    · rintro (j | i)
      · exact (h_extra_19 E' g1 x x (shift_y x hx) (shift_y x hx)).2.2.2.2.1 (j : J)
      · exact approx_bound_monotone_bounded_complexity_framework (g_dominates_identity_iterate_growth_dominance _) (shift_y _ (hc.2.2 i))
  have hQ' : ∀ m k, bounded_rational_expression (G (G g1)) w (Z m k) := fun m k =>
    h_extra_param E' (G g1) (t ⊕ γ) w (Z m k) h_gauge_approximation (morphism_evaluation_at_points m k).2 (morphism_evaluation_at_points m k).1
  choose A D hA hD hD0 hAD using hQ'
  set h := G (G g1) with hh
  set Q : MvPolynomial (t ⊕ γ) ℤ := ∏ p : Option ι × κ, D p.1 p.2
  set P : Option ι → κ → MvPolynomial (t ⊕ γ) ℤ := fun m k =>
    A m k * ∏ p ∈ Finset.univ.erase (m, k), D p.1 p.2
  have h_log_height_nonneg_2 : aeval w Q ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun p _ => hD0 p.1 p.2
  have boolean_component_weight : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k := by
    intro m
    rw [h_morphism_eval_2 m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]; congr 1
    simp only [P, Q, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun p => aeval w (D p.1 p.2)) (Finset.mem_univ (m, k)), ← hAD m k]
    ring
  set N := Fintype.card (Option ι × κ)
  set H := (N + 1) * h
  have hPb : ∀ m k, main_estimates_and_descent H (P m k) := fun m k => by
    have h1 := product_degree_bound_homogenization_degree_bounds_2 (hA m k)
      (mv_poly_degree_prod (Finset.univ.erase (m, k)) (fun p => D p.1 p.2) (fun p _ => hD p.1 p.2))
    refine integrality_degree_monotone_polynomial_homogenization_lift ?_ h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Nat.mul_le_mul_right h (Nat.sub_le N 1)
    change h + (N - 1) * h ≤ (N + 1) * h
    rw [Nat.succ_mul]
    omega
  have hgh : g ≤ h := le_trans (g_dominates_identity_iterate_growth_dominance g) (one_le_g_g.trans ((g_dominates_identity_iterate_growth_dominance g1).trans (g_dominates_identity_iterate_growth_dominance _)))
  have g_le_poly_bound : g ≤ H := hgh.trans (Nat.le_mul_of_pos_left h (Nat.succ_pos N))
  set S := sumAlgEquiv ℤ t γ
  have h_p_divides : ∀ q : MvPolynomial γ ℤ, main_estimates_and_descent H q → aeval c q ∈ gen c ∧ bounded_dependence_with_constant (G H) E.y (aeval c q) :=
    fun q hq => ⟨aeval_in_valuation_subring_mv_poly_coefficient_bounds (gen c) c (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) q,
      (h_intro_var_33 E H γ).1 c (aeval c q) (fun l => approx_bound_monotone_bounded_complexity_framework g_le_poly_bound (hc.2.2 l))
        ⟨q, 1, hq, one_has_property H, by simp, by simp⟩⟩
  have span_sum_equiv : ∀ b : ι → E.K, (∀ j, b j ∈ gen c) → ((∑ j, b j * z j = x) ↔
      ∀ p : κ × (t →₀ ℕ), ∑ j, aeval c ((S (P (some j) p.1)).coeff p.2) * b j =
        aeval c ((S (P none p.1)).coeff p.2)) := by
    intro b hb
    have e1 := linear_indep_coefficient_characterization T w h_w_mem_t e hli Q P v h_log_height_nonneg_2 boolean_component_weight b (fun j => h_gen_le_t (hb j))
    refine e1.trans ⟨fun h' p => ?_, fun h' k => ?_⟩
    · have := (alg_indep_coefficient_reduction _ u c hu spec_map_comp_eq b (fun j => h_gen_in_adjoin _ (hb j)) (fun m => P m p.1)).mp
        (h' p.1) p.2
      simpa only [mul_comm] using this
    · refine (alg_indep_coefficient_reduction _ u c hu spec_map_comp_eq b (fun j => h_gen_in_adjoin _ (hb j)) (fun m => P m k)).mpr
        fun β => ?_
      simpa only [mul_comm] using h' (k, β)
  obtain ⟨b, hb, h_gen_result⟩ := cramer_rule_det E (G H) (gen c) (κ × (t →₀ ℕ)) ι
    (fun p j => aeval c ((S (P (some j) p.1)).coeff p.2)) (fun p => aeval c ((S (P none p.1)).coeff p.2))
    (hz.2.1.trans (g_le_poly_bound.trans (g_dominates_identity_iterate_growth_dominance H)))
    (fun p => ⟨h_p_divides _ (gheight_sumAlgEquiv_coeff _ (hPb none p.1) p.2),
      fun j => h_p_divides _ (gheight_sumAlgEquiv_coeff _ (hPb (some j) p.1) p.2)⟩)
    ⟨fun j => a0 j, (span_sum_equiv (fun j => a0 j) fun j => (a0 j).2).mp a_ne_zero⟩
  have hN : N ≤ (g + 1) * g := by
    simp only [N, Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_le_mul (by have := hz.2.1; omega) h_card_pair_sum
  have h_extra_22 : H ≤ G h := le_trans (Nat.mul_le_mul_right h (by omega)) (product_le_growth_function hG hgh)
  have tower_growth_result : ∀ n, G^[n] g ≤ G^[n + 1] g := fun n => by
    rw [Function.iterate_succ_apply']; exact g_dominates_identity_iterate_growth_dominance _
  have h_aux_5 : G (G H) ≤ G' g :=
    calc G (G H) ≤ G (G (G h)) := hG.1 (hG.1 h_extra_22)
      _ = G^[7] g := rfl
      _ ≤ G^[99] g := monotone_nat_of_le_succ tower_growth_result (by norm_num)
      _ ≤ G' g := hL.2 g
  exact ⟨b, fun j => ⟨(hb j).1, approx_bound_monotone_bounded_complexity_framework h_aux_5 (hb j).2⟩,
    ((span_sum_equiv b fun j => (hb j).1).mpr h_gen_result).symm⟩

end Main

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
