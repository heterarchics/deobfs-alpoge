module
public import Proofs.algebraic_independence_bounding
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

private theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), ?_⟩
  show mv_polynomial_coefficient_sum_abs (P * Q) ≤ _
  rw [pow_add]
  exact (mv_polynomial_l1_norm_mul_le P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

private theorem mv_poly_degree_prod {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ g fun i hi => (h i hi).1
  · show mv_polynomial_coefficient_sum_abs _ ≤ _
    refine (max_coeff_prod_le_prod_polynomial_l1_norm_height s f).trans ((Finset.prod_le_pow_card s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
    rw [← pow_mul, mul_comm]

private theorem vgt_sum_finite {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans ((Finset.sup_le fun i hi => (h i hi).1).trans (Nat.le_add_right _ _)),
    ?_⟩
  show mv_polynomial_coefficient_sum_abs _ ≤ _
  refine (mv_polynomial_l1_norm_finset_sum_le s f).trans ((Finset.sum_le_card_nsmul s _ (2 ^ g) fun i hi => (h i hi).2).trans ?_)
  rw [smul_eq_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

private theorem degree_bound_rename_injective {σ τ : Type} {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show mv_polynomial_coefficient_sum_abs _ ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, mv_polynomial_l1_norm_monomial]

private theorem monomial_approximable {ι : Type} [Fintype ι] {d g : ℕ} (β : ι → Fin d) (hι : Fintype.card ι ≤ g) :
    main_estimates_and_descent (g * d) (∏ l, X l ^ (β l : ℕ) : MvPolynomial ι ℤ) := by
  have h := mv_poly_degree_prod (g := d) Finset.univ (fun l => (X l ^ (β l : ℕ) : MvPolynomial ι ℤ)) fun l _ => by
    refine ⟨(totalDegree_X_pow l _).le.trans (β l).2.le, ?_⟩
    show mv_polynomial_coefficient_sum_abs _ ≤ _
    rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial]
    simpa using Nat.one_le_two_pow
  exact integrality_degree_monotone_polynomial_homogenization_lift (Nat.mul_le_mul_right _ (by simpa using hι)) h

private theorem one_has_property {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show mv_polynomial_coefficient_sum_abs _ ≤ _
  rw [max_coeff_one_polynomial_l1_norm_height]
  exact Nat.one_le_two_pow

private theorem G_exceeds_identity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    _ ≤ G b := hG.2 b

private theorem chain_antitone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y b : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y + x ^ y + x + y ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : x ^ y ≤ (b + 2) ^ b :=
    (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) hy)
  have h3 : x * y ≤ b * b := Nat.mul_le_mul hx hy
  have h2 : 1 ≤ (b + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  generalize (b + 2) ^ b = P at h1 h2 ⊢
  nlinarith

private theorem maximal_algebraically_independent_subset {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (w : ι → K) : ∃ S : Finset ι, AlgebraicIndependent ℚ (fun s : S => w s) ∧
      ∀ l, ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (w l) fun s : S => w s) := by
  classical
  have h0 : (∅ : Finset ι) ∈ Finset.univ.filter fun S : Finset ι => AlgebraicIndependent ℚ (fun s : S => w s) := by
    have _ : IsEmpty (∅ : Finset ι) := ⟨fun s => Finset.notMem_empty _ s.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h0⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun l hl => ?_⟩
  by_cases h_large_prime : l ∈ S
  · exact Option.some_ne_none (⟨l, h_large_prime⟩ : S) (hl.injective (a₁ := some ⟨l, h_large_prime⟩) (a₂ := none) rfl)
  · have h_algebraic_indep : AlgebraicIndependent ℚ (fun s : (insert l S : Finset ι) => w s) := by
      have := (algebraicIndependent_equiv (Finset.subtypeInsertEquivOption h_large_prime)).mpr hl
      convert this using 1
      funext y
      by_cases hy : (y : ι) = l
      · simp [Finset.subtypeInsertEquivOption, hy]
      · simp [Finset.subtypeInsertEquivOption, hy]
    have := hmax (insert l S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_algebraic_indep⟩)
    rw [Finset.card_insert_of_notMem h_large_prime] at this
    omega

private theorem aeval_in_ring_generated {K σ : Type} [Field K] [CharZero K] (v : σ → K) (P : MvPolynomial σ ℤ) :
    aeval v P ∈ gen v := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

private theorem option_eval2_eq_aeval {K σ : Type} [CommRing K] (a : K) (v : σ → K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval v).toRingHom a = aeval (fun o : Option σ => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq =>
    simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢
    simp [hp, hq]
  | mul_X p o hp =>
    simp only [AlgHom.toRingHom_eq_coe] at hp ⊢
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_injective_for_algebraically_independent_bounded_complexity_framework {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (boolean_component_weight : AlgebraicIndependent ℚ v) : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K) := by
  intro p q h
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply boolean_component_weight
  rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_map_algebraMap]
  exact h

private theorem algebraic_dependence_gives_polynomial_relation {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (boolean_component_weight : AlgebraicIndependent ℚ v) {a : K} {d : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (hd : H.totalDegree ≤ d) (he : aeval (fun o : Option σ => o.elim a v) H = 0) :
    ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ gen v) ∧ a ^ n = ∑ i ∈ Finset.range n, e i * a ^ i := by
  set q := optionEquivLeft ℤ σ H with hq
  have zero_character_bounded_denominator : q ≠ 0 := by
    rw [hq, Ne, EmbeddingLike.map_eq_zero_iff]
    exact hH
  set c := aeval v q.leadingCoeff with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hc, ← map_zero (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K)] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr zero_character_bounded_denominator (aeval_injective_for_algebraically_independent_bounded_complexity_framework boolean_component_weight h0)
  refine ⟨q.natDegree, ?_, fun i => -aeval v (q.coeff i) / c, fun i => ?_, ?_⟩
  · rw [hq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hd
  · exact div_mem (neg_mem (aeval_in_ring_generated v _)) (aeval_in_ring_generated v _)
  · have h0 := option_eval2_eq_aeval a v H
    rw [he, ← hq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    have hs : ∑ i ∈ Finset.range q.natDegree, aeval v (q.coeff i) * a ^ i = -(c * a ^ q.natDegree) :=
      eq_neg_of_add_eq_zero_left h0
    rw [Finset.sum_congr rfl fun i _ => show -aeval v (q.coeff i) / c * a ^ i =
      aeval v (q.coeff i) * a ^ i * (-c⁻¹) by ring, ← Finset.sum_mul, hs]
    field_simp

private theorem power_product_in_span_of_bounded_monomials {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (L : IntermediateField ℚ K)
    (w : ι → K) (d : ℕ)
    (hw : ∀ l, ∃ n ≤ d, ∃ e : ℕ → K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i)
    (α : ι → ℕ) :
    ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) := by
  suffices h : ∀ s, ∀ α : ι → ℕ, ∑ l, α l = s →
      ∏ l, w l ^ α l ∈ Submodule.span L (Set.range fun β : ι → Fin d => ∏ l, w l ^ (β l : ℕ)) from h _ α rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro α hs
  by_cases hα : ∀ l, α l < d
  · exact Submodule.subset_span ⟨fun l => ⟨α l, hα l⟩, rfl⟩
  push Not at hα
  obtain ⟨l, hl⟩ := hα
  obtain ⟨n, hn, e, h_cast_ne_zero, he⟩ := hw l
  have H_product_rule : ∀ i, ∏ k, w k ^ Function.update α l (α l - n + i) k =
      w l ^ (α l - n + i) * ∏ k ∈ Finset.univ.erase l, w k ^ α k := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsplit : w l ^ α l = w l ^ (α l - n) * w l ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (hn.trans hl)]
  have key : ∏ k, w k ^ α k =
      ∑ i ∈ Finset.range n, e i * ∏ k, w k ^ Function.update α l (α l - n + i) k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hsplit, he, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [H_product_rule, pow_add]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hlt : ∑ k, Function.update α l (α l - n + i) k < s := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ l), ← hs,
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) α]
    have := Finset.mem_range.mp hi
    omega
  have hmem := ih _ hlt _ rfl
  have := Submodule.smul_mem _ (⟨e i, h_cast_ne_zero i⟩ : L) hmem
  rwa [Algebra.smul_def] at this

private theorem algebraic_elements_in_adjoin_are_algebraic {K ι : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) (w : ι → K)
    (hL : ∀ l, IsAlgebraic L (w l)) {x : K} (hx : x ∈ gen w) :
    x ∈ Algebra.adjoin L (Set.range w) ∧ IsAlgebraic L x := by
  have h1 : x ∈ IntermediateField.adjoin L (Set.range w) := by
    have : gen w ≤ (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (Set.range w))
    exact this hx
  refine ⟨?_, ?_⟩
  · rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨l, rfl⟩; exact hL l)]
    exact h1
  · have := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range w)
      (by rintro _ ⟨l, rfl⟩; exact (hL l).isIntegral)
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, h1⟩ : IntermediateField.adjoin L (Set.range w))).algHom
      (IntermediateField.val _)

private theorem adjoin_in_submodule_if_monomials_in {K ι : Type} [Field K] [CharZero K] [Fintype ι] (L : IntermediateField ℚ K) (w : ι → K) (V : Submodule L K)
    (hV : ∀ α : ι → ℕ, ∏ l, w l ^ α l ∈ V) {x : K} (hx : x ∈ Algebra.adjoin L (Set.range w)) : x ∈ V := by
  classical
  have h3 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin L (Set.range w)) := hx
  rw [Algebra.adjoin_eq_span] at h3
  refine Submodule.span_le.mpr ?_ h3
  intro z hz
  have : ∃ α : ι → ℕ, z = ∏ l, w l ^ α l := by
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨l, rfl⟩ := hz
      exact ⟨Pi.single l 1, by simp [Pi.single_apply, pow_ite]⟩
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨α, rfl⟩ := ha
      obtain ⟨β, rfl⟩ := hb
      exact ⟨α + β, by simp [pow_add, Finset.prod_mul_distrib]⟩
  obtain ⟨α, rfl⟩ := this
  exact hV α

theorem main_theorem_instance_2 : lift_preserves_prop_h_bounded_complexity_framework_3 := by
  intro G G' hL hR hD q_diagonal_mul_b hSA E g ι _ w x hw hx hxw
  classical
  have hG := hL.1
  obtain ⟨S, hS, not_indep_x⟩ := maximal_algebraically_independent_subset w
  let E' : alg_indep_data_algebraic_independence_bounding := ⟨E.K, S, fun s => w s, hS⟩
  let L : IntermediateField ℚ E.K := gen fun s : S => w s
  have h_card_sum_2 : Fintype.card S ≤ g := by
    rw [Fintype.card_coe]
    exact S.card_le_univ.trans hw.2.1
  have hrel : ∀ a : E.K, bounded_dependence_with_constant g E.y a →
      ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim a fun s : S => w s) →
      bounded_dependence_with_constant (G (g + 1)) (fun s : S => w s) a := by
    intro a ha hna
    refine hD E (g + 1) (Option S) _ ⟨hw.1.trans (Nat.le_succ g), ?_, fun o => ?_⟩ hna
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none => exact property_monotone_degree_transcendence_basis_existence_3_3 (Nat.le_succ g) ha
      | some s => exact property_monotone_degree_transcendence_basis_existence_3_3 (Nat.le_succ g) (hw.2.2 s)
  have hwl : ∀ l, bounded_dependence_with_constant (G (g + 1)) (fun s : S => w s) (w l) := fun l => hrel _ (hw.2.2 l) (not_indep_x l)
  have halg : ∀ l, IsAlgebraic L (w l) := by
    intro l
    have h := mt (hS.option_iff_transcendental (w l)).mpr (not_indep_x l)
    rw [← IntermediateField.transcendental_adjoin_iff] at h
    exact not_not.mp h
  set d := G (g + 1)
  have house_pow_le_pow_house : ∀ l, ∃ n ≤ d, ∃ e : ℕ → E.K, (∀ i, e i ∈ L) ∧ w l ^ n = ∑ i ∈ Finset.range n, e i * w l ^ i := by
    intro l
    obtain ⟨H, hH, hb, he⟩ := hwl l
    exact algebraic_dependence_gives_polynomial_relation hS hH hb.1 he
  let m : (ι → Fin d) → E.K := fun β => ∏ l, w l ^ (β l : ℕ)
  obtain ⟨h_alg_in_adjoin, gen_is_alg⟩ := algebraic_elements_in_adjoin_are_algebraic L w halg hxw
  have x_in_span : x ∈ Submodule.span L (Set.range m) :=
    adjoin_in_submodule_if_monomials_in L w _ (power_product_in_span_of_bounded_monomials L w d house_pow_le_pow_house) h_alg_in_adjoin
  have hxs : bounded_dependence_with_constant d (fun s : S => w s) x := hrel x hx fun h =>
    (IntermediateField.transcendental_adjoin_iff.mpr ((hS.option_iff_transcendental x).mp h)) gen_is_alg
  have hgd : g + 1 < d := G_exceeds_identity hG _
  set g2 := d * g + d ^ g + d + g with hg2
  have hm : ∀ β, bounded_dependence_with_constant (G g2) (fun s : S => w s) (m β) := by
    intro β
    refine (hR E' g2 ι).1 w (m β) (fun l => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (hwl l))
      ⟨∏ l, X l ^ (β l : ℕ), 1, integrality_degree_monotone_polynomial_homogenization_lift ?_ (monomial_approximable β hw.2.1), one_has_property g2, by simp, by simp [m]⟩
    rw [hg2, mul_comm g d]
    omega
  set eta2_over_eta3_cubed := G g2 with hg3
  have h23 : g2 < eta2_over_eta3_cubed := G_exceeds_identity hG _
  have hN : Fintype.card (ι → Fin d) ≤ g2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have := Nat.pow_le_pow_right (show 0 < d by omega) hw.2.1
    omega
  have bounded_submodule_family : E'.good_tuple_structure_truncated_gauge_approximation eta2_over_eta3_cubed m := ⟨by show Fintype.card S ≤ eta2_over_eta3_cubed; omega, by omega, hm⟩
  obtain ⟨c, hc, hxc⟩ := hSA E' eta2_over_eta3_cubed L (ι → Fin d) m x
    (fun s => IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩) bounded_submodule_family (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hxs) x_in_span
  set analytic_zeta_polynomial_dependence_result := G eta2_over_eta3_cubed with h_g4_le_a
  have im_lower_bound_relaxation : eta2_over_eta3_cubed < analytic_zeta_polynomial_dependence_result := G_exceeds_identity hG _
  have hq : ∀ β, bounded_rational_expression (G analytic_zeta_polynomial_dependence_result) (fun s : S => w s) (c β) := fun β =>
    q_diagonal_mul_b E' analytic_zeta_polynomial_dependence_result (c β) (by show Fintype.card S ≤ analytic_zeta_polynomial_dependence_result; omega) (hc β).1 (hc β).2
  choose a b hab using hq
  set integer_null_vector_existence_result := G analytic_zeta_polynomial_dependence_result with entropy_bound_2
  set N := Fintype.card (ι → Fin d) with card_def_2
  have hA : main_estimates_and_descent (integer_null_vector_existence_result + N * integer_null_vector_existence_result + g * d + N) (∑ β, (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) := by
    have := vgt_sum_finite (g := integer_null_vector_existence_result + N * integer_null_vector_existence_result + g * d) Finset.univ (fun β : ι → Fin d => (rename Subtype.val (a β) *
      ∏ β' ∈ Finset.univ.erase β, rename Subtype.val (b β')) * ∏ l, X l ^ (β l : ℕ)) fun β _ => by
      refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (degree_bound_rename_injective _ (hab β).1)
        (mv_poly_degree_prod _ _ fun β' _ => degree_bound_rename_injective _ (hab β').2.1)) (monomial_approximable β hw.2.1))
      have : (Finset.univ.erase β).card ≤ N := (Finset.card_erase_le).trans (by simp [card_def_2])
      have := Nat.mul_le_mul_right integer_null_vector_existence_result this
      omega
    simpa [card_def_2] using this
  have hB : main_estimates_and_descent (N * integer_null_vector_existence_result) (∏ β, rename Subtype.val (b β)) := by
    simpa [card_def_2] using mv_poly_degree_prod Finset.univ _ fun β _ => degree_bound_rename_injective Subtype.val (hab β).2.1
  have h1 : g + 1 ≤ G g := G_exceeds_identity hG g
  have d_le_b : d ≤ G (G g) := hG.1 h1
  have hgB : g ≤ G (G g) := (Nat.le_succ g).trans (h1.trans (G_exceeds_identity hG _).le)
  have h2 : g2 ≤ G (G (G g)) := by
    have := chain_antitone hG d_le_b hgB
    rw [hg2]
    omega
  have h3 : eta2_over_eta3_cubed ≤ G (G (G (G g))) := hG.1 h2
  have h4 : analytic_zeta_polynomial_dependence_result ≤ G (G (G (G (G g)))) := hG.1 h3
  have h5 : integer_null_vector_existence_result ≤ G (G (G (G (G (G g))))) := hG.1 h4
  set B := G (G (G (G (G (G g)))))
  have h2B : g2 ≤ B := by
    have := G_exceeds_identity hG (G (G (G (G (G g)))))
    have := G_exceeds_identity hG (G (G (G (G g))))
    have := G_exceeds_identity hG (G (G (G g)))
    omega
  have hT : integer_null_vector_existence_result + N * integer_null_vector_existence_result + g * d + N ≤ G' g := by
    have reduce_polynomial_identity_to_S := chain_antitone hG (le_refl B) (le_refl B)
    have h_lin_form_bound : B ≤ B ^ B := Nat.le_self_pow (by have := G_exceeds_identity hG (G (G (G (G (G g))))); omega) B
    have h_param_bound_4 : N * integer_null_vector_existence_result ≤ B * B := Nat.mul_le_mul (by omega) h5
    have kernel_dist_bound : g * d ≤ g2 := by rw [hg2, mul_comm g d]; omega
    have h7 : G B ≤ G^[99] g := by
      have := Function.monotone_iterate_of_id_le (f := G) (fun b => (G_exceeds_identity hG b).le)
        (show 7 ≤ 99 by norm_num) g
      exact this
    have := hL.2 g
    omega
  refine ⟨_, _, integrality_degree_monotone_polynomial_homogenization_lift hT hA, integrality_degree_monotone_polynomial_homogenization_lift ((by omega : N * integer_null_vector_existence_result ≤ integer_null_vector_existence_result + N * integer_null_vector_existence_result + g * d + N).trans hT) hB,
    ?_, ?_⟩
  · simp only [map_prod, aeval_rename]
    exact Finset.prod_ne_zero_iff.mpr fun β _ => (hab β).2.2.1
  · simp only [map_sum, map_mul, map_prod, aeval_rename, map_pow, aeval_X]
    rw [hxc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hb : aeval (w ∘ Subtype.val) (b β) * c β = aeval (w ∘ Subtype.val) (a β) := (hab β).2.2.2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β), ← hb]
    simp only [m]
    ring

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
