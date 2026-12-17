module
public import Proofs.algebraic_independence_bounding

public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
open MvPolynomial

section Bounded
variable {σ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_abs_coeffs_over_superset_bounded_complexity_framework {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework (support_add (p := P) (q := Q)),
    sum_abs_coeffs_over_superset_bounded_complexity_framework (Finset.subset_union_left (s₂ := Q.support)),
    sum_abs_coeffs_over_superset_bounded_complexity_framework (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem height_monomial_le_coeff_natAbs (m : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem sum_le_algebraic_independence_bounding {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem height_mul_le_mul_height (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q)
      = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_algebraic_independence_bounding _ _).trans <| Finset.sum_le_sum fun a _ => (sum_le_algebraic_independence_bounding _ _).trans
          (Finset.sum_le_sum fun b _ => (height_monomial_le_coeff_natAbs _ _).le)
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
        simp only [sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum, Int.natAbs_mul]

private theorem constant_one_genericity (a : ℕ) : bounded_height_number_field_structure a (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  exact (height_monomial_le_coeff_natAbs 0 1).trans_le Nat.one_le_two_pow

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem valuation_mul_ball_containment_transcendence {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure a P)
    (hQ : bounded_height_number_field_structure b Q) :
    bounded_height_number_field_structure (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (height_mul_le_mul_height P Q).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 a b).symm)⟩

private theorem height_finset_prod_number_field_approximation_and_witt_vectors {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, bounded_height_number_field_structure a (f j)) : bounded_height_number_field_structure (s.card * a) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_one_genericity (σ := σ) 0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, add_comm]
    exact valuation_mul_ball_containment_transcendence (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem height_finset_sum_number_field_approximation_and_witt_vectors {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, bounded_height_number_field_structure a (f j)) : bounded_height_number_field_structure (a + s.card) (∑ j ∈ s, f j) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun j hj => (h j hj).1.trans
    (Nat.le_add_right a _)), (sum_le_algebraic_independence_bounding s f).trans ?_⟩
  calc ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) ≤ s.card * 2 ^ a :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
    _ ≤ 2 ^ s.card * 2 ^ a := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (a + s.card) := by rw [pow_add, mul_comm]

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure a P) : bounded_height_number_field_structure a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem monomial_genericity {a : ℕ} (i : σ) {k : ℕ} (hk : k ≤ a) :
    bounded_height_number_field_structure a (X i ^ k : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact hk, ?_⟩
  rw [X_pow_eq_monomial]
  exact (height_monomial_le_coeff_natAbs _ _).trans_le (Nat.one_le_two_pow)


end Bounded

section derivation_extension_lattice_reduction

private theorem exists_alg_indep_finset_with_adjoin {K ι : Type} [Field K] [CharZero K] [Finite ι] (w : ι → K) :
    ∃ s : Finset ι, AlgebraicIndependent ℚ (fun i : s => w i) ∧
      ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : s => w i)) (w l) := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι => AlgebraicIndepOn ℚ w ↑s
  have hT : ∀ s : Finset ι, s ∈ T ↔ AlgebraicIndepOn ℚ w ↑s := by simp [T]
  have h0 : (∅ : Finset ι) ∈ T := by
    rw [hT]
    simpa [AlgebraicIndepOn] using (algebraicIndependent_empty_iff ℚ K).2 (algebraMap ℚ K).injective
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T Finset.card ⟨∅, h0⟩
  have hs' : AlgebraicIndepOn ℚ w (s : Set ι) := (hT s).1 hs
  refine ⟨s, hs', fun l => ?_⟩
  by_contra h
  by_cases hl : l ∈ s
  · exact h (isAlgebraic_algebraMap (⟨w l, Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range fun i : s => w i)))
  · have hi : AlgebraicIndepOn ℚ w (insert l (s : Set ι)) :=
      hs'.insert (by rwa [Set.image_eq_range])
    have := hmax (insert l s) ((hT _).2 (by simpa using hi))
    rw [Finset.card_insert_of_notMem hl] at this
    omega

private theorem integral_element_degree_bound_bounded_complexity_framework {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (frame_derivative_formula : AlgebraicIndependent ℚ v) {a : K} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (ha : aeval (fun o : Option σ => o.elim a v) H = 0) :
    IsIntegral (gen v) a ∧ (minpoly (gen v) a).natDegree ≤ H.totalDegree := by
  let φ : MvPolynomial σ ℤ →+* gen v :=
    (aeval (R := ℤ) fun i =>
      (⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩ : gen v)).toRingHom
  have complex_sign_to_zmod2 : ∀ p, ((φ p : gen v) : K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on <;> simp_all [φ]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have morphism_evaluation_at_points : AlgebraicIndependent ℤ v := frame_derivative_formula.restrictScalars (algebraMap ℤ ℚ).injective_int
    apply morphism_evaluation_at_points
    simpa [complex_sign_to_zmod2] using congrArg Subtype.val hpq
  set p := (optionEquivLeft ℤ σ H).map φ
  have hp0 : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff hφ).2 ((optionEquivLeft ℤ σ).injective.ne (by simpa using hH))
  have hpa : Polynomial.aeval a p = 0 := by
    rw [← ha]
    clear ha hp0 hH
    induction H using MvPolynomial.induction_on with
    | C r => simp [p]
    | add P Q hP hQ => simp_all [p]
    | mul_X P o hP => cases o <;> simp_all [p, optionEquivLeft_X_none, optionEquivLeft_X_some]
  refine ⟨IsAlgebraic.isIntegral (show IsAlgebraic (gen v) a from ⟨p, hp0, hpa⟩), ?_⟩
  calc (minpoly (gen v) a).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hp0 hpa)
    _ ≤ (optionEquivLeft ℤ σ H).natDegree := Polynomial.natDegree_map_le
    _ ≤ H.totalDegree := by rw [natDegree_optionEquivLeft]; exact degreeOf_le_totalDegree H none

private theorem adjoin_in_span_of_monomials {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) {D : ℕ} (hD : 0 < D)
    (hw : ∀ l, IsIntegral F (w l) ∧ (minpoly F (w l)).natDegree ≤ D) {a : K}
    (ha : a ∈ Algebra.adjoin F (Set.range w)) :
    a ∈ Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ)) := by
  classical
  set S := Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ))
  have house_pow_le_pow_house : ∀ l n (α : ι → Fin D), w l ^ n * ∏ k ∈ Finset.univ.erase l, w k ^ (α k : ℕ) ∈ S := by
    intro l n α
    set q := minpoly F (w l)
    have hlt : (Polynomial.X ^ n %ₘ q).natDegree < D :=
      (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic (hw l).1) (minpoly.ne_one _ _)).trans_le
        (hw l).2
    have hn : w l ^ n = Polynomial.aeval (w l) (Polynomial.X ^ n %ₘ q) := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F (w l))]; simp
    rw [hn, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_range]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update α l i, ?_⟩)
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hmul : ∀ l, ∀ b ∈ S, w l * b ∈ S := by
    intro l b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨α, rfl⟩ := hb
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, ← pow_succ']
      exact house_pow_le_pow_house l _ α
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
  have cubic_diophantine_bound_for_helper_fn : ∀ b ∈ S, a * b ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmul l
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact S.smul_mem r hb
    | add x y _ _ hx hy => intro b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy b hb)
  have h1 : (1 : K) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hD⟩, by simp⟩
  simpa using cubic_diophantine_bound_for_helper_fn 1 h1

end derivation_extension_lattice_reduction

section approximation_condition_weighted_triple_approximation

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, h0⟩

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x :=
  let ⟨a, b, ha, hb, h0, h1⟩ := hx
  ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, h0, h1⟩

private theorem injective_compose {σ τ K : Type} [CommRing K] {w : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} {g : ℕ} (hx : bounded_rational_expression g (w ∘ f) x) :
    bounded_rational_expression g w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := hx
  exact ⟨rename f a, rename f b, height_rename_injective_number_field_approximation_and_witt_vectors hf ha, height_rename_injective_number_field_approximation_and_witt_vectors hf hb,
    by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩

private theorem approx_sum_bound {ι μ K : Type} [Field K] [Fintype μ] {w : ι → K} {e d : ℕ}
    (c : μ → K) (m : μ → MvPolynomial ι ℤ) (hc : ∀ j, bounded_rational_expression e w (c j))
    (hm : ∀ j, bounded_height_number_field_structure d (m j)) :
    bounded_rational_expression (e + e * Fintype.card μ + d + Fintype.card μ) w (∑ j, c j * aeval w (m j)) := by
  classical
  choose a b ha hb h0 h1 using hc
  have H_product_rule : ∀ s : Finset μ, bounded_height_number_field_structure (e * Fintype.card μ) (∏ k ∈ s, b k) := fun s =>
    poly_degree_monotone_algebraic_independence_bounding ((Nat.mul_le_mul_right e (Finset.card_le_univ s)).trans_eq (mul_comm _ _))
      (height_finset_prod_number_field_approximation_and_witt_vectors _ _ fun k _ => hb k)
  refine ⟨∑ j, a j * (∏ k ∈ Finset.univ.erase j, b k) * m j, ∏ j, b j, ?_, ?_, ?_, ?_⟩
  · exact poly_degree_monotone_algebraic_independence_bounding (by rw [Finset.card_univ])
      (height_finset_sum_number_field_approximation_and_witt_vectors _ _ fun j _ => valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence (ha j) (H_product_rule _)) (hm j))
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (H_product_rule Finset.univ)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  · rw [map_prod, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [map_mul, map_prod]
    linear_combination (∏ k ∈ Finset.univ.erase j, aeval w (b k)) * aeval w (m j) * h1 j

private theorem grow_gt_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hG.2 b)

private theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g :=
  hG.1.monotone_iterate_of_le_map (grow_gt_id hG g).le h

private theorem iterate_bound_sum_product_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i g x y : ℕ} (hx : x ≤ G^[i] g)
    (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g ∧ x * y ≤ G^[i + 1] g ∧ x ^ y ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] g
  have house_pow_le_pow_house : x ^ y ≤ G m :=
    ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (hG.2 m)
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)
  exact ⟨by nlinarith, by nlinarith, house_pow_le_pow_house⟩

private theorem iterate_apply_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i g x : ℕ} (hx : x ≤ G^[i] g) :
    G x ≤ G^[i + 1] g ∧ x + 1 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact ⟨hG.1 hx, hx.trans_lt (grow_gt_id hG _)⟩

end approximation_condition_weighted_triple_approximation

theorem lift_preserves_prop_h_bounded_complexity_framework_2 : lift_preserves_prop_h_bounded_complexity_framework_3 := by
  intro G G' hGG' h_intro_var_49 h_intro_ctx h_exists_base theta_span_submodule E g ι _ w x hw hx hxw
  classical
  have hG := hGG'.1
  obtain ⟨s, hs, halg⟩ := exists_alg_indep_finset_with_adjoin w
  let v : s → E.K := fun i => w i
  let E' : alg_indep_data_algebraic_independence_bounding := { K := E.K, τ := s, y := v, indep := hs }
  have hcs : Fintype.card s ≤ g :=
    (Fintype.card_coe s).trans_le ((Finset.card_le_univ s).trans hw.2.1)
  have hsize : ∀ {h : ℕ} {a : E.K}, g ≤ h → bounded_dependence_with_constant h E.y a →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a → bounded_dependence_with_constant (G (h + 1)) v a := by
    intro h a hgh ha h_last_intro
    refine h_intro_ctx E (h + 1) (Option s) (fun o => o.elim a v) ⟨by linarith [hw.1], ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | i)
      · exact evaluation_divisibility_monotone (Nat.le_succ h) ha
      · exact evaluation_divisibility_monotone (by omega) (hw.2.2 i)
    · rw [hs.option_iff_transcendental]
      exact fun h => h h_last_intro
  set D := G (g + 1) with hd_def
  have total_coeff_degree : ∀ l, IsIntegral (gen v) (w l) ∧ (minpoly (gen v) (w l)).natDegree ≤ D := by
    intro l
    obtain ⟨H, hH, h_second_component_24, h_alg_indep_apply⟩ := hsize le_rfl (hw.2.2 l) (halg l)
    exact (integral_element_degree_bound_bounded_complexity_framework hs hH h_alg_indep_apply).imp_right fun h => h.trans h_second_component_24.1
  have hD : 0 < D := (Nat.zero_le _).trans_lt (grow_gt_id hG _)
  have hint : ∀ a ∈ Algebra.adjoin (gen v) (Set.range w),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a := by
    intro a ha
    have : IsIntegral (gen v) a := Algebra.adjoin_le (S := integralClosure (gen v) E.K)
      (by rintro _ ⟨l, rfl⟩; exact (total_coeff_degree l).1) ha
    exact IntermediateField.isAlgebraic_adjoin_iff.1 this.isAlgebraic
  have h_mem_adjoin_4 : x ∈ Algebra.adjoin (gen v) (Set.range w) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨l, rfl⟩; exact (total_coeff_degree l).1.isAlgebraic)]
    have hle : gen w ≤ (IntermediateField.adjoin (gen v) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin (gen v) (Set.range w))
    exact hle hxw
  let mon : (ι → Fin D) → MvPolynomial ι ℤ := fun α => ∏ l, X l ^ (α l : ℕ)
  let z : (ι → Fin D) → E.K := fun α => ∏ l, w l ^ (α l : ℕ)
  have h_nat_degree_bound_3 : ∀ α, aeval w (mon α) = z α := fun α => by simp [mon, z]
  have h_nf_structure : ∀ α, bounded_height_number_field_structure (g * D) (mon α) := fun α =>
    poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right D (by rw [Finset.card_univ]; exact hw.2.1))
      (height_finset_prod_number_field_approximation_and_witt_vectors _ _ fun l _ => monomial_genericity l (α l).2.le)
  set h2 := g * D + g with h_infimum
  have h_le_add_left : g ≤ h2 := Nat.le_add_left g _
  have h_max_lt := grow_gt_id hG h2
  have hz : ∀ α, bounded_dependence_with_constant (G (G h2 + 1)) v (z α) := by
    intro α
    refine hsize (h_le_add_left.trans h_max_lt.le) ?_ (hint _ ?_)
    · exact (h_intro_var_49 E h2 ι).1 w (z α) (fun l => evaluation_divisibility_monotone h_le_add_left (hw.2.2 l))
        ⟨mon α, 1, poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_right _ _) (h_nf_structure α), constant_one_genericity _, by simp,
          by rw [map_one, one_mul, h_nat_degree_bound_3]⟩
    · exact Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self l)) _
  set h3 := G (G h2 + 1) with obtain_last_component_2
  set h4 := h3 + D ^ g with h4_def
  have h_exceeds_bound := grow_gt_id hG (G h2 + 1)
  have h_le_3 : g ≤ h4 := by omega
  have hxv : bounded_dependence_with_constant h4 v x :=
    evaluation_divisibility_monotone ((hG.1 (by omega : g + 1 ≤ G h2 + 1)).trans (Nat.le_add_right _ _))
      (hsize le_rfl hx (hint x h_mem_adjoin_4))
  have card_fintype_bound : Fintype.card (ι → Fin D) ≤ D ^ g := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hD hw.2.1
  obtain ⟨c, hc, hxc⟩ := theta_span_submodule E' h4 (gen v) (ι → Fin D) z x
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    ⟨hcs.trans h_le_3, card_fintype_bound.trans (Nat.le_add_left _ _),
      fun α => evaluation_divisibility_monotone (Nat.le_add_right _ _) (hz α)⟩ hxv (adjoin_in_span_of_monomials w hD total_coeff_degree h_mem_adjoin_4)
  have h_exceeds_bound_2 := grow_gt_id hG h4
  have hq : ∀ α, bounded_rational_expression (G (G h4)) w (c α) := fun α =>
    injective_compose Subtype.val_injective
      (h_exists_base E' (G h4) (c α) ((hcs.trans h_le_3).trans h_exceeds_bound_2.le) (hc α).1 (hc α).2)
  have hfin := approx_sum_bound c mon hq h_nf_structure
  rw [show ∑ α, c α * aeval w (mon α) = x by simp only [h_nat_degree_bound_3]; exact hxc.symm] at hfin
  refine approx_monotone_in_bound_v2 ?_ hfin
  have up : ∀ {y i j : ℕ}, y ≤ G^[i] g → i ≤ j → y ≤ G^[j] g := fun hy hij =>
    hy.trans (iterate_monotone_in_argument hG g hij)
  have a1 : g + 1 ≤ G^[1] g := (iterate_apply_monotone hG (i := 0) le_rfl).2
  have a2 : D ≤ G^[2] g := (iterate_apply_monotone hG a1).1
  have a3 : g * D ≤ G^[3] g := (iterate_bound_sum_product_power hG (up (i := 0) le_rfl (by omega)) a2).2.1
  have h_iterate_bound_32 : D ^ g ≤ G^[3] g := (iterate_bound_sum_product_power hG a2 (up (i := 0) le_rfl (by omega))).2.2
  have a_le_t_minus_invR_times_J_with_Q : h2 ≤ G^[4] g := (iterate_bound_sum_product_power hG a3 (up (i := 0) le_rfl (by omega))).1
  have iterate_ack_four_le_ack_six : G h2 + 1 ≤ G^[6] g := (iterate_apply_monotone hG (iterate_apply_monotone hG a_le_t_minus_invR_times_J_with_Q).1).2
  have iterated_ackermann_bound_galois_descent_iterated_bounds : h4 ≤ G^[8] g := (iterate_bound_sum_product_power hG (iterate_apply_monotone hG iterate_ack_four_le_ack_six).1 (up h_iterate_bound_32 (by omega))).1
  have h_ackermann_bound : G (G h4) ≤ G^[10] g := (iterate_apply_monotone hG (iterate_apply_monotone hG iterated_ackermann_bound_galois_descent_iterated_bounds).1).1
  have linear_factor_bound_expression_positivity : Fintype.card (ι → Fin D) ≤ G^[10] g := up (card_fintype_bound.trans h_iterate_bound_32) (by omega)
  have h_pow_le_pow_2 : G (G h4) + G (G h4) * Fintype.card (ι → Fin D) ≤ G^[12] g :=
    (iterate_bound_sum_product_power hG (up h_ackermann_bound (by omega)) (iterate_bound_sum_product_power hG h_ackermann_bound linear_factor_bound_expression_positivity).2.1).1
  have h_iterate_bound_4 := (iterate_bound_sum_product_power hG h_pow_le_pow_2 (up a3 (by omega))).1
  exact ((iterate_bound_sum_product_power hG h_iterate_bound_4 (up linear_factor_bound_expression_positivity (by omega))).1.trans (iterate_monotone_in_argument hG g (by omega))).trans
    (hGG'.2 g)

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
