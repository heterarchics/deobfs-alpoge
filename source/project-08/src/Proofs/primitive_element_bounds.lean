module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial Module IntermediateField

private theorem aeval_natDegree_le_totalDegree_bounded_complexity_framework {σ R : Type} [CommRing R] (f : σ → Polynomial R)
    (hf : ∀ i, (f i).natDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval f P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (algebraMap ℤ (Polynomial R) (P.coeff d)).natDegree = 0 := by
    rw [eq_intCast]; exact Polynomial.natDegree_intCast _
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left _ (hf i)).trans (by simp))

private theorem adjoin_finrank_bound_bounded_complexity_framework {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) (B : ℕ) (hint : ∀ l, IsIntegral F (w l)) (total_coeff_degree : ∀ l, (minpoly F (w l)).natDegree ≤ B) :
    finrank F (adjoin F (Set.range w)) ≤ B ^ Fintype.card ι := by
  classical
  have key : ∀ s : Finset ι, finrank F (adjoin F (w '' s)) ≤ B ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union,
        Finset.card_insert_of_notMem ha, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
      rw [adjoin.finrank (hint a)]
      exact total_coeff_degree a
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at this

private theorem primitive_element_theorem_bounded_complexity_framework {F K ι : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) [FiniteDimensional F (adjoin F (Set.range w))] :
    ∃ n : ι → ℕ, (∀ l, n l ≤ finrank F (adjoin F (Set.range w)) ^ 2) ∧
      adjoin F (Set.range w) = F⟮∑ l, (n l : K) * w l⟯ := by
  classical
  set L := adjoin F (Set.range w) with hL
  set D := finrank F L with hd_def
  let Ω := AlgebraicClosure F
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  have hA : Fintype.card (L →ₐ[F] Ω) = D := AlgHom.card F L Ω
  let v : ι → L := fun l => ⟨w l, subset_adjoin F _ (Set.mem_range_self l)⟩
  let rule_pair_list := (Finset.univ : Finset ((L →ₐ[F] Ω) × (L →ₐ[F] Ω))).filter fun p => p.1 ≠ p.2
  let lin : (L →ₐ[F] Ω) × (L →ₐ[F] Ω) → MvPolynomial ι Ω := fun p => ∑ l, C (p.1 (v l) - p.2 (v l)) * X l
  have h_lin_nonzero : ∀ p ∈ rule_pair_list, lin p ≠ 0 := by
    intro p hp house_zero_eq_zero_house_function_and_theta_polynomials
    apply (Finset.mem_filter.1 hp).2
    apply adjoin_algHom_ext
    rintro _ ⟨l, rfl⟩
    have h := congrArg (fun q : MvPolynomial ι Ω => q.coeff (Finsupp.single l 1)) house_zero_eq_zero_house_function_and_theta_polynomials
    simp only [lin, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero] at h
    exact sub_eq_zero.1 h
  let S : ι → Finset Ω := fun _ => (Finset.range (D ^ 2 + 1)).image (Nat.cast : ℕ → Ω)
  have total_coeff_degree : ∀ l, (∏ p ∈ rule_pair_list, lin p).degreeOf l < (S l).card := by
    intro l
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have h1 : (∏ p ∈ rule_pair_list, lin p).totalDegree ≤ rule_pair_list.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
    have h2 : rule_pair_list.card ≤ D ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [Finset.card_univ, Fintype.card_prod, hA, sq]
    have := degreeOf_le_totalDegree (∏ p ∈ rule_pair_list, lin p) l
    omega
  obtain ⟨x, hxS, hxQ⟩ : ∃ x : ι → Ω, (∀ l, x l ∈ S l) ∧ eval x (∏ p ∈ rule_pair_list, lin p) ≠ 0 := by
    by_contra! h
    exact (Finset.prod_ne_zero_iff.2 h_lin_nonzero) (eq_zero_of_eval_zero_at_prod_finset _ S total_coeff_degree h)
  have hx : ∀ l, ∃ k, k ≤ D ^ 2 ∧ (k : Ω) = x l := by
    intro l
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.1 (hxS l)
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hkx⟩
  choose n hn hnx using hx
  refine ⟨n, hn, ?_⟩
  let ϑ : L := ∑ l, (n l : L) * v l
  have h_threshold_pos : (ϑ : K) = ∑ l, (n l : K) * w l := by simp [ϑ, v]
  have hdist : ∀ σ τ : L →ₐ[F] Ω, σ ≠ τ → σ ϑ ≠ τ ϑ := by
    intro σ τ kernel_nonzero heq
    have hmem : (σ, τ) ∈ rule_pair_list := Finset.mem_filter.2 ⟨Finset.mem_univ _, kernel_nonzero⟩
    have h := Finset.prod_ne_zero_iff.1 (by simpa [map_prod] using hxQ) (σ, τ) hmem
    apply h
    simp only [lin, map_sum, map_mul, eval_C, eval_X, ← hnx]
    rw [← sub_eq_zero] at heq
    rw [← heq]
    simp only [ϑ, map_sum, map_mul, map_natCast]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hint : IsIntegral F ϑ := IsIntegral.of_finite F ϑ
  have h_map_ne_bot : (minpoly F ϑ).map (algebraMap F Ω) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hinj : Function.Injective fun σ : L →ₐ[F] Ω => σ ϑ := fun σ τ h => by
    by_contra kernel_nonzero
    exact hdist σ τ kernel_nonzero h
  have hD : D ≤ (minpoly F ϑ).natDegree := by
    rw [← hA]
    calc Fintype.card (L →ₐ[F] Ω)
        = (Finset.univ.image fun σ : L →ₐ[F] Ω => σ ϑ).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((minpoly F ϑ).map (algebraMap F Ω)).roots.toFinset.card := by
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots h_map_ne_bot, Polynomial.IsRoot,
            Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      _ ≤ _ := (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have all_integral : IsIntegral F (ϑ : K) := IntermediateField.isIntegral_iff.1 hint
  have hle : F⟮(ϑ : K)⟯ ≤ L := adjoin_simple_le_iff.2 ϑ.2
  rw [← h_threshold_pos]
  refine (eq_of_le_of_finrank_le hle ?_).symm
  rw [adjoin.finrank all_integral, ← IntermediateField.minpoly_eq]
  exact hD

private theorem minpoly_degree_bound_bounded_complexity_framework_3 {G : ℕ → ℕ} (hD : exists_nonzero_deriv_poly G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) {γ ι : Type}
    [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K) (hc : E.good_tuple_structure_truncated_gauge_approximation g c) (hw : E.good_tuple_structure_truncated_gauge_approximation g w)
    (halg : ∀ l, IsAlgebraic (gen c) (w l)) (l : ι) : (minpoly (gen c) (w l)).natDegree ≤ G g := by
  have hcard : Fintype.card Unit ≤ g := by
    have := Fintype.card_pos_iff.2 ⟨l⟩
    have := hw.2.1
    rw [Fintype.card_unit]
    omega
  have hz : E.good_tuple_structure_truncated_gauge_approximation g (fun _ : Unit => w l) := ⟨hw.1, hcard, fun _ => hw.2.2 l⟩
  have hnot : ¬ AlgebraicIndependent (gen c) (fun _ : Unit => w l) := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h (halg l)
  obtain ⟨P, hPb, hP0, i, h_divides⟩ := hD E g γ Unit c (fun _ => w l) hc hz hnot
  let f : γ ⊕ Unit → Polynomial (gen c) :=
    Sum.elim (fun j => Polynomial.C ⟨c j, subset_adjoin _ _ ⟨j, rfl⟩⟩) fun _ => Polynomial.X
  have heval : ∀ R : MvPolynomial (γ ⊕ Unit) ℤ,
      Polynomial.aeval (w l) (aeval f R) = aeval (Sum.elim c fun _ => w l) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => cases j <;> simp [hp, f]
  have hderiv : ∀ R : MvPolynomial (γ ⊕ Unit) ℤ,
      Polynomial.derivative (aeval f R) = aeval f (pderiv (Sum.inr ()) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => cases j <;> simp [hp, f, Derivation.leibniz] <;> ring
  have kernel_nonzero : aeval f P ≠ 0 := by
    intro h0
    apply h_divides
    rw [← heval, ← hderiv, h0]
    simp
  have bounded_integral_power_and_root : Polynomial.aeval (w l) (aeval f P) = 0 := by rw [heval]; exact hP0
  refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ kernel_nonzero bounded_integral_power_and_root)).trans ?_
  refine (aeval_natDegree_le_totalDegree_bounded_complexity_framework f (fun j => ?_) P).trans hPb.1
  cases j <;> simp [f]

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : main_estimates_and_descent e H) :
    main_estimates_and_descent e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e' y x :=
  let ⟨H, h0, hb, hz⟩ := hx
  ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem growing_function_lower_bound_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem iterate_monotone_in_exponent_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (growing_function_lower_bound_height_bounds_transfer hG) hij b

private theorem mvpoly_coefficient_sum_bound {ι : Type} [Fintype ι] (n : ι → ℕ) (e : ℕ) (he : 1 ≤ e) (hs : ∑ l, n l ≤ 2 ^ e) :
    main_estimates_and_descent e (∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ) := by
  classical
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine le_trans ?_ hs
    have hsub : (∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ).support ⊆
        Finset.univ.image fun l => Finsupp.single l 1 := by
      intro d hd
      rw [MvPolynomial.mem_support_iff, coeff_sum] at hd
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [coeff_C_mul, coeff_X] at hk
      split_ifs at hk with h
      · exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩
      · simp at hk
    have hcoeff : ∀ l, (∑ k, C (n k : ℤ) * X k : MvPolynomial ι ℤ).coeff (Finsupp.single l 1) = n l := by
      intro l
      simp only [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc _ ≤ ∑ d ∈ Finset.univ.image (fun l => Finsupp.single l 1),
          ((∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ).coeff d).natAbs := Finset.sum_le_sum_of_subset hsub
      _ = ∑ l, n l := by
          rw [Finset.sum_image fun a _ b _ h => (Finsupp.single_left_inj one_ne_zero).1 h]
          simp only [hcoeff, Int.natAbs_natCast]

theorem main_result_63 : lift_preserves_bounded_determinant_and_limit := by
  intro G G' hGG' hR closed_under_d E g γ ι _ _ c w hc hw halg
  classical
  have hG := hGG'.1
  have total_coeff_degree := minpoly_degree_bound_bounded_complexity_framework_3 closed_under_d E g c w hc hw halg
  have hint : ∀ l, IsIntegral (gen c) (w l) := fun l => (halg l).isIntegral
  have : FiniteDimensional (gen c) (adjoin (gen c) (Set.range w)) :=
    finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
  have h_obtain_mid := adjoin_finrank_bound_bounded_complexity_framework w (G g) hint total_coeff_degree
  obtain ⟨n, hn, h_comap_eq⟩ := primitive_element_theorem_bounded_complexity_framework (F := gen c) w
  have hgB : g + 2 ≤ G g := by
    have h1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (hG.2 g)
  have h2g : 2 * g + 1 ≤ G g + 2 := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    nlinarith
  have hcard : Fintype.card ι ≤ g := hw.2.1
  have h_intro_var2_2 : finrank (gen c) (adjoin (gen c) (Set.range w)) ≤ G g ^ g :=
    h_obtain_mid.trans (Nat.pow_le_pow_right (by omega) hcard)
  have h_det_norm_lower_bound : G g ^ (2 * g + 1) ≤ G (G g) :=
    calc G g ^ (2 * g + 1) ≤ (G g + 2) ^ (2 * g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h2g
      _ ≤ G (G g) := hG.2 _
  have hsum : ∑ l, n l ≤ 2 ^ G (G g) :=
    calc ∑ l, n l ≤ ∑ _l : ι, G g ^ g * G g ^ g :=
          Finset.sum_le_sum fun l _ => (hn l).trans (by rw [sq]; exact Nat.mul_le_mul h_intro_var2_2 h_intro_var2_2)
      _ = Fintype.card ι * (G g ^ g * G g ^ g) := by simp
      _ ≤ G g * (G g ^ g * G g ^ g) := Nat.mul_le_mul_right _ (by omega)
      _ = G g ^ (2 * g + 1) := by ring
      _ ≤ G (G g) := h_det_norm_lower_bound
      _ ≤ 2 ^ G (G g) := Nat.lt_two_pow_self.le
  have h3 : G (G (G g)) ≤ G' g := by
    have := iterate_monotone_in_exponent_height_bounds_transfer hG (show 3 ≤ 99 by norm_num) g
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at this
    exact this.trans (hGG'.2 g)
  have h2 : G (G g) ≤ G' g := (growing_function_lower_bound_height_bounds_transfer hG _).trans h3
  have h_iso : G g ≤ G (G g) := growing_function_lower_bound_height_bounds_transfer hG _
  have hmem : ∀ l, w l ∈ adjoin (gen c) (Set.range w) := fun l => subset_adjoin _ _ ⟨l, rfl⟩
  have sum_in_adjoin : ∑ l, (n l : E.K) * w l ∈ adjoin (gen c) (Set.range w) :=
    sum_mem fun l _ => mul_mem (IntermediateField.natCast_mem _ _) (hmem l)
  have h_is_integral_8 : IsIntegral (gen c) (∑ l, (n l : E.K) * w l) :=
    IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite (gen c)
      (⟨_, sum_in_adjoin⟩ : adjoin (gen c) (Set.range w)))
  refine ⟨∑ l, (n l : E.K) * w l, ?_, ?_, h_is_integral_8.isAlgebraic, ?_, fun l => h_comap_eq ▸ hmem l⟩
  · exact sum_mem fun l _ => mul_mem (IntermediateField.natCast_mem _ _) (subset_adjoin _ _ ⟨l, rfl⟩)
  · have hq : bounded_rational_expression (G (G g)) w (∑ l, (n l : E.K) * w l) :=
      ⟨∑ l, C (n l : ℤ) * X l, 1, mvpoly_coefficient_sum_bound n _ (by omega) hsum,
        ⟨by simp, by rw [support_one]; simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    exact approximation_monotone_in_degree_approximation_ring_operations h3
      ((hR E (G (G g)) ι).1 w _ (fun l => approximation_monotone_in_degree_approximation_ring_operations (by omega) (hw.2.2 l)) hq)
  · rw [← adjoin.finrank h_is_integral_8, ← h_comap_eq]
    exact h_intro_var2_2.trans ((Nat.pow_le_pow_right (by omega) (by omega : g ≤ 2 * g + 1)).trans (h_det_norm_lower_bound.trans h2))

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
