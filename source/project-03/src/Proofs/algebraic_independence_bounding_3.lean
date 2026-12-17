module
public import Proofs.bounded_integral_presentation
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial

private theorem product_linear_polynomials_degree_coeff_algebraic_independence_bounding {R : Type*} [CommRing R] {ι : Type*} (L : ι → R[X]) (b : ι → R)
    (hL : ∀ i, (L i).natDegree ≤ 1) (hb : ∀ i, (L i).coeff 1 = b i) (s : Finset ι) (m : ι → ℕ) :
    (∏ i ∈ s, L i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
      (∏ i ∈ s, L i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, b i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (L j ^ m j).natDegree ≤ m j :=
      (Polynomial.natDegree_pow_le_of_le _ (hL j)).trans (by simp)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    have hc := Polynomial.coeff_pow_of_natDegree_le (m := m j) (hL j)
    rw [mul_one] at hc
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, hc, hb, ih.2]

private theorem aeval_linear_substitution_degree {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    (Q : MvPolynomial ι R) (w : ι → S) (a : ι → R) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).natDegree ≤ d ∧
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).coeff d =
        algebraMap R S (eval a (homogeneousComponent d Q)) := by
  classical
  set L : ι → S[X] := fun i =>
    Polynomial.C (algebraMap R S (a i)) * Polynomial.X + Polynomial.C (w i)
  have key := fun e : ι →₀ ℕ => product_linear_polynomials_degree_coeff_algebraic_independence_bounding L (fun i => algebraMap R S (a i))
    (fun i => Polynomial.natDegree_linear_le) (fun i => by simp [L]) e.support e
  have total_coeff_degree : ∀ e ∈ Q.support, ∑ i ∈ e.support, e i ≤ d := fun e he => (le_totalDegree he).trans hd
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simpa using (key e).1.trans (total_coeff_degree e he))
  rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [Finsupp.degree_apply] at h
    subst h
    rw [(key e).2, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    simp
  · have hlt : ∑ i ∈ e.support, e i < d :=
      lt_of_le_of_ne (total_coeff_degree e he) (by rwa [Finsupp.degree_apply] at h)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key e).1.trans_lt hlt), mul_zero]


private theorem top_homogeneous_component_nonzero_algebraic_independence_bounding {R ι : Type*} [CommRing R]
    {Q : MvPolynomial ι R} (hQ : Q ≠ 0) : homogeneousComponent Q.totalDegree Q ≠ 0 := by
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hQ)
    fun s => s.sum fun _ k => k
  intro h0
  have total_coeff_degree : e.degree = Q.totalDegree := by rw [Finsupp.degree_apply]; exact hed.symm
  have hc := congrArg (fun p : MvPolynomial ι R => p.coeff e) h0
  simp only [coeff_homogeneousComponent, total_coeff_degree, ite_true] at hc
  exact mem_support_iff.mp he (by simpa using hc)

private theorem existence_nonvanishing_point {F ι : Type*} [Field F] [CharZero F] [Finite ι]
    {Q : MvPolynomial ι F} (hQ : Q ≠ 0) : ∃ a : ι → ℕ, (∀ i, a i ≤ Q.totalDegree) ∧
      eval (fun i => (a i + 1 : F)) (homogeneousComponent Q.totalDegree Q) ≠ 0 := by
  classical
  by_contra! h
  set d := Q.totalDegree
  let S : ι → Finset F := fun _ => (Finset.range (d + 1)).image fun m : ℕ => (m + 1 : F)
  have hS : ∀ i, (S i).card = d + 1 := fun i => by
    rw [Finset.card_image_of_injective _ fun m n hmn => by simpa using hmn, Finset.card_range]
  refine top_homogeneous_component_nonzero_algebraic_independence_bounding hQ
    (eq_zero_of_eval_zero_at_prod_finset _ S (fun i => ?_) fun x hx => ?_)
  · rw [hS i, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree (homogeneousComponent d Q) i).trans
      (homogeneousComponent_isHomogeneous d Q).totalDegree_le
  · choose m hm h_deriv_on_ratfunc using fun i => Finset.mem_image.mp (hx i)
    have := h m fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))
    rwa [show x = fun i => (m i + 1 : F) from funext fun i => (h_deriv_on_ratfunc i).symm]

private theorem aeval_commutes_with_pderiv_algebraic_independence_bounding {R γ ι : Type*} [CommRing R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) (i : ι) :
    aeval (Sum.elim (fun j => C (cc j)) X) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with j | j
    · simp [hp]
    · simp only [map_mul, Derivation.leibniz, pderiv_X]
      simp [Pi.single_apply, apply_ite, hp]

private theorem aeval_totalDegree_le_algebraic_independence_bounding {R γ ι : Type*} [CommRing R] [Nontrivial R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P).totalDegree ≤
      P.totalDegree := by
  classical
  have h1 : ∀ v, (Sum.elim (fun j => C (cc j)) X v : MvPolynomial ι R).totalDegree ≤ 1 := by
    rintro (j | j)
    · simp
    · exact (totalDegree_X j).le
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun e he => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree he))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e v) (h1 v))


private theorem subalgebra_elements_integral_algebraic_independence_bounding {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A : Subalgebra F K} {x : K} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

private theorem integral_criterion_via_perturbation {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) (Q : MvPolynomial ι F) (w : ι → A) (a : ι → F) (t : K)
    (ha : eval a (homogeneousComponent Q.totalDegree Q) ≠ 0)
    (ht : aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q = 0) : IsIntegral A t := by
  set u := eval a (homogeneousComponent Q.totalDegree Q)
  set R : Polynomial A := aeval (fun i => Polynomial.C (algebraMap F A (a i)) * Polynomial.X +
    Polynomial.C (w i)) Q with r_def
  obtain ⟨total_coeff_degree, hcoeff⟩ := aeval_linear_substitution_degree Q w a le_rfl
  rw [← r_def] at total_coeff_degree hcoeff
  have hR : R.natDegree = Q.totalDegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero total_coeff_degree
    (by rw [hcoeff]; exact (map_ne_zero_iff _ (algebraMap F A).injective).mpr ha)
  refine ⟨Polynomial.C (algebraMap F A u⁻¹) * R,
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [Polynomial.leadingCoeff, hR, hcoeff, ← map_mul, inv_mul_cancel₀ ha, map_one]
  · have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval t R = aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q := by
      rw [r_def, ← AlgHom.restrictScalars_apply F, ← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f : ι → K => aeval f Q) (funext fun i => ?_)
      simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply]
      rw [add_comm]
      rfl
    rw [← Polynomial.aeval_def, map_mul, homogeneous_form_eval_diophantine_approximation_main_2, ht, mul_zero]

private theorem transitivity_integral_adjoin {F K : Type*} [Field F] [Field K] [Algebra F K]
    (B : Subalgebra F K) {s : Set K} (hs : ∀ y ∈ s, IsIntegral B y) {x : K}
    (hx : IsIntegral (Algebra.adjoin F s) x) : IsIntegral B x := by
  let C := integralClosure B K
  have hle : Algebra.adjoin F s ≤ C.restrictScalars F := Algebra.adjoin_le fun y hy => hs y hy
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : Algebra.adjoin F s →+* C := (Subalgebra.inclusion hle).toRingHom
  have hc_quotient : IsIntegral C x := ⟨p.map ψ, hp.map ψ, by rw [Polynomial.eval₂_map]; exact hpx⟩
  exact isIntegral_trans (R := B) (A := C) x hc_quotient


private theorem aeval_aeval_composition_algebraic_independence_bounding {R K γ ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (cc : γ → R) (z : ι → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) =
      aeval (Sum.elim (fun j => algebraMap R K (cc j)) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with j | j <;> simp [hp]

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, boolean_component_weight⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, boolean_component_weight⟩

private theorem approx_linear_combination_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_extra_28 : size_bound_class.inverse_and_integer_relation_preservation G)
    (E : alg_indep_data_algebraic_independence_bounding) {h m n : ℕ} {u v : E.K} (hu : bounded_dependence_with_constant h E.y u) (boolean_component_weight : bounded_dependence_with_constant h E.y v)
    (hm : m ≤ 2 ^ G h) (hn : n ≤ 2 ^ G h) : bounded_dependence_with_constant (G^[5] h) E.y (m * u - n * v) := by
  have hu1 := approx_bound_monotone_degree (hG.lower_tail_sup h).le hu
  have hv1 := approx_bound_monotone_degree (hG.lower_tail_sup h).le boolean_component_weight
  have hint : ∀ k : ℕ, k ≤ 2 ^ G h → bounded_dependence_with_constant (G (G h)) E.y (k : E.K) := fun k hk => by
    simpa using (h_extra_28 E (G h) u u hu1 hu1).2.2.2.2.2 k (by simpa using hk)
  have h_mu_bound_2 := (h_extra_28 E _ _ _ (hint m hm) (approx_bound_monotone_degree (hG.lower_tail_sup _).le hu1)).2.1
  have norm_sq_le_bound := (h_extra_28 E _ _ _ (hint n hn) (approx_bound_monotone_degree (hG.lower_tail_sup _).le hv1)).2.1
  rw [sub_eq_add_neg]
  exact (h_extra_28 E _ _ _ (approx_bound_monotone_degree (hG.lower_tail_sup _).le h_mu_bound_2) (h_extra_28 E _ _ _ norm_sq_le_bound norm_sq_le_bound).2.2.1).1



private def bounded_integer_combination_property_bounded_integral_presentation (E : alg_indep_data_algebraic_independence_bounding) {γ ι : Type} [Fintype ι] (c : γ → E.K) (z : ι → E.K)
    (e : ℕ) : Prop :=
  ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), r ≤ Fintype.card ι ∧ (∀ k i, (ℓ k i).natAbs ≤ e) ∧
    (∀ k, bounded_dependence_with_constant e E.y (∑ i, (ℓ k i : E.K) * z i)) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, (ℓ k i : E.K) * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (ℓ k i : E.K) * z i)) (z i)

private theorem height_bound_implies_bounded_combination (E : alg_indep_data_algebraic_independence_bounding) {γ ι : Type} [Fintype ι]
    (c : γ → E.K) (z : ι → E.K) {h e : ℕ} (h_le_4 : h ≤ e) (he : ι → 1 ≤ e)
    (hz : ∀ i, bounded_dependence_with_constant h E.y (z i)) (hind : AlgebraicIndependent (gen c) z) :
    bounded_integer_combination_property_bounded_integral_presentation E c z e := by
  classical
  let σ := (Fintype.equivFin ι).symm
  have hf : ∀ k, ∑ i, (((if σ k = i then 1 else 0 : ℤ)) : E.K) * z i = z (σ k) := fun k => by
    simp
  refine ⟨Fintype.card ι, fun k i => if σ k = i then 1 else 0, le_rfl, fun k i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simpa using he i
    · simp
  · simp only [hf]
    exact ⟨fun k => approx_bound_monotone_degree h_le_4 (hz (σ k)), hind.comp σ σ.injective,
      fun i => subalgebra_elements_integral_algebraic_independence_bounding (Algebra.subset_adjoin ⟨σ.symm i, by simp⟩)⟩

private theorem main_approximation_with_iterated_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_extra_28 : size_bound_class.inverse_and_integer_relation_preservation G)
    (closed_under_d : size_bound_class.exists_nonzero_deriv_poly G) (E : alg_indep_data_algebraic_independence_bounding) {γ : Type} [Fintype γ] (c : γ → E.K) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (z : ι → E.K) (h : ℕ), Fintype.card ι ≤ n → E.good_tuple_structure_truncated_gauge_approximation h c →
      E.good_tuple_structure_truncated_gauge_approximation h z → bounded_integer_combination_property_bounded_integral_presentation E c z (G^[7 * n] h) := by
  induction n with
  | zero =>
    intro ι _ z h hn _ hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact height_bound_implies_bounded_combination E c z (hG.le_iterate_self _ h) isEmptyElim hz.2.2
      algebraicIndependent_empty_type
  | succ n ih =>
    intro ι _ z h hn hc hz
    rw [show 7 * (n + 1) = 7 * n + 5 + 1 + 1 by ring]
    by_cases hind : AlgebraicIndependent (gen c) z
    · exact height_bound_implies_bounded_combination E c z (hG.le_iterate_self _ h)
        (fun _ => le_trans (by omega) (hG.iterate_G_sum_bound _ h)) hz.2.2 hind
    classical
    obtain ⟨P, hPb, hP0, i0, h_divides_2⟩ := closed_under_d E h γ ι c z hc hz hind
    let cc : γ → gen c := fun j => ⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    let Q : MvPolynomial ι (gen c) := aeval (Sum.elim (fun j => C (cc j)) X) P
    have hQz : ∀ R : MvPolynomial (γ ⊕ ι) ℤ,
        aeval z (aeval (Sum.elim (fun j => C (cc j)) X) R : MvPolynomial ι (gen c)) =
          aeval (Sum.elim c z) R := fun R => aeval_aeval_composition_algebraic_independence_bounding cc z R
    have hQ : Q ≠ 0 := fun h0 => h_divides_2 (by
      rw [← hQz, aeval_commutes_with_pderiv_algebraic_independence_bounding]
      simp [Q, h0])
    obtain ⟨a, block_sign_matrix, ha⟩ := existence_nonvanishing_point hQ
    have total_coeff_degree : Q.totalDegree ≤ G h := (aeval_totalDegree_le_algebraic_independence_bounding cc P).trans hPb.1
    have hb : ∀ i, a i + 1 ≤ 2 ^ G h := fun i =>
      (Nat.succ_le_succ ((block_sign_matrix i).trans total_coeff_degree)).trans Nat.lt_two_pow_self
    have corollary_Q : ((a i0 + 1 : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    let z' : {i // i ≠ i0} → E.K := fun i =>
      ((a i0 + 1 : ℕ) : E.K) * z i - ((a i + 1 : ℕ) : E.K) * z i0
    let A := Algebra.adjoin (gen c) (Set.range z')
    let t := z i0 / ((a i0 + 1 : ℕ) : E.K)
    have hinv : ((a i0 + 1 : ℕ) : E.K)⁻¹ ∈ A := by
      simpa using A.algebraMap_mem ((a i0 + 1 : ℕ) : gen c)⁻¹
    let w : ι → A := fun i => if hi : i = i0 then 0 else
      ⟨((a i0 + 1 : ℕ) : E.K)⁻¹ * z' ⟨i, hi⟩, A.mul_mem hinv (Algebra.subset_adjoin ⟨_, rfl⟩)⟩
    have hw : ∀ i, (w i : E.K) + algebraMap (gen c) E.K ((a i + 1 : ℕ) : gen c) * t = z i := by
      intro i
      by_cases hi : i = i0
      · subst hi
        simp [w, t]
        field_simp
      · simp [w, hi, z', t]
        field_simp
        ring
    have ht : IsIntegral A t :=
      integral_criterion_via_perturbation A Q w (fun i => ((a i + 1 : ℕ) : gen c)) t
        (by simpa using ha) (by simp_rw [hw]; rw [hQz]; exact hP0)
    have h_z_in_analytic : ∀ i, IsIntegral A (z i) := fun i => by
      rw [← hw i]
      exact (subalgebra_elements_integral_algebraic_independence_bounding (w i).2).add ((subalgebra_elements_integral_algebraic_independence_bounding (A.algebraMap_mem _)).mul ht)
    have hcard : Fintype.card {i // i ≠ i0} ≤ n :=
      Nat.lt_succ_iff.mp
        ((Fintype.card_subtype_lt (p := fun i => i ≠ i0) (x := i0) (by simp)).trans_le hn)
    have hmono := hG.le_iterate_self 5 h
    obtain ⟨r, mirror_pair_fn, hr, h_mem_prime_factors, hsize, inductive_bound_2, hint⟩ := ih _ z' (G^[5] h) hcard
      ⟨hc.1.trans hmono, hc.2.1.trans hmono, fun l => approx_bound_monotone_degree hmono (hc.2.2 l)⟩
      ⟨hz.1.trans hmono, (Fintype.card_subtype_le _).trans (hz.2.1.trans hmono),
        fun i => approx_linear_combination_bound hG h_extra_28 E (hz.2.2 i) (hz.2.2 i0) (hb i0) (hb i)⟩
    have coroot_commutes_with_other_e : G^[7 * n] (G^[5] h) = G^[7 * n + 5] h :=
      (Function.iterate_add_apply G (7 * n) 5 h).symm
    have house_pow_le_pow_house : 2 ^ G h ≤ G^[7 * n + 5] h :=
      hG.up (hG.two_pow_le_next_iterate (i := 1) (b := h) le_rfl) (by omega)
    have hmul : ∀ x : ℕ, x ≤ G^[7 * n] (G^[5] h) → x * 2 ^ G h ≤ G^[7 * n + 5 + 1] h :=
      fun x hx => hG.dual_scalar_mul_le (hx.trans coroot_commutes_with_other_e.le) house_pow_le_pow_house
    have h_card_bound_54 : Fintype.card {i // i ≠ i0} ≤ G^[7 * n + 5 + 1] h :=
      ((Fintype.card_subtype_le _).trans hz.2.1).trans (hG.le_iterate_self _ h)
    let ℓ : Fin r → ι → ℤ := fun k i => if hi : i = i0 then
        -∑ j : {i // i ≠ i0}, mirror_pair_fn k j * ((a j + 1 : ℕ) : ℤ)
      else mirror_pair_fn k ⟨i, hi⟩ * ((a i0 + 1 : ℕ) : ℤ)
    have h0 : ∀ k, ℓ k i0 = -∑ j : {i // i ≠ i0}, mirror_pair_fn k j * ((a j + 1 : ℕ) : ℤ) :=
      fun k => by simp [ℓ]
    have h1 : ∀ k (j : {i // i ≠ i0}), ℓ k j = mirror_pair_fn k j * ((a i0 + 1 : ℕ) : ℤ) :=
      fun k j => by simp [ℓ, j.2]
    have hf : ∀ k, ∑ i, (ℓ k i : E.K) * z i = ∑ j, (mirror_pair_fn k j : E.K) * z' j := by
      intro k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, h0, Int.cast_neg, Int.cast_sum, neg_mul,
        Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1]
      simp only [z']
      push_cast
      ring
    have weighted_monomial_function : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ j, (mirror_pair_fn k j : E.K) * z' j :=
      funext hf
    have hℓ : ∀ k i, (ℓ k i).natAbs ≤ G^[7 * n + 5 + 1 + 1] h := by
      intro k i
      by_cases kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = i0
      · subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        rw [h0, Int.natAbs_neg]
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ j, (mirror_pair_fn k j * ((a j + 1 : ℕ) : ℤ)).natAbs
            ≤ ∑ _j : {j // j ≠ i}, G^[7 * n] (G^[5] h) * 2 ^ G h :=
              Finset.sum_le_sum fun j _ => by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.mul_le_mul (h_mem_prime_factors k j) (hb j)
          _ = Fintype.card {j // j ≠ i} * (G^[7 * n] (G^[5] h) * 2 ^ G h) := by simp
          _ ≤ G^[7 * n + 5 + 1 + 1] h := hG.dual_scalar_mul_le h_card_bound_54 (hmul _ le_rfl)
      · rw [show ℓ k i = mirror_pair_fn k ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ * ((a i0 + 1 : ℕ) : ℤ) by simp [ℓ, kernel_preservation_bounded_height_polynomials_and_eigenform_exi],
          Int.natAbs_mul, Int.natAbs_natCast]
        exact hG.up ((Nat.mul_le_mul_left _ (hb i0)).trans (hmul _ (h_mem_prime_factors k _))) (by omega)
    have hle : G^[7 * n] (G^[5] h) ≤ G^[7 * n + 5 + 1 + 1] h :=
      coroot_commutes_with_other_e.le.trans (hG.lift_iterate_monotone (by omega) le_rfl)
    refine ⟨r, ℓ, hr.trans (Fintype.card_subtype_le _), hℓ, fun k => ?_, ?_, fun i => ?_⟩
    · rw [hf k]
      exact approx_bound_monotone_degree hle (hsize k)
    · rw [weighted_monomial_function]
      exact inductive_bound_2
    · rw [weighted_monomial_function]
      exact transitivity_integral_adjoin _ (by rintro _ ⟨j, rfl⟩; exact hint j) (h_z_in_analytic i)

theorem trivial_main_statement : lift_preserves_independence_bounded_integral_presentation := by
  intro G G' left_kernel_of_one_minus_eps h_extra_28 closed_under_d E g γ ι _ _ c z hc hz
  have hG := left_kernel_of_one_minus_eps.1
  obtain ⟨r, ℓ, hr, hℓ, hsize, hind, hint⟩ :=
    main_approximation_with_iterated_growth hG h_extra_28 closed_under_d E c (Fintype.card ι) ι z g le_rfl hc hz
  have h7 : 7 * Fintype.card ι ≤ G^[99] g :=
    calc 7 * Fintype.card ι ≤ 7 * g := Nat.mul_le_mul_left 7 hz.2.1
      _ ≤ (g + 2) ^ 2 := by
        have : (0 : ℤ) ≤ ((g : ℤ) - 2) ^ 2 := sq_nonneg _
        zify
        nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
      _ ≤ G^[99] g := hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  have hbound : G^[7 * Fintype.card ι] g ≤ G' g :=
    (hG.lift_iterate_monotone h7 le_rfl).trans (by simpa [iterated_99_composition] using left_kernel_of_one_minus_eps.2 g)
  have hg : g ≤ G' g := (hG.le_iterate_self _ g).trans hbound
  refine ⟨r, ℓ, fun k i => (hℓ k i).trans hbound,
    ⟨hc.1.trans hg, ?_, fun k => approx_bound_monotone_degree hbound (hsize k)⟩, hind, hint⟩
  rw [Fintype.card_fin]
  exact hr.trans (hz.2.1.trans hg)

end bounded_height_framework.bounded_integral_presentation
