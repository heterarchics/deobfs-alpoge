module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
open MvPolynomial Matrix

variable {σ τ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem neg_algebraic_independence_bounding (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework, support_neg, Int.natAbs_neg]

private theorem height_monomial_le_coeff_natAbs (m : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_algebraic_independence_bounding {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [sum_abs_coeffs_bounded_complexity_framework]) fun j s hj ih => ?_
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem height_mul_le_mul_height (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q)
      = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_algebraic_independence_bounding _ _).trans <| Finset.sum_le_sum fun a _ => (sum_le_algebraic_independence_bounding _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => height_monomial_le_coeff_natAbs _ _))
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
        unfold sum_abs_coeffs_bounded_complexity_framework
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem weight_rename_injective {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (rename f P) = sum_abs_coeffs_bounded_complexity_framework P := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
    Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

private theorem coeff_optionEquivLeft_weight_bound (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework ((optionEquivLeft ℤ τ P).coeff k) ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  classical
  have hc : ∀ m, ((optionEquivLeft ℤ τ P).coeff k).coeff m = P.coeff (m.optionElim k) := by
    intro m
    rw [← optionEquivLeft_coeff_some_coeff_none, Finsupp.optionElim_apply_none,
      Finsupp.some_optionElim]
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [Finset.sum_congr rfl fun m _ => congrArg Int.natAbs (hc m), ← Finset.sum_image
    (f := fun n => (P.coeff n).natAbs) (g := fun m : τ →₀ ℕ => m.optionElim k) fun m _ m' _ h => by
      simpa using congrArg Finsupp.some h]
  refine Finset.sum_le_sum_of_subset fun n hn => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  exact (mem_support_coeff_optionEquivLeft (R := ℤ)).mp hm

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (h : g ≤ g') :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem valuation_neg_ball_containment_transcendence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (neg_algebraic_independence_bounding P).le.trans hP.2⟩

private theorem height_bound_addition_bound_increases {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) :
    bounded_height_number_field_structure (g + 1) (P + Q) :=
  ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors P Q).trans (by
      rw [pow_succ]; have := hP.2; have := hQ.2; unfold sum_abs_coeffs_bounded_complexity_framework; omega)⟩

private theorem valuation_mul_ball_containment_transcendence {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (height_mul_le_mul_height P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem zero_polynomial_satisfies_property (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) := by
  simp [bounded_height_number_field_structure]

private theorem height_constant_number_field_approximation_and_witt_vectors {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    bounded_height_number_field_structure g (C m : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le g), by
    change sum_abs_coeffs_bounded_complexity_framework _ ≤ _; rw [C_apply]; exact (height_monomial_le_coeff_natAbs 0 m).le.trans hm⟩

private theorem degree_of_variable (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by change sum_abs_coeffs_bounded_complexity_framework _ ≤ _; rw [X, height_monomial_le_coeff_natAbs]; simp⟩

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (weight_rename_injective hf P).le.trans hP.2⟩

private theorem height_finset_prod_le_number_field_approximation_and_witt_vectors {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∏ j ∈ s, f j) ≤ ∏ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s ?_ fun j s hj ih => ?_
  · rw [Finset.prod_empty, Finset.prod_empty, ← C_1, C_apply, height_monomial_le_coeff_natAbs]; rfl
  · rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (height_mul_le_mul_height _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem height_finset_prod_number_field_approximation_and_witt_vectors {ι : Type} {D : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_structure D (f i)) : bounded_height_number_field_structure (s.card * D) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (height_finset_prod_le_number_field_approximation_and_witt_vectors s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ D fun i hi => (hf i hi).1
  · rw [pow_mul', ← Finset.prod_const]
    exact Finset.prod_le_prod fun i hi => (hf i hi).2

private theorem gheight_matrix_det {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, bounded_height_number_field_structure D (M i j)) :
    bounded_height_number_field_structure (Fintype.card ι * Fintype.card ι + D * Fintype.card ι) M.det := by
  set n := Fintype.card ι
  have bounded_dep_constant : ∀ p : Equiv.Perm ι,
      bounded_height_number_field_structure 0 (((Equiv.Perm.sign p : ℤ) : MvPolynomial σ ℤ)) := by
    intro p
    have h1 : bounded_height_number_field_structure 0 (1 : MvPolynomial σ ℤ) := by
      simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (m := 1) (g := 0) (by simp)
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using h1
    · simpa [h] using valuation_neg_ball_containment_transcendence h1
  have log_height_bound : ∀ p : Equiv.Perm ι, bounded_height_number_field_structure (D * n)
      (((Equiv.Perm.sign p : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (p i) i) := fun p => by
    simpa [n, mul_comm] using
      valuation_mul_ball_containment_transcendence (bounded_dep_constant p) (height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun i _ => hM (p i) i)
  rw [Matrix.det_apply']
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => (log_height_bound p).1.trans (by omega)),
    (sum_le_algebraic_independence_bounding _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm ι, sum_abs_coeffs_bounded_complexity_framework (((Equiv.Perm.sign p : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (p i) i)
      ≤ ∑ _p : Equiv.Perm ι, 2 ^ (D * n) := Finset.sum_le_sum fun p _ => (log_height_bound p).2
    _ = n.factorial * 2 ^ (D * n) := by simp [Fintype.card_perm, n]
    _ ≤ 2 ^ (n * n) * 2 ^ (D * n) := by
        gcongr
        calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
          _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
          _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
    _ = 2 ^ (n * n + D * n) := (pow_add 2 _ _).symm

private theorem aeval_optionEquivLeft_bounded_complexity_framework_3 {K : Type} [CommRing K] (y : τ → K) (x : K)
    (P : MvPolynomial (Option τ) ℤ) :
    aeval (fun o => o.elim x y) P = (optionEquivLeft ℤ τ P).eval₂ (aeval y).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [← Polynomial.coe_eval₂RingHom]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem rename_some_eq_const (r : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP, optionEquivLeft_X_some]

private theorem eigenvalue_degree_bound {K : Type} [Field K] {y : τ → K} {ι : Type} [Fintype ι]
    {D : ℕ} (N : Matrix ι ι (MvPolynomial τ ℤ)) (s : MvPolynomial τ ℤ)
    (hs : s ≠ 0) (h_pow : bounded_height_number_field_structure D s) (hN : ∀ i j, bounded_height_number_field_structure D (N i j)) {x : K} {v : ι → K}
    (frame_derivative_formula : v ≠ 0) (norm_times_unit : N.map (aeval y) *ᵥ v = (aeval y s * x) • v) :
    bounded_dependence_with_constant (Fintype.card ι * Fintype.card ι + (D + 2) * Fintype.card ι) y x := by
  classical
  set M : Matrix ι ι (MvPolynomial (Option τ) ℤ) :=
    Matrix.diagonal (fun _ => X none * rename some s) - N.map (rename some) with hM
  have hentry : ∀ i j, bounded_height_number_field_structure (D + 2) (M i j) := by
    intro i j
    have hdiag : bounded_height_number_field_structure (D + 1)
        (Matrix.diagonal (fun _ => X none * rename some s) i j : MvPolynomial (Option τ) ℤ) := by
      rw [Matrix.diagonal_apply]
      split_ifs
      · simpa [add_comm] using
          valuation_mul_ball_containment_transcendence (degree_of_variable none) (height_rename_injective_number_field_approximation_and_witt_vectors (Option.some_injective τ) h_pow)
      · exact zero_polynomial_satisfies_property _
    simpa [hM, sub_eq_add_neg] using height_bound_addition_bound_increases hdiag
      (poly_degree_monotone_algebraic_independence_bounding (valuation_neg_ball_containment_transcendence (height_rename_injective_number_field_approximation_and_witt_vectors (Option.some_injective τ) (hN i j))) D.le_succ)
  refine ⟨M.det, fun h0 => ?_, gheight_matrix_det M hentry, ?_⟩
  · have key : optionEquivLeft ℤ τ M.det = N.charpoly.comp (Polynomial.C s * Polynomial.X) := by
      have hc : N.charpoly.comp (Polynomial.C s * Polynomial.X) =
          Polynomial.compRingHom (Polynomial.C s * Polynomial.X) N.charmatrix.det := rfl
      rw [hc, RingHom.map_det, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hM,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.charmatrix_apply]
      split_ifs
      · simp only [AlgEquiv.coe_toAlgHom, map_sub, map_mul, optionEquivLeft_X_none,
          rename_some_eq_const, Polynomial.coe_compRingHom, Polynomial.X_comp,
          Polynomial.C_comp, mul_comm]
      · simp only [AlgEquiv.coe_toAlgHom, map_sub, map_zero, rename_some_eq_const,
          Polynomial.coe_compRingHom, Polynomial.C_comp]
    rw [h0, map_zero, eq_comm, Polynomial.comp_eq_zero_iff] at key
    rcases key with h | ⟨-, h⟩
    · exact (Matrix.charpoly_monic N).ne_zero h
    · have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_C_mul_X s hs, Polynomial.natDegree_C] at this
      exact one_ne_zero this
  · rw [AlgHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, frame_derivative_formula, ?_⟩
    have is_unit_preserved_under_ring_map : (aeval fun o => o.elim x y).mapMatrix M =
        Matrix.diagonal (fun _ => x * aeval y s) - N.map (aeval y) := by
      ext i j
      by_cases hij : i = j <;> simp [hM, hij, aeval_rename, Function.comp_def]
    rw [is_unit_preserved_under_ring_map, Matrix.sub_mulVec, norm_times_unit]
    ext i
    simp [mul_comm]

private theorem ghost_is_polynomial_aeval {K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (hx : bounded_dependence_with_constant g y x) : ∃ p : Polynomial (MvPolynomial τ ℤ), p ≠ 0 ∧ bounded_univariate_poly_of_mv g p ∧
      p.eval₂ (aeval y).toRingHom x = 0 := by
  obtain ⟨P, hP0, h_deg_le, hPx⟩ := hx
  refine ⟨optionEquivLeft ℤ τ P, by simpa using hP0, ⟨?_, fun k => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans h_deg_le.1
  · exact (totalDegree_coeff_optionEquivLeft_le ℤ τ P k).trans h_deg_le.1
  · exact (coeff_optionEquivLeft_weight_bound P k).trans h_deg_le.2
  · rwa [← aeval_optionEquivLeft_bounded_complexity_framework_3]

private theorem companion_matrix_from_polynomial_root {K : Type} [Field K] {y : τ → K}
    (hy : Function.Injective (aeval y : MvPolynomial τ ℤ → K)) {g : ℕ} {a : K}
    {p : Polynomial (MvPolynomial τ ℤ)} (hp : p ≠ 0) (hpg : bounded_univariate_poly_of_mv g p)
    (hpa : p.eval₂ (aeval y).toRingHom a = 0) :
    ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) (MvPolynomial τ ℤ)) (c : MvPolynomial τ ℤ),
      0 < d ∧ d ≤ g ∧ c ≠ 0 ∧ bounded_height_number_field_structure g c ∧ (∀ i k, bounded_height_number_field_structure g (A i k)) ∧
      A.map (aeval y) *ᵥ (fun k : Fin d => a ^ (k : ℕ)) =
        (aeval y c * a) • fun k : Fin d => a ^ (k : ℕ) := by
  set d := p.natDegree with hd
  have moller_character_formula : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => hp ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hpa
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hy (hpa.trans (map_zero _).symm), map_zero]
  have hc : ∀ k, bounded_height_number_field_structure g (p.coeff k) := hpg.2
  refine ⟨d, Matrix.of fun i k => if (i : ℕ) + 1 = d then -p.coeff k
    else if (k : ℕ) = i + 1 then p.leadingCoeff else 0, p.leadingCoeff, moller_character_formula, hpg.1,
    Polynomial.leadingCoeff_ne_zero.mpr hp, hc _, fun i k => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs
    exacts [valuation_neg_ball_containment_transcendence (hc _), hc _, zero_polynomial_satisfies_property _]
  · have hsum := hpa
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      ← Fin.sum_univ_eq_sum_range (fun k => (aeval y).toRingHom (p.coeff k) * a ^ k) d] at hsum
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hi : (i : ℕ) + 1 = d
    · simp only [hi, ite_true, map_neg, neg_mul, Finset.sum_neg_distrib]
      have house_pow_le_pow_house : a ^ d = a * a ^ (i : ℕ) := (congrArg (a ^ ·) hi.symm).trans (pow_succ' a i)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hd] at hsum
      rw [Polynomial.leadingCoeff, ← hd]
      linear_combination -hsum + (aeval y) (p.coeff d) * house_pow_le_pow_house
    · have hlt : (i : ℕ) + 1 < d := lt_of_le_of_ne i.2 hi
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
      · simp [hi, pow_succ]
        ring
      · intro k _ hk
        have : (k : ℕ) ≠ i + 1 := fun h => hk (Fin.ext h)
        simp [hi, this]
      · simp

private theorem degree_bound_preserved_under_reverse {g : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (hp : bounded_univariate_poly_of_mv g p) : bounded_univariate_poly_of_mv g p.reverse :=
  ⟨(Polynomial.reverse_natDegree_le p).trans hp.1, fun k => by
    rw [Polynomial.coeff_reverse]; exact hp.2 _⟩

theorem main_result_bounded_complexity_framework_2 : lift_preserves_bounded_complexity_framework := by
  intro G G' hGG' E g a b ha hb
  have hsq : ∀ t, (t + 2) ^ 2 ≤ G t := fun t =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hGG'.1.2 t)
  have fiber_product_construction : id ≤ G := fun t => le_trans (by simp only [id]; nlinarith) (hsq t)
  have h_iso : G (G g) ≤ G' g :=
    calc G (G g) = G^[2] g := rfl
      _ ≤ G^[2] (G^[97] g) := Monotone.iterate hGG'.1.1 2 (Function.id_le_iterate_of_id_le fiber_product_construction 97 g)
      _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
      _ ≤ G' g := hGG'.2 g
  have hfin : ∀ {ι : Type} [Fintype ι] (D : ℕ) (x : E.K), Fintype.card ι ≤ G g → D + 2 ≤ G g →
      bounded_dependence_with_constant (Fintype.card ι * Fintype.card ι + (D + 2) * Fintype.card ι) E.y x →
      bounded_dependence_with_constant (G' g) E.y x := by
    intro ι _ D x hn hD ⟨P, hP0, h_deg_le, hPx⟩
    refine ⟨P, hP0, poly_degree_monotone_algebraic_independence_bounding h_deg_le ((?_ : _ ≤ G (G g)).trans h_iso), hPx⟩
    have wronskian_valuation_bounds : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
    have := (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G g + 2)).trans (hGG'.1.2 (G g))
    have := Nat.mul_le_mul hn hn
    have := Nat.mul_le_mul hD hn
    nlinarith
  have hg : g * g ≤ G g ∧ 2 * g + 3 ≤ G g := by
    have := hsq g
    constructor <;> nlinarith
  have hy : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ → E.K) := by
    intro P Q h
    refine map_injective _ (algebraMap ℤ ℚ).injective_int
      (algebraicIndependent_iff_injective_aeval.mp E.indep ?_)
    rwa [aeval_map_algebraMap, aeval_map_algebraMap]
  have h1 : bounded_height_number_field_structure 0 (1 : MvPolynomial E.τ ℤ) := by
    simpa using height_constant_number_field_approximation_and_witt_vectors (σ := E.τ) (m := 1) (g := 0) (by simp)
  have hconst : ∀ (D : ℕ) (r : MvPolynomial E.τ ℤ) (x : E.K), bounded_height_number_field_structure D r → D + 2 ≤ G g →
      aeval E.y r = x → bounded_dependence_with_constant (G' g) E.y x := by
    intro D r x hr hD hrx
    refine hfin (ι := Unit) D x (by simpa using le_trans (by omega) hD) hD
      (eigenvalue_degree_bound (Matrix.of fun _ _ => r) 1 one_ne_zero (poly_degree_monotone_algebraic_independence_bounding h1 (Nat.zero_le D))
        (fun _ _ => hr) (v := fun _ => 1) (Function.ne_iff.mpr ⟨(), one_ne_zero⟩) ?_)
    ext
    simp [Matrix.mulVec, dotProduct, hrx]
  obtain ⟨p, hp0, hpg, hpa⟩ := ghost_is_polynomial_aeval ha
  obtain ⟨q, zero_character_bounded_denominator, denominator_exists, hqb⟩ := ghost_is_polynomial_aeval hb
  obtain ⟨d, A, c, hd, main_theorem_assembly_3, hc0, hcg, g_analytic_at, hA⟩ := companion_matrix_from_polynomial_root hy hp0 hpg hpa
  obtain ⟨d', B, c', hd', h_c_bound_3, h_c0_ne_zero, h_bound_123, hBg, hB⟩ := companion_matrix_from_polynomial_root hy zero_character_bounded_denominator denominator_exists hqb
  have coeff_is_algebraic : ∀ i, ∑ k, aeval E.y (A i k) * a ^ (k : ℕ) = aeval E.y c * a * a ^ (i : ℕ) :=
      fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hA i
  have h_diag_eq_pow : ∀ j, ∑ l, aeval E.y (B j l) * b ^ (l : ℕ) = aeval E.y c' * b * b ^ (j : ℕ) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hB j
  have frame_derivative_formula : (fun nat_log_eval : Fin d × Fin d' => a ^ (nat_log_eval.1 : ℕ) * b ^ (nat_log_eval.2 : ℕ)) ≠ 0 :=
    Function.ne_iff.mpr ⟨(⟨0, hd⟩, ⟨0, hd'⟩), by simp⟩
  have hu : (fun k : Fin d => a ^ (k : ℕ)) ≠ 0 := Function.ne_iff.mpr ⟨⟨0, hd⟩, by simp⟩
  have hcard : Fintype.card (Fin d × Fin d') ≤ G g := by
    simpa using (Nat.mul_le_mul main_theorem_assembly_3 h_c_bound_3).trans hg.1
  have h_antidiag_card_bound : Fintype.card (Fin d) ≤ G g := by
    simpa using main_theorem_assembly_3.trans ((Nat.le_mul_self g).trans hg.1)
  refine ⟨?_, ?_, ?_, ?_, fun i => hconst 1 (X i) _ (degree_of_variable i) (by omega) (aeval_X _ _),
    fun m hm => hconst g (C m) _ (height_constant_number_field_approximation_and_witt_vectors hm) (by omega) (by simp)⟩
  · refine hfin (2 * g + 1) _ hcard (by omega) (eigenvalue_degree_bound
      (Matrix.of fun nat_log_eval kl => (if nat_log_eval.2 = kl.2 then c' * A nat_log_eval.1 kl.1 else 0) +
        if nat_log_eval.1 = kl.1 then c * B nat_log_eval.2 kl.2 else 0) (c * c') (mul_ne_zero hc0 h_c0_ne_zero)
      (poly_degree_monotone_algebraic_independence_bounding (valuation_mul_ball_containment_transcendence hcg h_bound_123) (by omega)) (fun nat_log_eval kl => ?_) frame_derivative_formula ?_)
    · simp only [Matrix.of_apply]
      have hab : bounded_height_number_field_structure (g + g) (c' * A nat_log_eval.1 kl.1) := valuation_mul_ball_containment_transcendence h_bound_123 (g_analytic_at _ _)
      have hba : bounded_height_number_field_structure (g + g) (c * B nat_log_eval.2 kl.2) := valuation_mul_ball_containment_transcendence hcg (hBg _ _)
      have h0 : bounded_height_number_field_structure (g + g) (0 : MvPolynomial E.τ ℤ) := zero_polynomial_satisfies_property _
      have key : ∀ P Q : MvPolynomial E.τ ℤ, bounded_height_number_field_structure (g + g) P → bounded_height_number_field_structure (g + g) Q →
          bounded_height_number_field_structure (2 * g + 1) (P + Q) := fun P Q hP hQ => by simpa [two_mul] using height_bound_addition_bound_increases hP hQ
      split_ifs <;> exact key _ _ (by assumption) (by assumption)
    · ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
        apply_ite (aeval E.y), map_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply,
        smul_eq_mul]
      have h2 : ∑ k : Fin d, ∑ l : Fin d', (if i = k then aeval E.y c * aeval E.y (B j l) *
          (a ^ (k : ℕ) * b ^ (l : ℕ)) else 0) =
          ∑ l : Fin d', aeval E.y c * aeval E.y (B j l) * (a ^ (i : ℕ) * b ^ (l : ℕ)) := by
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      calc _ = aeval E.y c' * (∑ k, aeval E.y (A i k) * a ^ (k : ℕ)) * b ^ (j : ℕ) +
            aeval E.y c * a ^ (i : ℕ) * ∑ l, aeval E.y (B j l) * b ^ (l : ℕ) := by
            rw [h2, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [coeff_is_algebraic, h_diag_eq_pow]; ring
  · refine hfin (g + g) _ hcard (by omega) (eigenvalue_degree_bound
      (Matrix.of fun nat_log_eval kl => A nat_log_eval.1 kl.1 * B nat_log_eval.2 kl.2) (c * c') (mul_ne_zero hc0 h_c0_ne_zero)
      (valuation_mul_ball_containment_transcendence hcg h_bound_123) (fun nat_log_eval kl => valuation_mul_ball_containment_transcendence (g_analytic_at _ _) (hBg _ _)) frame_derivative_formula ?_)
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_mul,
      Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
    calc _ = (∑ k, aeval E.y (A i k) * a ^ (k : ℕ)) * ∑ l, aeval E.y (B j l) * b ^ (l : ℕ) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [coeff_is_algebraic, h_diag_eq_pow]; ring
  · refine hfin g _ h_antidiag_card_bound (by omega) (eigenvalue_degree_bound (-A) c hc0 hcg
      (fun i k => valuation_neg_ball_containment_transcendence (g_analytic_at i k)) hu ?_)
    ext i
    have := coeff_is_algebraic i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, map_neg, neg_mul,
      Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [this]
    ring
  · by_cases ha0 : a = 0
    · exact hconst 0 0 _ (zero_polynomial_satisfies_property 0) (by omega) (by simp [ha0])
    have : Invertible a := invertibleOfNonzero ha0
    obtain ⟨d₂, A₂, c₂, hd₂, companion_root_prop, hc₂, h_companion_matrix, h_c2_bound_2, hA₂⟩ := companion_matrix_from_polynomial_root (a := a⁻¹) hy
      (mt Polynomial.reverse_eq_zero.mp hp0) (degree_bound_preserved_under_reverse hpg)
      (by rw [← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff]; exact hpa)
    exact hfin g _ (by simpa using companion_root_prop.trans ((Nat.le_mul_self g).trans hg.1)) (by omega)
      (eigenvalue_degree_bound A₂ c₂ hc₂ h_companion_matrix h_c2_bound_2 (Function.ne_iff.mpr ⟨⟨0, hd₂⟩, by simp⟩) hA₂)

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
