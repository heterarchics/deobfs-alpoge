module
public import Proofs.height_bound_conjecture
public import Proofs.common_root_span_integral

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open MvPolynomial coefficient_norm_nullstellensatz

private theorem lt_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem pow_le_G_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {c x y : ℕ} (hx : x ≤ c + 2)
    (hy : y ≤ c + 2) : x ^ y ≤ G c :=
  (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right (by omega) hy).trans (hG.2 c))

private theorem iterate_monotone_height_bound_implication_chain_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b i k : ℕ) :
    G^[i] b ≤ G^[i + k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (lt_iterate_self hG _).le

private theorem lift_growth_bounds_height_bound_implication_chain {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (g + 1) ≤ G' g ∧ (2 ^ G (G (g + 1))).factorial ≤ G' g ∧ 2 ^ g ≤ G' g ∧
      G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial * 2 ^ G (G (g + 1)))) *
        (2 ^ g) ^ G (g + 1) ≤ 2 ^ G' g := by
  obtain ⟨hG, hG'⟩ := h
  have hs : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' _ _ _
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    exact (hk ▸ iterate_monotone_height_bound_implication_chain_3 hG g i k).trans (hG' g)
  have h1 : G g = G^[1] g := rfl
  have hB : G (g + 1) ≤ G^[2] g := by
    rw [hs 1, ← h1]
    exact hG.1 (lt_iterate_self hG g)
  have hg2 : g ≤ G^[2] g := iterate_monotone_height_bound_implication_chain_3 hG g 0 2
  have h_extra_4 : G (G (g + 1)) ≤ G^[3] g := by rw [hs 2]; exact hG.1 hB
  have hN : 2 ^ G (G (g + 1)) ≤ G^[4] g := by
    rw [hs 3]
    exact (pow_le_G_bound hG (by omega) (by omega)).trans (hG.1 h_extra_4)
  have hR : (2 ^ G (G (g + 1))).factorial ≤ G^[5] g := by
    rw [hs 4]
    exact (Nat.factorial_le_pow _).trans ((pow_le_G_bound hG (by omega) (by omega)).trans (hG.1 hN))
  have im_lower_bound_relaxation : G^[3] g ≤ G^[4] g := iterate_monotone_height_bound_implication_chain_3 hG g 3 1
  have h_iterate_product_bound : G^[4] g ≤ G^[5] g := iterate_monotone_height_bound_implication_chain_3 hG g 4 1
  have linear_bound_sq : G^[2] g ≤ G^[3] g := iterate_monotone_height_bound_implication_chain_3 hG g 2 1
  have h_g_plus_one_bound : (G (g + 1) + 1) ^ g ≤ G^[3] g := by
    rw [hs 2]
    exact pow_le_G_bound hG (by omega) (by omega)
  have exp_nilpotent_intertiner : (2 ^ g) ^ G (g + 1) ≤ G^[4] g := by
    rw [← pow_mul, hs 3]
    refine pow_le_G_bound hG (by omega) ?_
    have : g * G (g + 1) ≤ G^[3] g := by
      rw [hs 2]
      have hsq : G^[2] g * G^[2] g ≤ (G^[2] g + 2) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul hg2 hB).trans (hsq.trans (pow_le_G_bound hG (le_refl _) (by omega)))
    omega
  have h4 : 4 ≤ G^[5] g := by
    have h_pow_le_2 : G^[1] g ≤ G^[5] g := iterate_monotone_height_bound_implication_chain_3 hG g 1 4
    rw [Function.iterate_one] at h_pow_le_2
    refine le_trans ?_ ((hG.2 g).trans h_pow_le_2)
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have H_product_rule : G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial *
      2 ^ G (G (g + 1)))) * (2 ^ g) ^ G (g + 1) ≤ (G^[5] g) ^ 5 := by
    calc _ ≤ G^[5] g * (G^[5] g * (G^[5] g * G^[5] g)) * G^[5] g :=
          Nat.mul_le_mul (Nat.mul_le_mul (hB.trans (linear_bound_sq.trans (im_lower_bound_relaxation.trans h_iterate_product_bound)))
            (Nat.mul_le_mul (h_g_plus_one_bound.trans (im_lower_bound_relaxation.trans h_iterate_product_bound)) (Nat.mul_le_mul hR (hN.trans h_iterate_product_bound))))
            (exp_nilpotent_intertiner.trans h_iterate_product_bound)
      _ = (G^[5] g) ^ 5 := by ring
  refine ⟨hB.trans (hle 2 (by norm_num)), hR.trans (hle 5 (by norm_num)),
    (pow_le_G_bound (c := g) hG (by omega) (by omega)).trans ((hG.1 hg2).trans ?_), ?_⟩
  · rw [← hs 2]
    exact hle 3 (by norm_num)
  · refine H_product_rule.trans ((pow_le_G_bound (c := G^[5] g) hG (by omega) (by omega)).trans ?_)
    rw [← hs 5]
    exact (hle 6 (by norm_num)).trans Nat.lt_two_pow_self.le

private theorem degree_bound_aeval_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ}
    {p : MvPolynomial τ ℤ} (hp : main_estimates_and_descent g p) : bounded_dependence_with_constant (g + 1) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (eval fun o : Option τ => o.elim (eval 0 p + 1) 0) h0
    simp [eval_rename, Function.comp_def] at this
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (by omega))
      ((totalDegree_rename_le _ _).trans (hp.1.trans (by omega))))
  · change mv_poly_coefficient_norm (X none - rename some p) ≤ 2 ^ (g + 1)
    have h_aeval_eq_4 : mv_poly_coefficient_norm (rename some p) ≤ mv_poly_coefficient_norm p := by
      rw [rename_eq_aeval]
      refine (mv_poly_aeval_coefficient_norm_bound _ le_rfl (fun i => ?_) p).trans (by simp)
      simpa using (mv_poly_coefficient_norm_X_pow (some i) 1).le
    have hX : mv_poly_coefficient_norm (X none : MvPolynomial (Option τ) ℤ) = 1 := by simpa using mv_poly_coefficient_norm_X_pow none 1
    have := (mv_poly_coefficient_norm_add_le (X none) (-rename some p)).trans
      (Nat.add_le_add hX.le ((mv_poly_coefficient_norm_neg _).le.trans (h_aeval_eq_4.trans hp.2)))
    rw [sub_eq_add_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    omega
  · simp [aeval_rename, Function.comp_def]

private theorem rational_approximation_bound_height_bound_implication_chain {K : Type} [Field K] [CharZero K] {n : ℕ}
    {w : Empty → K} {x : K} (h : bounded_rational_expression n w x) : ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2 ^ n ∧
      q.natAbs ≤ 2 ^ n ∧ (q : K) * x = p := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := h
  have idempotent_commutes_with_a : aeval w a = (a.coeff 0 : K) := by
    conv_lhs => rw [a.eq_C_of_isEmpty]
    simp
  have matrix_dim : aeval w b = (b.coeff 0 : K) := by
    conv_lhs => rw [b.eq_C_of_isEmpty]
    simp
  rw [idempotent_commutes_with_a, matrix_dim] at hab
  rw [matrix_dim] at corollary_Q
  exact ⟨a.coeff 0, b.coeff 0, fun h => corollary_Q (by simp [h]),
    (mv_poly_coeff_le_norm a 0).trans ha.2, (mv_poly_coeff_le_norm b 0).trans hb.2, hab⟩

private theorem aeval_int_to_rational_map {ι K : Type} [CommRing K] [Algebra (MvPolynomial ι ℚ) K]
    (p : MvPolynomial ι ℤ) : aeval (fun i => algebraMap (MvPolynomial ι ℚ) K (X i)) p =
      algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem homogeneous_decomposition_main {G G' : ℕ → ℕ} (hlift : Lift G G') (h_extra_param : size_bound_class.Quot G)
    (hInt : size_bound_class.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : Fintype.card ι + Fintype.card κ + m ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ main_estimates_and_descent g (f k)) (hι : 1 ≤ Fintype.card ι)
    (h_integral_2 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k =>
      map (Int.castRingHom ℚ) (f k))) (X i : MvPolynomial ι ℚ))
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial ι ℚ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial ι ℚ) K)) (i : ι) :
    ∃ a : κ → MvPolynomial ι ℤ,
      (∀ k, (a k).IsHomogeneous (G (g + 1) - m) ∧ main_estimates_and_descent (G' g) (a k)) ∧
        ∑ k, a k * f k = C ((2 ^ G (G (g + 1))).factorial : ℤ) * X i ^ G (g + 1) := by
  classical
  obtain ⟨h_bound_ge, -, -, H_product_rule⟩ := lift_growth_bounds_height_bound_implication_chain hlift g
  set B := G (g + 1) with b_def
  set ceiling_of_N := 2 ^ G B with h_n_inl
  set R := ceiling_of_N.factorial with r_def
  have hgB : g + 1 ≤ B := (lt_iterate_self hlift.1 (g + 1)).le
  let ψ := (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
  let y : ι → K := fun j => algebraMap (MvPolynomial ι ℚ) K (X j)
  have hy : AlgebraicIndependent ℚ y := (algebraicIndependent_X ι ℚ).map' (f := ψ) hK
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := ι, y := y, indep := hy }
  have hyp : ∀ p : MvPolynomial ι ℤ,
      aeval y p = algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) :=
    aeval_int_to_rational_map
  have hinj : Function.Injective (aeval y : MvPolynomial ι ℤ → K) := fun p q h => by
    rw [hyp, hyp] at h
    exact map_injective _ Int.cast_injective (hK h)
  let z : κ → K := fun k => aeval y (f k)
  let c0 : Empty → K := fun e => e.elim
  have h_gauge_approx : E.good_tuple_structure_truncated_gauge_approximation (g + 1) c0 := ⟨by change Fintype.card ι ≤ g + 1; omega, by simp,
    fun e => e.elim⟩
  have h_good_tuple_truncated : E.good_tuple_structure_truncated_gauge_approximation (g + 1) z := ⟨by change Fintype.card ι ≤ g + 1; omega, by omega,
    fun k => degree_bound_aeval_2 y (hf k).2⟩
  have h_good_tuple : E.good_tuple_structure_truncated_gauge_approximation B c0 := ⟨by change Fintype.card ι ≤ B; omega, by simp, fun e => e.elim⟩
  have hx : bounded_dependence_with_constant (g + 1) E.y (y i) := by
    have h_not_in_ideal_3 : main_estimates_and_descent g (X i : MvPolynomial ι ℤ) := ⟨(totalDegree_X i).le.trans (by omega),
      by change mv_poly_coefficient_norm _ ≤ _; simpa using (mv_poly_coefficient_norm_X_pow i 1).le.trans Nat.one_le_two_pow⟩
    simpa using degree_bound_aeval_2 y h_not_in_ideal_3
  have hint : IsIntegral (Algebra.adjoin (gen c0) (Set.range z)) (y i) := by
    let e_two_arg_function := Algebra.adjoin ℚ (Set.range fun k => map (Int.castRingHom ℚ) (f k))
    let S0 := Algebra.adjoin (gen c0) (Set.range z)
    have hle : e_two_arg_function ≤ (S0.restrictScalars ℚ).comap ψ := Algebra.adjoin_le (by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
      have : ψ (map (Int.castRingHom ℚ) (f k)) = z k := (hyp (f k)).symm
      rw [this]
      exact Algebra.subset_adjoin ⟨k, rfl⟩)
    let φ : e_two_arg_function →+* S0 :=
      { toFun := fun r => ⟨ψ r, hle r.2⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun a b => Subtype.ext (map_mul ψ (a : MvPolynomial ι ℚ) b)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun a b => Subtype.ext (map_add ψ (a : MvPolynomial ι ℚ) b) }
    exact IsIntegral.map_of_comp_eq φ ψ.toRingHom (RingHom.ext fun r => rfl) (h_integral_2 i)
  obtain ⟨W, h_int_structure, zero_le_w_mul_d, w_continuous_on, term_qxrngm⟩ := hInt E (g + 1) Empty κ c0 z (y i) h_gauge_approx h_good_tuple_truncated hx hint
  set d := W.natDegree with hd
  have hq : ∀ j α, ∃ e : ℤ, (e : K) = R * ((W.coeff j).coeff α : K) ∧ e.natAbs ≤ R * ceiling_of_N := by
    intro j α
    obtain ⟨p, q, zero_character_bounded_denominator, hp, hqb, hpq⟩ := rational_approximation_bound_height_bound_implication_chain
      (h_extra_param E B Empty c0 _ h_good_tuple ((w_continuous_on j).2 α) ((W.coeff j).coeff α).2)
    have hdvd : q ∣ (R : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial (Int.natAbs_pos.2 zero_character_bounded_denominator) hqb))
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨p * t, ?_, ?_⟩
    · have weighted_sum_bound_sieve_approximation_implications : (R : K) = (q : K) * t := by exact_mod_cast ht
      rw [weighted_sum_bound_sieve_approximation_implications, Int.cast_mul, ← hpq]
      ring
    · have log_bound_4 : t.natAbs ≤ R := by
        have := congrArg Int.natAbs ht
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        rw [this]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 zero_character_bounded_denominator)
      rw [Int.natAbs_mul, mul_comm]
      exact Nat.mul_le_mul log_bound_4 hp
  choose cf hcf using hq
  let qp : ℕ → MvPolynomial κ ℤ := fun j => ∑ α ∈ (W.coeff j).support, monomial α (cf j α)
  have h_q_eval_y_in_k : ∀ j, aeval z (qp j) = R * aeval z (W.coeff j) := by
    intro j
    conv_rhs => rw [(W.coeff j).as_sum]
    simp only [qp, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc]
    congr 1
    simp only [eq_intCast]
    exact (hcf j α).1
  have hrel : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, aeval f (qp j) * X i ^ j = 0 := by
    apply hinj
    have haf : ∀ q, aeval y (aeval f q) = aeval z q := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]
    have hW := term_qxrngm
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_int_structure.coeff_natDegree] at hW
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, one_mul] at hW
    simp only [map_add, map_mul, map_pow, aeval_X, map_sum, haf, h_q_eval_y_in_k, map_zero]
    have cone_element_from_finset : aeval y (C (R : ℤ)) = (R : K) := by simp
    rw [cone_element_from_finset]
    calc _ = (R : K) * (∑ j ∈ Finset.range d, aeval z (W.coeff j) * y i ^ j + y i ^ d) := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hW, mul_zero]
  choose s hs using fun j => integer_poly_constant_plus_variable_decomposition (qp j)
  let b : κ → MvPolynomial ι ℤ := fun k => ∑ j ∈ Finset.range d, aeval f (s j k) * X i ^ j
  have h_relfinrank_eq : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j +
      ∑ k, b k * f k = 0 := by
    rw [← hrel, add_assoc]
    congr 1
    have exp_nilpotent_intertiner : ∀ j, aeval f (qp j) = C ((qp j).coeff 0) + ∑ k, aeval f (s j k) * f k := by
      intro j
      conv_lhs => rw [(hs j).1]
      simp [mul_comm]
    simp only [exp_nilpotent_intertiner, add_mul, Finset.sum_add_distrib, Finset.sum_mul, b]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hmid : homogeneousComponent d
      (∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_C_mul_X_pow _ _ _)), ite_eq_right]
    simp only [Finset.mem_range] at hj
    omega
  have hlast : homogeneousComponent d (∑ k, b k * f k) =
      ∑ k, if m ≤ d then homogeneousComponent (d - m) (b k) * f k else 0 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => homogeneous_component_mul_homogeneous_coefficient_norm_nullstellensatz (hf k).1 d
  have h := congrArg (homogeneousComponent d) h_relfinrank_eq
  rw [map_add, map_add, map_zero, homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow _ _ _),
    hmid, add_zero, hlast] at h
  have r_nonneg : (R : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  by_cases h_half_dim : m ≤ d
  swap
  · simp only [h_half_dim, ite_false, Finset.sum_const_zero, add_zero] at h
    rw [C_mul_X_pow_eq_monomial, monomial_eq_zero] at h
    exact absurd h r_nonneg
  simp only [h_half_dim, ite_true] at h
  have d_le_b : d ≤ B := zero_le_w_mul_d
  have nat_degree_preserved : ∀ j, (qp j).totalDegree ≤ B := fun j => by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans (w_continuous_on j).1)
  have h_coefficient_norm_bound : ∀ j, mv_poly_coefficient_norm (qp j) ≤ (B + 1) ^ g * (R * ceiling_of_N) := fun j => by
    refine (mv_poly_coefficient_norm_finset_sum_le _ _).trans ?_
    simp_rw [mv_poly_coefficient_norm_monomial]
    refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => (hcf j α).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((support_card_le_pow_height _).trans ?_)
    exact (Nat.pow_le_pow_left (by have := (w_continuous_on j).1; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨fun k => -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)), fun k => ?_, ?_⟩
  · have hhom : (-(X i ^ (B - d) * homogeneousComponent (d - m) (b k))).IsHomogeneous (B - m) := by
      have := ((isHomogeneous_X_pow (R := ℤ) i (B - d)).mul
        (homogeneousComponent_isHomogeneous (d - m) (b k))).neg
      rwa [show B - d + (d - m) = B - m by omega] at this
    refine ⟨hhom, hhom.totalDegree_le.trans (by omega), ?_⟩
    have abs_sign_eq_one : ∀ j, mv_poly_coefficient_norm (aeval f (s j k)) ≤ (B + 1) ^ g * (R * ceiling_of_N) * (2 ^ g) ^ B := fun j =>
      (mv_poly_aeval_coefficient_norm_bound f Nat.one_le_two_pow (fun k => (hf k).2.2) _).trans
        (Nat.mul_le_mul (((hs j).2 k).1.trans (h_coefficient_norm_bound j))
          (Nat.pow_le_pow_right (by positivity) ((((hs j).2 k).2).trans (nat_degree_preserved j))))
    have h_coefficient_norm : mv_poly_coefficient_norm (b k) ≤ B * ((B + 1) ^ g * (R * ceiling_of_N) * (2 ^ g) ^ B) := by
      refine (mv_poly_coefficient_norm_finset_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((B + 1) ^ g * (R * ceiling_of_N) * (2 ^ g) ^ B) fun j _ => ?_).trans ?_)
      · exact (mv_poly_coefficient_norm_mul_le _ _).trans (by rw [mv_poly_coefficient_norm_X_pow, mul_one]; exact abs_sign_eq_one j)
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ d_le_b
    change mv_poly_coefficient_norm _ ≤ _
    rw [mv_poly_coefficient_norm_neg]
    refine (mv_poly_coefficient_norm_mul_le _ _).trans ?_
    rw [mv_poly_coefficient_norm_X_pow, one_mul]
    exact (mv_poly_coefficient_norm_homogeneous_component_le _ _).trans
      (h_coefficient_norm.trans (le_trans (le_of_eq (by ring)) H_product_rule))
  · calc ∑ k, -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)) * f k
        = -(X i ^ (B - d) * ∑ k, homogeneousComponent (d - m) (b k) * f k) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = X i ^ (B - d) * (C (R : ℤ) * X i ^ d) := by
          rw [eq_neg_of_add_eq_zero_right h]
          ring
      _ = C (R : ℤ) * X i ^ B := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel d_le_b]

theorem implication_chain_step_nine_holds : implication_chain_step_9 := by
  intro G G' hlift h_closed_bound g m ι κ _ _ f hcard hf house_zero_eq_zero_house_function_and_theta_polynomials
  obtain ⟨-, -, -, -, h_extra_param, -, -, -, -, -, hInt, -⟩ := h_closed_bound
  obtain ⟨h_bound_ge, h_smul_collinear, h_two_g_le_iter, H_product_rule⟩ := lift_growth_bounds_height_bound_implication_chain hlift g
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, 1, 0, one_pos, Nat.one_le_two_pow.trans h_two_g_le_iter, fun i => isEmptyElim i⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).1.totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (house_zero_eq_zero_house_function_and_theta_polynomials (fun _ => 1) fun k => by rw [hC k, h k]; simp) i₀
      simp at this
    set c := (f k₀).coeff 0 with hc
    have finrank_pos_3 : f k₀ = C c := hC k₀
    refine ⟨0, c.natAbs, fun _ k => if k = k₀ then C c.sign else 0, Int.natAbs_pos.2 hk₀,
      (mv_poly_coeff_le_norm _ _).trans ((hf k₀).2.2.trans h_two_g_le_iter), fun i => ⟨fun k => ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · refine ⟨isHomogeneous_C _ _, (totalDegree_C _).le.trans (Nat.zero_le _), ?_⟩
        change mv_poly_coefficient_norm _ ≤ _
        rw [C_apply, mv_poly_coefficient_norm_monomial]
        refine le_trans ?_ Nat.one_le_two_pow
        rcases Int.sign_trichotomy c with h | h | h <;> simp [h]
      · exact ⟨isHomogeneous_zero _ _ _, by simp, by simp⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [finrank_pos_3, ← C_mul, Int.sign_mul_self]
      simp
  · obtain ⟨N, hN⟩ := zero_only_common_root_implies_powers_in_span f house_zero_eq_zero_house_function_and_theta_polynomials
    have kernel_nonzero : Nonempty ι := ⟨i₀⟩
    have hgB : g + 1 ≤ G (g + 1) := (lt_iterate_self hlift.1 (g + 1)).le
    choose a ha using homogeneous_decomposition_main hlift h_extra_param hInt f hcard hf Fintype.card_pos
      (homogeneous_vanishing_implies_integral _ hm (fun k => (hf k).1.map _) hN)
      (FractionRing (MvPolynomial ι ℚ)) (IsFractionRing.injective _ _)
    exact ⟨G (g + 1) - m, _, a, Nat.factorial_pos _, h_smul_collinear, fun i => ⟨fun k => (ha i).1 k, by
      rw [Nat.sub_add_cancel (by omega)]
      exact (ha i).2⟩⟩

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
