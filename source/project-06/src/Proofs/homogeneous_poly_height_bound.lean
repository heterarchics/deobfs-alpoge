module
public import Proofs.height_bound_conjecture_2
public import Proofs.mv_polynomial_l1_norm_2
public import Proofs.homogeneous_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open MvPolynomial
open Fintype (card)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs)

namespace coefficient_norm_nullstellensatz

theorem prod_homogeneous_is_homogeneous {ι κ R : Type} [CommSemiring R] {m : ℕ} (f : κ → MvPolynomial ι R)
    (hf : ∀ k, (f k).IsHomogeneous m) (a : κ →₀ ℕ) :
    (a.prod fun k e => f k ^ e).IsHomogeneous (m * a.degree) := by
  have := IsHomogeneous.prod a.support (fun k => f k ^ a k) (fun k => m * a k) fun k _ => by
    simpa [mul_comm] using (hf k).pow (a k)
  simpa [Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum] using this

theorem prod_factor_out_single_term {ι κ R : Type} [CommSemiring R] (f : κ → MvPolynomial ι R) {a : κ →₀ ℕ} {k : κ}
    (hk : a k ≠ 0) : (a.prod fun l e => f l ^ e) = f k * (a - Finsupp.single k 1).prod fun l e => f l ^ e := by
  have hle : Finsupp.single k 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
  conv_lhs => rw [← add_tsub_cancel_of_le hle]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact (Finsupp.prod_single_index (h := fun l e => f l ^ e) (pow_zero _)).trans (pow_one _)

theorem homogeneous_component_aeval_mul_X_pow {ι κ : Type} {m : ℕ} (f : κ → MvPolynomial ι ℚ)
    (hf : ∀ k, (f k).IsHomogeneous m) (i : ι) (d j : ℕ) (P : MvPolynomial κ ℚ) :
    homogeneousComponent d (aeval f P * X i ^ j) = ∑ a ∈ P.support.filter (fun a => m * a.degree + j = d),
      C (P.coeff a) * (a.prod fun k e => f k ^ e) * X i ^ j := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hh : (C (P.coeff a) * (a.prod fun k e => f k ^ e) * X i ^ j).IsHomogeneous (m * a.degree + j) := by
    simpa using ((isHomogeneous_C _ _).mul (prod_homogeneous_is_homogeneous f hf a)).mul (isHomogeneous_X_pow i j)
  rw [homogeneousComponent_of_mem hh]
  split_ifs <;> first | rfl | omega

theorem monic_poly_eval_zero_top_coeff_expansion {ι κ : Type} {m : ℕ} (f : κ → MvPolynomial ι ℚ) (hf : ∀ k, (f k).IsHomogeneous m)
    (i : ι) (W : Polynomial (MvPolynomial κ ℚ)) (hW : W.Monic)
    (h_w_nonneg : Polynomial.eval₂ (aeval f).toRingHom (X i) W = 0) :
    X i ^ W.natDegree = -∑ x ∈ (Finset.range W.natDegree).sigma
        (fun j => (W.coeff j).support.filter fun a => m * a.degree + j = W.natDegree),
      C ((W.coeff x.1).coeff x.2) * (x.2.prod fun k e => f k ^ e) * X i ^ x.1 := by
  have h1 := congrArg (homogeneousComponent W.natDegree) h_w_nonneg
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hW.coeff_natDegree, map_add, map_sum] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, one_mul, map_zero] at h1
  simp only [homogeneousComponent_of_mem (isHomogeneous_X_pow i _), ↓reduceIte] at h1
  rw [Finset.sum_sigma, eq_neg_iff_add_eq_zero, add_comm, ← h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (homogeneous_component_aeval_mul_X_pow f hf i _ j _).symm

private theorem gheight_support_bound {κ : Type} [Fintype κ] {D : ℕ} (P : MvPolynomial κ ℚ) (hP : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ card κ := by
  classical
  have hmaps : ∀ a ∈ P.support, (fun k => a k) ∈ Fintype.piFinset fun _ : κ => Finset.range (D + 1) := by
    intro a ha
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have h1 : a k ≤ a.degree := by
      rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 : a.degree ≤ P.totalDegree := by
      rw [Finsupp.degree_apply]; exact le_totalDegree ha
    omega
  refine (Finset.card_le_card_of_injOn _ hmaps fun a _ b _ h => Finsupp.ext (congrFun h)).trans ?_
  simp [Fintype.card_piFinset]

theorem height_mul_const_X_pow_bound {ι : Type} (c : ℤ) (P : MvPolynomial ι ℤ) (i : ι) (e : ℕ) :
    mv_polynomial_coefficient_sum_abs (C c * P * X i ^ e) ≤ c.natAbs * mv_polynomial_coefficient_sum_abs P := by
  have h1 := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_mul_le (C c * P) (X i ^ e)
  have h2 := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_mul_le (C c) P
  rw [C_apply, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial] at h2
  rw [X_pow_eq_monomial, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial, Int.natAbs_one, mul_one] at h1
  rw [X_pow_eq_monomial]
  exact h1.trans h2

theorem height_prod_bound {ι κ : Type} {g : ℕ} (f : κ → MvPolynomial ι ℤ) (hf : ∀ k, mv_polynomial_coefficient_sum_abs (f k) ≤ 2 ^ g)
    (b : κ →₀ ℕ) : mv_polynomial_coefficient_sum_abs (b.prod fun k e => f k ^ e) ≤ (2 ^ g) ^ b.degree := by
  unfold Finsupp.prod
  refine (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ?_
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun k _ =>
    (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (hf k) _)

theorem clear_denominations_existence_coefficient_norm_nullstellensatz {ι κ : Type} [Fintype ι] [Fintype κ] {g m D R : ℕ}
    (f : κ → MvPolynomial ι ℤ) (hf : ∀ k, (f k).IsHomogeneous m ∧ main_estimates_and_descent g (f k)) (i : ι)
    (W : Polynomial (MvPolynomial κ ℚ)) (hW : W.Monic) (zero_le_w_mul_d : W.natDegree ≤ D)
    (w_continuous_on : ∀ j, (W.coeff j).totalDegree ≤ D ∧ ∀ a, ((W.coeff j).coeff a).den ≤ 2 ^ D ∧
        ((W.coeff j).coeff a).num.natAbs ≤ 2 ^ (2 * D))
    (hR : ∀ s, 0 < s → s ≤ 2 ^ D → s ∣ R)
    (h_w_nonneg : Polynomial.eval₂ (aeval fun k => map (algebraMap ℤ ℚ) (f k)).toRingHom (X i) W = 0) :
    ∃ a : κ → MvPolynomial ι ℤ, (∀ k, (a k).IsHomogeneous D ∧
        mv_polynomial_coefficient_sum_abs (a k) ≤ (D + 1) ^ (card κ + 1) * (R * 2 ^ (2 * D)) * (2 ^ g) ^ D) ∧
      ∑ k, a k * f k = C (R : ℤ) * X i ^ (D + m) := by
  classical
  have hrel := monic_poly_eval_zero_top_coeff_expansion (fun k => map (algebraMap ℤ ℚ) (f k)) (fun k => (hf k).1.map _) i W hW h_w_nonneg
  beta_reduce at hrel
  set d := W.natDegree with hd
  set T := (Finset.range d).sigma fun j => (W.coeff j).support.filter fun a => m * a.degree + j = d with ht_def
  have hT : ∀ x ∈ T, x.1 < d ∧ x.2 ∈ (W.coeff x.1).support ∧ m * x.2.degree + x.1 = d := by
    intro x hx
    simp only [ht_def, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have type_nonempty : ∀ x ∈ T, x.2 ≠ 0 := by
    intro x hx h
    obtain ⟨h1, -, h3⟩ := hT x hx
    rw [h, map_zero, mul_zero, zero_add] at h3
    omega
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exfalso
    have valuation_subring_integral_2 : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => type_nonempty x hx (Subsingleton.elim _ _)
    rw [valuation_subring_integral_2, Finset.sum_empty, neg_zero] at hrel
    exact pow_ne_zero _ (X_ne_zero i) hrel
  let pick : (κ →₀ ℕ) → κ := fun a => Classical.epsilon fun k => a k ≠ 0
  have approx_z_exists : ∀ a : κ →₀ ℕ, a ≠ 0 → a (pick a) ≠ 0 := by
    intro a ha
    refine Classical.epsilon_spec (p := fun k => a k ≠ 0) ?_
    by_contra h
    exact ha (Finsupp.ext fun k => by_contra fun hk => h ⟨k, hk⟩)
  let q : (Σ _ : ℕ, κ →₀ ℕ) → ℚ := fun x => (W.coeff x.1).coeff x.2
  let n : (Σ _ : ℕ, κ →₀ ℕ) → ℤ := fun x => -(((R / (q x).den : ℕ) : ℤ) * (q x).num)
  have hn : ∀ x, (n x : ℚ) = -((R : ℚ) * q x) := by
    intro x
    have hdvd : (q x).den ∣ R := hR _ (q x).den_pos ((w_continuous_on x.1).2 x.2).1
    have hR' : (R : ℚ) = ((R / (q x).den : ℕ) : ℚ) * (q x).den := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    simp only [n, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    rw [hR', mul_assoc, mul_comm ((q x).den : ℚ), Rat.mul_den_eq_num]
  have h_nat_abs_bound_2 : ∀ x, (n x).natAbs ≤ R * 2 ^ (2 * D) := by
    intro x
    simp only [n, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.div_le_self _ _) ((w_continuous_on x.1).2 x.2).2
  set pad := D + m - d with h_r_a_bound
  refine ⟨fun k => ∑ x ∈ T.filter (fun x => pick x.2 = k),
    C (n x) * ((x.2 - Finsupp.single k 1).prod fun l e => f l ^ e) * X i ^ (x.1 + pad), fun k => ⟨?_, ?_⟩, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun x hx => ?_
    rw [Finset.mem_filter] at hx
    obtain ⟨h_prod_ne_zero, hk⟩ := hx
    obtain ⟨h1, -, h3⟩ := hT x h_prod_ne_zero
    have hxk : x.2 k ≠ 0 := hk ▸ approx_z_exists _ (type_nonempty x h_prod_ne_zero)
    have total_coeff_degree : x.2.degree = (x.2 - Finsupp.single k 1).degree + 1 := by
      have hle : Finsupp.single k 1 ≤ x.2 := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hxk)
      conv_lhs => rw [← add_tsub_cancel_of_le hle]
      rw [map_add, Finsupp.degree_single, add_comm]
    have hh := ((isHomogeneous_C _ (n x)).mul (prod_homogeneous_is_homogeneous f (fun l => (hf l).1)
      (x.2 - Finsupp.single k 1))).mul (isHomogeneous_X_pow i (x.1 + pad))
    convert hh using 1
    rw [total_coeff_degree, mul_add, mul_one] at h3
    omega
  · refine (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    have log_height_bound_2 : ∀ x ∈ T.filter (fun x => pick x.2 = k), mv_polynomial_coefficient_sum_abs (C (n x) *
        ((x.2 - Finsupp.single k 1).prod fun l e => f l ^ e) * X i ^ (x.1 + pad)) ≤
        R * 2 ^ (2 * D) * (2 ^ g) ^ D := by
      intro x hx
      obtain ⟨h1, h2, -⟩ := hT x (Finset.mem_filter.mp hx).1
      refine (height_mul_const_X_pow_bound _ _ _ _).trans (Nat.mul_le_mul (h_nat_abs_bound_2 x) ?_)
      refine (height_prod_bound f (fun l => (hf l).2.2) _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos g) ?_)
      have ha : x.2.degree ≤ (W.coeff x.1).totalDegree := by
        rw [Finsupp.degree_apply]; exact le_totalDegree (Finsupp.mem_support_iff.mpr (by simpa using h2))
      exact (Finsupp.degree_mono tsub_le_self).trans (ha.trans (w_continuous_on x.1).1)
    refine (Finset.sum_le_sum log_height_bound_2).trans ?_
    rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_))
    rw [Finset.card_sigma, pow_succ, mul_comm]
    refine (Finset.sum_le_sum fun j _ => (Finset.card_filter_le _ _).trans
      (gheight_support_bound _ (w_continuous_on j).1)).trans ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    have hsum : ∑ k, (∑ x ∈ T.filter (fun x => pick x.2 = k), C (n x) *
        ((x.2 - Finsupp.single k 1).prod fun l e => f l ^ e) * X i ^ (x.1 + pad)) * f k =
        ∑ x ∈ T, C (n x) * (x.2.prod fun l e => f l ^ e) * X i ^ (x.1 + pad) := by
      rw [← Finset.sum_fiberwise T (fun x => pick x.2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_filter] at hx
      rw [prod_factor_out_single_term f (a := x.2) (k := k) (by rw [← hx.2]; exact approx_z_exists _ (type_nonempty x hx.1))]
      ring
    rw [hsum, map_sum]
    have is_unit_preserved_under_ring_map : ∀ x ∈ T, map (algebraMap ℤ ℚ) (C (n x) * (x.2.prod fun l e => f l ^ e) * X i ^ (x.1 + pad)) =
        -(R : MvPolynomial ι ℚ) * (C (q x) * (x.2.prod fun l e => map (algebraMap ℤ ℚ) (f l) ^ e) *
          X i ^ x.1) * X i ^ pad := by
      intro x _
      rw [map_mul, map_mul, map_C, map_pow, map_X, map_finsuppProd]
      simp only [map_pow, eq_intCast, hn, map_neg, map_mul, map_natCast, pow_add]
      ring
    rw [Finset.sum_congr rfl is_unit_preserved_under_ring_map, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sigma]
    rw [Finset.sum_sigma] at hrel
    simp only [q]
    rw [← neg_eq_iff_eq_neg.mpr hrel, neg_mul_neg, mul_assoc, ← pow_add, show d + pad = D + m by omega]
    simp [map_mul, map_pow]


theorem G_exceeds_identity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem iterate_monotone_in_exponent_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact (G_exceeds_identity hG _).le

theorem iterate_bound_by_next_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b X v : ℕ} (hX : X ≤ G^[i] b)
    (boolean_component_weight : v ≤ (X + 2) ^ (X + 2)) : v ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact boolean_component_weight.trans ((hG.2 X).trans (hG.1 hX))

theorem pow_le_double_bound {x y X : ℕ} (hx : x ≤ X + 2) (hy : y ≤ X + 2) : x ^ y ≤ (X + 2) ^ (X + 2) :=
  (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)

theorem mul_le_double_bound {x y X : ℕ} (hx : x ≤ X + 2) (hy : y ≤ X + 2) : x * y ≤ (X + 2) ^ (X + 2) :=
  calc x * y ≤ (X + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hx hy
    _ ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem main_bound_on_absolute_value {G G' : ℕ → ℕ} (hG : Lift G G') (g c : ℕ) (hc : c ≤ g) :
    G (g + 1) ≤ G' g ∧ (2 ^ G (g + 1)).factorial ≤ G' g ∧
      (G (g + 1) + 1) ^ (c + 1) * ((2 ^ G (g + 1)).factorial * 2 ^ (2 * G (g + 1))) *
        (2 ^ g) ^ G (g + 1) ≤ 2 ^ G' g := by
  obtain ⟨hg, hG'⟩ := hG
  have it : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => (iterate_monotone_in_exponent_height_bounds_transfer hg hi g).trans (hG' g)
  set D := G (g + 1)
  have e1 : G^[1] g = G g := rfl
  have eval_rename_sum_inr_eq_aeval_map : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  have h1 : g + 1 ≤ G^[1] g := G_exceeds_identity hg g
  have h2 : D ≤ G^[2] g := by
    rw [Function.iterate_succ_apply']; exact hg.1 h1
  have h_g_d_bound : g ≤ D := (Nat.le_succ g).trans (G_exceeds_identity hg (g + 1)).le
  have h3 : D + 1 ≤ G^[3] g := by have := G_exceeds_identity hg (G^[2] g); omega
  have h_g3_fixed : 2 ^ D ≤ G^[3] g := iterate_bound_by_next_iterate hg h2 (pow_le_double_bound (by omega) (by omega))
  have h4 : (2 ^ D).factorial ≤ G^[4] g :=
    iterate_bound_by_next_iterate hg h_g3_fixed ((Nat.factorial_le_pow _).trans (pow_le_double_bound (by omega) (by omega)))
  have h_iterate_bound_6 : 2 * D ≤ G^[3] g := iterate_bound_by_next_iterate hg h2 (mul_le_double_bound (by omega) (by omega))
  have iterate_bound : g * D ≤ G^[3] g := iterate_bound_by_next_iterate hg h2 (mul_le_double_bound (by omega) (by omega))
  set Y := G^[4] g
  have h_pow_le_pow_three : G^[3] g ≤ Y := iterate_monotone_in_exponent_height_bounds_transfer hg (show 3 ≤ 4 by norm_num) g
  have h_r_bound_le_qy : G^[1] g ≤ Y := iterate_monotone_in_exponent_height_bounds_transfer hg (show 1 ≤ 4 by norm_num) g
  have f1 : (D + 1) ^ (c + 1) ≤ G^[5] g := iterate_bound_by_next_iterate hg le_rfl (pow_le_double_bound (by omega) (by omega))
  have f2 : (2 ^ D).factorial * 2 ^ (2 * D) ≤ G^[5] g := by
    refine iterate_bound_by_next_iterate hg le_rfl ?_
    calc (2 ^ D).factorial * 2 ^ (2 * D) ≤ Y * (Y + 2) ^ Y :=
          Nat.mul_le_mul h4 ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ (Y + 2) * (Y + 2) ^ Y := Nat.mul_le_mul_right _ (by omega)
      _ = (Y + 2) ^ (Y + 1) := by ring
      _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have parametric_hypotheses_imply_cardinality_bound : (2 ^ g) ^ D ≤ G^[5] g := by
    rw [← pow_mul]
    exact iterate_bound_by_next_iterate hg le_rfl (pow_le_double_bound (Nat.le_add_left 2 _) ((iterate_bound.trans h_pow_le_pow_three).trans (Nat.le_add_right _ _)))
  have pair_four_eq_and : (D + 1) ^ (c + 1) * ((2 ^ D).factorial * 2 ^ (2 * D)) * (2 ^ g) ^ D ≤ G^[6] g := by
    have h5 : 1 ≤ G^[5] g := by
      rw [Function.iterate_succ_apply']; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (G_exceeds_identity hg _)
    refine iterate_bound_by_next_iterate hg le_rfl ?_
    calc _ ≤ G^[5] g * G^[5] g * G^[5] g := Nat.mul_le_mul (Nat.mul_le_mul f1 f2) parametric_hypotheses_imply_cardinality_bound
      _ = G^[5] g ^ 3 := by ring
      _ ≤ _ := pow_le_double_bound (by omega) (by omega)
  refine ⟨h2.trans (it 2 (by omega)), h4.trans (it 4 (by omega)), ?_⟩
  exact pair_four_eq_and.trans ((it 6 (by omega)).trans Nat.lt_two_pow_self.le)

theorem hilbert_nullstellensatz_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hf : ∀ k, (f k).IsHomogeneous 0 ∧ main_estimates_and_descent g (f k))
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) :
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G' g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ main_estimates_and_descent (G' g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + 0) := by
  classical
  have h_thousand_le : 2 ^ g ≤ G' g :=
    calc 2 ^ g ≤ (g + 2) ^ (g + 2) :=
          (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G^[1] g := hG.1.2 g
      _ ≤ G' g := (iterate_monotone_in_exponent_height_bounds_transfer hG.1 (show 1 ≤ 99 by norm_num) g).trans (hG.2 g)
  have hC : ∀ k, f k = C ((f k).coeff 0) :=
    fun k => totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hf k).1.totalDegree_le)
  have hB0 : main_estimates_and_descent (G' g) (0 : MvPolynomial ι ℤ) := by simp [main_estimates_and_descent]
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨0, 1, 0, one_pos, (Nat.one_le_two_pow).trans h_thousand_le, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i₀⟩ := h
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra! cubic_diophantine_bound_for_helper_fn
      have := congrFun (hz (fun _ => 1) fun k => by rw [hC k, cubic_diophantine_bound_for_helper_fn k]; simp) i₀
      simp at this
    set c := (f k₀).coeff 0
    have hcle : c.natAbs ≤ 2 ^ g := by
      refine le_trans ?_ (hf k₀).2.2
      exact Finset.single_le_sum (f := fun a => ((f k₀).coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_support_iff.mpr hk₀)
    refine ⟨0, c.natAbs, fun _ k => if k = k₀ then C c.sign else 0, Int.natAbs_pos.mpr hk₀,
      hcle.trans h_thousand_le, fun i => ⟨fun k => ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · refine ⟨isHomogeneous_C _ _, by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
        change mv_polynomial_coefficient_sum_abs (C c.sign) ≤ _
        rw [C_apply, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial, Int.natAbs_sign_of_ne_zero hk₀]
        exact Nat.one_le_two_pow
      · exact ⟨isHomogeneous_zero _ _ _, hB0⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hC k₀, ← C_mul, Int.sign_mul_self_eq_natAbs]
      simp


end coefficient_norm_nullstellensatz

open coefficient_norm_nullstellensatz integrality_height_bounds in
theorem alias_implication_chain_step_9 : implication_chain_step_9 := by
  intro G G' hG hL g m ι κ _ _ f hcard hf hz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hilbert_nullstellensatz_bound hG g ι κ f hf hz
  have hI : size_bound_class.Integral G := hL.2.2.2.2.2.2.2.2.2.2.1
  have hc : card ι + card κ ≤ g := by omega
  choose W hW using fun i => product_to_sum_divisibility G hI f hc hm hf hz i
  have hR : ∀ s, 0 < s → s ≤ 2 ^ G (g + 1) → s ∣ (2 ^ G (g + 1)).factorial :=
    fun s hs hs' => Nat.dvd_factorial hs hs'
  choose a ha using fun i => clear_denominations_existence_coefficient_norm_nullstellensatz f hf i (W i) (hW i).1 (hW i).2.1 (hW i).2.2.1 hR (hW i).2.2.2
  obtain ⟨hD, h_eventually_bound, log_height_upper_bound_height_bounds_and_monotonicity⟩ := main_bound_on_absolute_value hG g (card κ) (by omega)
  refine ⟨G (g + 1), (2 ^ G (g + 1)).factorial, a, Nat.factorial_pos _, h_eventually_bound, fun i => ⟨fun k => ?_, (ha i).2⟩⟩
  refine ⟨((ha i).1 k).1, ?_, ?_⟩
  · exact (((ha i).1 k).1.totalDegree_le).trans hD
  · exact ((ha i).1 k).2.trans log_height_upper_bound_height_bounds_and_monotonicity

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
