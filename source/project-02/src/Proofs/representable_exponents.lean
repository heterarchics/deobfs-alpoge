import Proofs.seminorm_closure_implications
import Proofs.power_series_integrality

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting coefficient_bundle.integrality_power_series

variable {R : Type} [CommRing R]

private theorem coeff_zero_below_bound {a b K : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    (H : MvPolynomial (Fin 2) R) (hH : ∀ m ∈ H.support, m 0 * a + m 1 * b < K) :
    ∀ n ≤ -(K : ℤ), (aeval ![y, z] H).coeff n = 0 := by
  intro n hn
  rw [aeval_mv_coeff_expand]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hlt : ((m 0 * a + m 1 * b : ℕ) : ℤ) < K := by exact_mod_cast hH m hm
  have h_nat_degree_bound_3 := power_series_basis_span.weierstrass_mul (power_preserves_order_bound hy (m 0)) (power_preserves_order_bound hz (m 1))
  rw [h_nat_degree_bound_3.2 n (by linarith), mul_zero]

private theorem coeff_zero_above_product {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    {F : MvPolynomial (Fin 2) R} (hF : support_degree_constraint_integral_covering_and_lifting a b F) : ∀ n : ℕ, a * b ≤ n → (aeval ![y, z] F).coeff (-(n : ℤ)) = 0 := by
  intro n hn
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hab : ((a * b : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  have h_last_component_5 := coeff_zero_below_bound hy hz G (K := a * b) hF
  rw [hFG, map_add, map_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub, h_last_component_5 _ (by linarith)]
  simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hza := power_preserves_order_bound hz a
  have hyb : leading_term_at_k (a * b) (y ^ b) := Nat.mul_comm b a ▸ power_preserves_order_bound hy b
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [hza.1, hyb.1, sub_self, add_zero]
  · have h' : ((a * b : ℕ) : ℤ) < n := by exact_mod_cast h
    rw [hza.2 _ (by linarith), hyb.2 _ (by linarith), sub_self, add_zero]

open Classical in
private def representable_exponents (a b : ℕ) : Finset ℕ :=
  (Finset.range (a * b)).filter fun n => ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n

open Classical in
private def choose_representation (a b n : ℕ) : Fin 2 →₀ ℕ :=
  if h : ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n then h.choose else 0

private theorem mem_representable_exponents_iff {a b n : ℕ} :
    n ∈ representable_exponents a b ↔ n < a * b ∧ ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n := by
  simp only [representable_exponents, Finset.mem_filter, Finset.mem_range]

private theorem chosen_representation_correct {a b n : ℕ} (hn : n ∈ representable_exponents a b) :
    choose_representation a b n 0 * a + choose_representation a b n 1 * b = n := by
  have h := (mem_representable_exponents_iff.1 hn).2
  unfold choose_representation
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

private def coefficient_matrix_hahn_series_coefficient_bounds (a b : ℕ) (y z : R⸨X⸩) : Matrix (representable_exponents a b) (representable_exponents a b) R :=
  Matrix.of fun q p => (y ^ choose_representation a b p 0 * z ^ choose_representation a b p 1).coeff (-((q : ℕ) : ℤ))

private def right_hand_side_vector (a b : ℕ) (y z : R⸨X⸩) : representable_exponents a b → R :=
  fun q => (z ^ a - y ^ b).coeff (-((q : ℕ) : ℤ))

private theorem coefficient_matrix_det_one {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) :
    (coefficient_matrix_hahn_series_coefficient_bounds a b y z).det = 1 := by
  have h_nat_degree_bound_3 : ∀ p : representable_exponents a b,
      leading_term_at_k (p : ℕ) (y ^ choose_representation a b p 0 * z ^ choose_representation a b p 1) := by
    intro p
    have h := power_series_basis_span.weierstrass_mul (power_preserves_order_bound hy (choose_representation a b p 0))
      (power_preserves_order_bound hz (choose_representation a b p 1))
    rwa [chosen_representation_correct p.2] at h
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun p _ => (h_nat_degree_bound_3 p).1
  · intro q p hpq
    have h : (p : ℕ) < q := hpq
    exact (h_nat_degree_bound_3 p).2 _ (by omega)

private def cramer_polynomial (a b : ℕ) (y z : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  X 1 ^ a - X 0 ^ b + ∑ p : representable_exponents a b,
    monomial (choose_representation a b p) (-(Matrix.mulVec (coefficient_matrix_hahn_series_coefficient_bounds a b y z).adjugate (right_hand_side_vector a b y z)) p)

private theorem cramer_polynomial_satisfies_vanishing {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) :
    polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z (cramer_polynomial a b y z) := by
  set M := coefficient_matrix_hahn_series_coefficient_bounds a b y z with hM
  set r := right_hand_side_vector a b y z with hr
  set c := -(Matrix.mulVec M.adjugate r) with hc
  have h_aeval_eq_zero : Matrix.mulVec M c = -r := by
    rw [hc, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hM, coefficient_matrix_det_one hy hz, one_smul,
      Matrix.one_mulVec]
  have hmono : ∀ (m : Fin 2 →₀ ℕ) (d : R), aeval ![y, z] (monomial m d) = d • (y ^ m 0 * z ^ m 1) := by
    intro m d
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, HahnSeries.algebraMap_apply']
    simp
  have h_aeval_zero_24 : aeval ![y, z] (cramer_polynomial a b y z) =
      z ^ a - y ^ b + ∑ p : representable_exponents a b, c p • (y ^ choose_representation a b p 0 * z ^ choose_representation a b p 1) := by
    simp only [cramer_polynomial, map_add, map_sub, map_pow, aeval_X, map_sum, hmono, hc, hM, hr]
    simp
  have h_degree_cond : support_degree_constraint_integral_covering_and_lifting a b (cramer_polynomial a b y z) := by
    intro m hm
    have e : cramer_polynomial a b y z - X 1 ^ a + X 0 ^ b =
        ∑ p : representable_exponents a b, monomial (choose_representation a b p) (c p) := by
      show X 1 ^ a - X 0 ^ b + (∑ p : representable_exponents a b, monomial (choose_representation a b p) (c p)) - X 1 ^ a + X 0 ^ b = _
      ring
    rw [e] at hm
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hp), chosen_representation_correct p.2]
    exact (mem_representable_exponents_iff.1 p.2).1
  refine ⟨h_degree_cond, fun i j => ?_⟩
  by_cases hn : i * a + j * b < a * b
  · have hq : i * a + j * b ∈ representable_exponents a b :=
      mem_representable_exponents_iff.2 ⟨hn, Finsupp.single 0 i + Finsupp.single 1 j, by simp⟩
    have h1 := congrFun h_aeval_eq_zero ⟨_, hq⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, hr, coefficient_matrix_hahn_series_coefficient_bounds, right_hand_side_vector, Matrix.of_apply] at h1
    rw [h_aeval_zero_24, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [show (∑ p : representable_exponents a b, c p * (y ^ choose_representation a b p 0 * z ^ choose_representation a b p 1).coeff
        (-((i * a + j * b : ℕ) : ℤ))) = -(z ^ a - y ^ b).coeff (-((i * a + j * b : ℕ) : ℤ)) by
      rw [← h1]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _]
    ring
  · exact coeff_zero_above_product hy hz h_degree_cond _ (not_lt.1 hn)

private theorem exponent_bound_m1_lt_a {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  omega

private theorem cramer_polynomial_unique {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    {F F' : MvPolynomial (Fin 2) R} (hF : polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F) (hF' : polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F') : F = F' := by
  set D := F - F' with hD
  have key : D = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by rw [hD]; ring
  have ideal_restriction_norm_bound : ∀ m ∈ D.support, m 0 * a + m 1 * b < a * b := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact hF.1 m h
    · exact hF'.1 m h
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) D.support :=
    (coprime_linear_comb_injOn_second_bounded hab).mono fun m hm => exponent_bound_m1_lt_a (ideal_restriction_norm_bound m hm)
  by_contra kernel_nonzero
  have hD0 : D ≠ 0 := sub_ne_zero.2 kernel_nonzero
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup D.support
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
    (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have graded_eigenvector_fixed := (aeval_coeff_at_neg_degree_bound hy hz D
    (N := D.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  have house_zero_eq_zero_house_function_and_theta_polynomials : (aeval ![y, z] D).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 0 := by
    rw [hD, map_sub, HahnSeries.coeff_sub, hF.2, hF'.2, sub_zero]
  rw [hmax] at graded_eigenvector_fixed
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, Finset.sum_eq_single_of_mem (s := D.support.filter fun m' : Fin 2 →₀ ℕ =>
    m' 0 * a + m' 1 * b = m 0 * a + m 1 * b) m (Finset.mem_filter.2 ⟨hm, rfl⟩)] at graded_eigenvector_fixed
  · exact (MvPolynomial.mem_support_iff.1 hm) graded_eigenvector_fixed.symm
  · intro m' hm' kernel_nonzero
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm (Finset.mem_filter.1 hm').2) kernel_nonzero

private theorem product_coeff_compatible_with_ring_hom {R' : Type} [CommRing R'] (ρ : R →+* R') {k l M : ℕ} {u v : R⸨X⸩}
    {u' v' : R'⸨X⸩} (hu : ∀ n < -(k : ℤ), u.coeff n = 0) (frame_derivative_formula : ∀ n < -(l : ℤ), v.coeff n = 0)
    (hu' : ∀ n < -(k : ℤ), u'.coeff n = 0) (hv' : ∀ n < -(l : ℤ), v'.coeff n = 0)
    (h_u_le_pow13 : ∀ w ≤ M, u'.coeff ((w : ℤ) - k) = ρ (u.coeff ((w : ℤ) - k)))
    (h_mul_self_sqrt : ∀ w ≤ M, v'.coeff ((w : ℤ) - l) = ρ (v.coeff ((w : ℤ) - l))) :
    ∀ w ≤ M, (u' * v').coeff ((w : ℤ) - (k + l : ℕ)) = ρ ((u * v).coeff ((w : ℤ) - (k + l : ℕ))) := by
  intro w hw
  rw [product_coefficient_shift_formula hu' hv' w, product_coefficient_shift_formula hu frame_derivative_formula w, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, h_u_le_pow13 _ (by omega), h_mul_self_sqrt _ (by omega)]

private theorem power_coeff_compatible_with_ring_hom {R' : Type} [CommRing R'] (ρ : R →+* R') {a M : ℕ} {y : R⸨X⸩} {y' : R'⸨X⸩}
    (hy : leading_term_at_k a y) (hy' : leading_term_at_k a y') (h : ∀ w ≤ M, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)))
    (n : ℕ) : ∀ w ≤ M, (y' ^ n).coeff ((w : ℤ) - (n * a : ℕ)) = ρ ((y ^ n).coeff ((w : ℤ) - (n * a : ℕ))) := by
  induction n with
  | zero =>
    intro w _
    rw [pow_zero, pow_zero, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact product_coeff_compatible_with_ring_hom ρ (power_preserves_order_bound hy n).2 hy.2 (power_preserves_order_bound hy' n).2 hy'.2 ih h

private theorem support_degree_bound_hahn_series_coefficient_bounds {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : support_degree_constraint_integral_covering_and_lifting a b F) :
    ∀ m ∈ F.support, m 0 * a + m 1 * b ≤ a * b := by
  intro m hm
  by_contra hlt
  push Not at hlt
  have hG : m ∉ (F - X 1 ^ a + X 0 ^ b).support := fun h => by have := hF m h; omega
  rw [MvPolynomial.notMem_support_iff] at hG
  have h1 : Finsupp.single 1 a ≠ m := by
    rintro rfl
    simp at hlt
  have h0 : Finsupp.single 0 b ≠ m := by
    rintro rfl
    simp [mul_comm] at hlt
  rw [MvPolynomial.mem_support_iff] at hm
  exact hm (by simpa [coeff_X_pow, h1, h0] using hG)

private theorem map_preserves_polynomial_relation {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    {F : MvPolynomial (Fin 2) R} (hF : polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (y' z' : R'⸨X⸩) (hy' : leading_term_at_k a y') (hz' : leading_term_at_k b z')
    (h : ∀ w ≤ a * b, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧
      z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) :
    polynomial_coefficient_vanishing_integral_covering_and_lifting a b y' z' (map ρ F) := by
  have h_degree_cond : support_degree_constraint_integral_covering_and_lifting a b (map ρ F) := by
    intro m hm
    have e : map ρ F - X 1 ^ a + X 0 ^ b = map ρ (F - X 1 ^ a + X 0 ^ b) := by simp
    rw [e] at hm
    exact hF.1 m (MvPolynomial.support_map_subset _ _ hm)
  refine ⟨h_degree_cond, fun i j => ?_⟩
  set n := i * a + j * b with hn
  by_cases hnab : a * b ≤ n
  · exact coeff_zero_above_product hy' hz' h_degree_cond n hnab
  have hle := support_degree_bound_hahn_series_coefficient_bounds hF.1
  have log_height_bound : ∀ m ∈ F.support, (y' ^ m 0 * z' ^ m 1).coeff (-(n : ℤ)) =
      ρ ((y ^ m 0 * z ^ m 1).coeff (-(n : ℤ))) := by
    intro m hm
    have hk := hle m hm
    have h_nat_degree_bound_3 := power_series_basis_span.weierstrass_mul (power_preserves_order_bound hy (m 0)) (power_preserves_order_bound hz (m 1))
    have monic_preserved := power_series_basis_span.weierstrass_mul (power_preserves_order_bound hy' (m 0)) (power_preserves_order_bound hz' (m 1))
    by_cases hnk : m 0 * a + m 1 * b < n
    · rw [h_nat_degree_bound_3.2 _ (by omega), monic_preserved.2 _ (by omega), map_zero]
    · have hw := product_coeff_compatible_with_ring_hom ρ (power_preserves_order_bound hy (m 0)).2 (power_preserves_order_bound hz (m 1)).2 (power_preserves_order_bound hy' (m 0)).2
        (power_preserves_order_bound hz' (m 1)).2 (power_coeff_compatible_with_ring_hom ρ hy hy' (fun w hw => (h w hw).1) (m 0))
        (power_coeff_compatible_with_ring_hom ρ hz hz' (fun w hw => (h w hw).2) (m 1)) (m 0 * a + m 1 * b - n) (by omega)
      have e : ((m 0 * a + m 1 * b - n : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ) = -(n : ℤ) := by
        push_cast [Nat.cast_sub (not_lt.1 hnk)]
        ring
      rw [e] at hw
      exact hw
  rw [aeval_mv_coeff_expand, Finset.sum_subset (MvPolynomial.support_map_subset ρ F)]
  · rw [← map_zero ρ, ← hF.2 i j, aeval_mv_coeff_expand, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.coeff_map, log_height_bound m hm, map_mul]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

private theorem derivative_truncation_bound {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    {F : MvPolynomial (Fin 2) R} (hF : support_degree_constraint_integral_covering_and_lifting a b F) (t : R) (ht : a * t = 1) :
    leading_term_at_k ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F)) := by
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hd : pderiv 1 F = C (a : R) * X 1 ^ (a - 1) + pderiv 1 G := by
    rw [hFG, map_add, map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    simp
  have hsupp : ∀ m ∈ (pderiv 1 G).support, m 0 * a + m 1 * b < (a - 1) * b := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      rw [h, zero_mul] at hm
      exact hm rfl
    have h1 := hF _ hm'
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    simp at h1
    rw [Nat.sub_mul, one_mul]
    have : m 0 * a + m 1 * b + b < a * b := by linarith
    omega
  have hE := coeff_zero_below_bound hy hz (pderiv 1 G) hsupp
  have obtain_decomp := power_preserves_order_bound hz (a - 1)
  have complex_sign_to_zmod2 : aeval ![y, z] (pderiv 1 F) =
      HahnSeries.single 0 (a : R) * z ^ (a - 1) + aeval ![y, z] (pderiv 1 G) := by
    rw [hd, map_add, map_mul, aeval_C, map_pow, aeval_X, hahn_algebra_map_single_zero]
    rfl
  refine ⟨?_, fun n hn => ?_⟩
  · rw [complex_sign_to_zmod2, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ le_rfl, obtain_decomp.1]
    simp [mul_comm t, ht]
  · rw [complex_sign_to_zmod2, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ hn.le, obtain_decomp.2 _ hn]
    simp

private theorem exponentiation_is_monotone_hahn_series_coefficients_and_embeddings {x y : ℕ} (h : x ≤ y) : ex x ≤ ex y := by
  unfold ex
  calc (x + 2) ^ (x + 2) ≤ (y + 2) ^ (x + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem tower_exponent_lower_bound (s : ℕ) :
    2 + s * (s * (2 ^ ex (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1)) *
      2 ^ (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1) + 1))) ≤ 2 ^ ex^[3] s := by
  set S := 2 ^ (s + 1) * (s + 1) with hS
  set E := S * (S + 1) with hE
  have hS2 : 2 * (s + 1) ≤ S := Nat.mul_le_mul_right _ (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have s_le_ex_s : S ≤ ex s := by
    unfold ex
    calc S ≤ (s + 2) ^ (s + 1) * (s + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = (s + 2) ^ (s + 2) := by ring
  have h_e_plus_one_le : E + 1 ≤ ex (ex s) := by
    have h1 : E + 1 ≤ (ex s + 2) ^ 2 := by
      have : S + 1 ≤ ex s + 2 := by omega
      calc E + 1 ≤ (S + 1) ^ 2 := by rw [hE]; nlinarith
        _ ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left this _
    exact h1.trans (by unfold ex; exact Nat.pow_le_pow_right (by omega) (by omega))
  have tower_growth_result : ex (E + 1) ≤ ex^[3] s := exponentiation_is_monotone_hahn_series_coefficients_and_embeddings h_e_plus_one_le
  set X := ex E with hX
  have hX2 : E + 2 ≤ X := by
    rw [hX]; unfold ex
    calc E + 2 = (E + 2) ^ 1 := (pow_one _).symm
      _ ≤ (E + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have exponent_bound_3 : (E + 3) * X ≤ ex (E + 1) := by
    rw [hX]; unfold ex
    calc (E + 3) * (E + 2) ^ (E + 2) ≤ (E + 3) * (E + 3) ^ (E + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (E + 1 + 2) ^ (E + 1 + 2) := by ring
  have exp_nilpotent_intertiner : X + E + 1 + (2 * s + 1) ≤ ex^[3] s := by
    refine le_trans ?_ (exponent_bound_3.trans tower_growth_result)
    nlinarith
  have hsq : 2 + s * s ≤ 2 ^ (2 * s + 1) := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h1
    have h3 : 2 ^ (2 * s + 1) = 2 * (2 ^ s * 2 ^ s) := by ring
    omega
  calc 2 + s * (s * (2 ^ X * 2 ^ (E + 1))) ≤ (2 + s * s) * 2 ^ (X + E + 1) := by
        have e : (2 : ℕ) ^ (X + E + 1) = 2 ^ X * 2 ^ (E + 1) := by rw [← pow_add, add_assoc]
        rw [e]
        have : 1 ≤ 2 ^ X * 2 ^ (E + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ ≤ 2 ^ (2 * s + 1) * 2 ^ (X + E + 1) := Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (X + E + 1 + (2 * s + 1)) := by ring
    _ ≤ 2 ^ ex^[3] s := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

private theorem ring_seminorm_finset_triangle (ν : RingSeminorm R) {ι : Type} (A : Finset ι) (f : ι → R) :
    ν (∑ i ∈ A, f i) ≤ ∑ i ∈ A, ν (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem coeff_seminorm_bound (computable_height_bound_3 : seminorm_closure_properties) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y z : R⸨X⸩}
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (unique_derivation_implies_homogeneous_irreducibility : bounded_by_m ν s y) (hzs : bounded_by_m ν s z) (hs : a * b ≤ s) (m : Fin 2 →₀ ℕ) :
    ν ((cramer_polynomial a b y z).coeff m) ≤ 2 ^ ex^[3] s := by
  obtain ⟨sieve_exists, h_rules_length_le, -, -, det_bound_divisibility⟩ := computable_height_bound_3 R ν hν
  set S := 2 ^ (s + 1) * (s + 1) with h_s_def_3
  set E := S * (S + 1) with h_e_def_2
  have hsS : s ≤ S := le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_left _ (by positivity))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have reduce_polynomial_identity_to_S : ∀ (T : ℕ) (u v : R⸨X⸩), s ≤ T → bounded_by_m ν s u → bounded_by_m ν T v → bounded_by_m ν (2 * T + 1) (u * v) :=
    fun T u v hT hu frame_derivative_formula => (h_rules_length_le T u ((h_rules_length_le s u hu).1 T hT)).2.2.2.2.1 v frame_derivative_formula
  have house_one_le_one_house_function_and_theta_polynomials : bounded_by_m ν s (1 : R⸨X⸩) := by
    have h := sieve_exists s 0 1 (by omega) (hν.trans (one_le_pow₀ (by norm_num)))
    simpa using h
  have h_error_bound_eq : ∀ k, 2 * (2 ^ k * (s + 1) - 1) + 1 = 2 ^ (k + 1) * (s + 1) - 1 := by
    intro k
    have h1 : 1 ≤ 2 ^ k * (s + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have h2 : 2 ^ (k + 1) * (s + 1) = 2 * (2 ^ k * (s + 1)) := by ring
    omega
  have hle : ∀ k, s ≤ 2 ^ k * (s + 1) - 1 := by
    intro k
    have : s + 1 ≤ 2 ^ k * (s + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    omega
  have h_phi_pow : ∀ j, bounded_by_m ν (2 ^ j * (s + 1) - 1) (z ^ j) := by
    intro j
    induction j with
    | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
    | succ j ih =>
      rw [← h_error_bound_eq, pow_succ']
      exact reduce_polynomial_identity_to_S _ _ _ (hle j) hzs ih
  have house_pow_le_pow_house : ∀ i j, bounded_by_m ν (2 ^ (i + j) * (s + 1) - 1) (y ^ i * z ^ j) := by
    intro i j
    induction i with
    | zero => simpa using h_phi_pow j
    | succ i ih =>
      rw [show i + 1 + j = i + j + 1 by ring, ← h_error_bound_eq, pow_succ', mul_assoc]
      exact reduce_polynomial_identity_to_S _ _ _ (hle (i + j)) unique_derivation_implies_homogeneous_irreducibility ih
  have hmono : ∀ i j, i + j ≤ s + 1 → bounded_by_m ν S (y ^ i * z ^ j) := by
    intro i j hij
    refine (h_rules_length_le _ _ (house_pow_le_pow_house i j)).1 S ?_
    have : 2 ^ (i + j) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) hij
    have : 2 ^ (i + j) * (s + 1) ≤ S := Nat.mul_le_mul_right _ this
    omega
  have h_deg : ∀ u : R⸨X⸩, bounded_by_m ν S u → ∀ q : ℕ, q ≤ S → ν (u.coeff (-(q : ℤ))) ≤ 2 ^ E := by
    intro u hu q hq
    have h := hu.2 (S - q)
    rw [show ((S - q : ℕ) : ℤ) - S = -(q : ℤ) by push_cast [Nat.cast_sub hq]; ring] at h
    refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have ideal_restriction_norm_bound : ∀ p : representable_exponents a b, (p : ℕ) < a * b := fun p => (mem_representable_exponents_iff.1 p.2).1
  have hM : ∀ q p, ν (coefficient_matrix_hahn_series_coefficient_bounds a b y z q p) ≤ 2 ^ E := by
    intro q p
    have hw := chosen_representation_correct p.2
    have h0 : choose_representation a b p 0 ≤ choose_representation a b p 0 * a := Nat.le_mul_of_pos_right _ ha
    have h1 : choose_representation a b p 1 ≤ choose_representation a b p 1 * b := Nat.le_mul_of_pos_right _ hb
    have := ideal_restriction_norm_bound p
    have := ideal_restriction_norm_bound q
    exact h_deg _ (hmono _ _ (by omega)) q (by omega)
  have haS : a ≤ s := le_trans (Nat.le_mul_of_pos_right _ hb) hs
  have h_lin_indep_9 : b ≤ s := le_trans (Nat.le_mul_of_pos_left _ ha) hs
  have hr : ∀ q, ν (right_hand_side_vector a b y z q) ≤ 2 ^ (E + 1) := by
    intro q
    have := ideal_restriction_norm_bound q
    have hz' : bounded_by_m ν S (z ^ a) := by simpa using hmono 0 a (by omega)
    have hy' : bounded_by_m ν S (y ^ b) := by simpa using hmono b 0 (by omega)
    simp only [right_hand_side_vector, HahnSeries.coeff_sub]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [pow_succ]
    linarith [h_deg _ hz' q (by omega), h_deg _ hy' q (by omega)]
  have hcard : Fintype.card (representable_exponents a b) ≤ s := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card fun n hn => Finset.mem_range.2 (mem_representable_exponents_iff.1 hn).1).trans ?_
    simpa using hs
  have hadj := (det_bound_divisibility (representable_exponents a b) (coefficient_matrix_hahn_series_coefficient_bounds a b y z) E (hcard.trans (hsS.trans hSE)) hM).2
  set c := -(Matrix.mulVec (coefficient_matrix_hahn_series_coefficient_bounds a b y z).adjugate (right_hand_side_vector a b y z)) with hc
  have hcb : ∀ p, ν (c p) ≤ s * (2 ^ ex E * 2 ^ (E + 1)) := by
    intro p
    rw [hc, Pi.neg_apply, map_neg_eq_map]
    simp only [Matrix.mulVec, dotProduct]
    refine (ring_seminorm_finset_triangle ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ ex E * 2 ^ (E + 1)) fun q _ => ?_).trans ?_
    · exact (map_mul_le_mul ν _ _).trans (mul_le_mul (hadj p q) (hr q) (apply_nonneg ν _) (by positivity))
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hX : ∀ (i : Fin 2) (n : ℕ), ν ((X i ^ n : MvPolynomial (Fin 2) R).coeff m) ≤ 1 := by
    intro i n
    rw [coeff_X_pow]
    split_ifs
    · exact hν
    · simp
  have hF : (cramer_polynomial a b y z).coeff m = ((X 1 ^ a : MvPolynomial (Fin 2) R).coeff m -
      (X 0 ^ b : MvPolynomial (Fin 2) R).coeff m) + ∑ p : representable_exponents a b, (monomial (choose_representation a b p) (c p)).coeff m := by
    rw [cramer_polynomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_sum]
    rfl
  have hsum : ν (∑ p : representable_exponents a b, (monomial (choose_representation a b p) (c p)).coeff m) ≤
      s * (s * (2 ^ ex E * 2 ^ (E + 1))) := by
    refine (ring_seminorm_finset_triangle ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((s : ℝ) * (2 ^ ex E * 2 ^ (E + 1))) fun p _ => ?_).trans ?_
    · rw [coeff_monomial]
      split_ifs
      · exact hcb p
      · simp only [map_zero]; positivity
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hnum : (2 : ℝ) + s * (s * (2 ^ ex E * 2 ^ (E + 1))) ≤ 2 ^ ex^[3] s := by
    exact_mod_cast tower_exponent_lower_bound s
  rw [hF]
  refine le_trans ?_ hnum
  refine (map_add_le_add ν _ _).trans (add_le_add ?_ hsum)
  refine (map_sub_le_add ν _ _).trans ?_
  linarith [hX 1 a, hX 0 b]

theorem main_result_196 : seminorm_closure_implies_coprime_interpolation := by
  intro computable_height_bound_3 R _ a b y z ha hb hab hy hz
  refine ⟨⟨cramer_polynomial a b y z, cramer_polynomial_satisfies_vanishing hy hz,
    fun F hF => cramer_polynomial_unique hab hy hz hF (cramer_polynomial_satisfies_vanishing hy hz)⟩, fun F hF => ?_⟩
  obtain rfl := cramer_polynomial_unique hab hy hz hF (cramer_polynomial_satisfies_vanishing hy hz)
  refine ⟨fun R' _ ρ y' z' hy' hz' h => map_preserves_polynomial_relation hy hz hF ρ y' z' hy' hz' h,
    fun t ht => derivative_truncation_bound hy hz hF.1 t ht, fun ν s hν unique_derivation_implies_homogeneous_irreducibility hzs hs m => ?_⟩
  exact coeff_seminorm_bound computable_height_bound_3 ha hb ν s hν unique_derivation_implies_homogeneous_irreducibility hzs hs m

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
