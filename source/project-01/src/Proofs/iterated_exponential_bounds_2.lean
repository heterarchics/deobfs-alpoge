module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.coeff_sum_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial height_bound_roth_theorem

section step_finite_decomposition

def exponential_bound_u (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def iterated_exponential_bound_gaussian_theta_transformations (M k : ℕ) : ℕ := exponential_bound_u^[k] M

private theorem poly_bound_by_ack {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ exponential_bound_u u :=
  Nat.pow_le_pow_right (by omega) he

private theorem ack_dominates_identity (u : ℕ) : u ≤ exponential_bound_u u :=
  le_trans (by rw [pow_one]; omega) (poly_bound_by_ack (u := u) (e := 1) (by omega))

private theorem iterate_ack_zero (M : ℕ) : iterated_exponential_bound_gaussian_theta_transformations M 0 = M := rfl

private theorem iterate_ack_succ (M k : ℕ) : iterated_exponential_bound_gaussian_theta_transformations M (k + 1) = exponential_bound_u (iterated_exponential_bound_gaussian_theta_transformations M k) :=
  Function.iterate_succ_apply' exponential_bound_u k M

private theorem iterate_ack_monotone (M : ℕ) {k k' : ℕ} (h : k ≤ k') : iterated_exponential_bound_gaussian_theta_transformations M k ≤ iterated_exponential_bound_gaussian_theta_transformations M k' :=
  (monotone_nat_of_le_succ fun j => by rw [iterate_ack_succ]; exact ack_dominates_identity _) h

private theorem iterate_ack_dominates_start (M k : ℕ) : M ≤ iterated_exponential_bound_gaussian_theta_transformations M k :=
  iterate_ack_monotone M (Nat.zero_le k)

private theorem sum_bound_by_ack {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ exponential_bound_u u :=
  le_trans (by nlinarith) (poly_bound_by_ack (u := u) (e := 2) (by omega))

private theorem product_shift_bound_by_ack {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ exponential_bound_u u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (poly_bound_by_ack (u := u) (e := 2) (by omega))

private theorem product_bound_by_ack {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ exponential_bound_u u :=
  le_trans (by nlinarith) (product_shift_bound_by_ack hs ht)

private theorem power_bound_by_ack {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ exponential_bound_u u :=
  (Nat.pow_le_pow_left (by omega) t).trans (poly_bound_by_ack (by omega))

private theorem mixed_product_power_bound_by_ack {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ exponential_bound_u u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ exponential_bound_u u := poly_bound_by_ack (by omega)

private theorem factorial_power_bound_by_ack {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ exponential_bound_u u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ exponential_bound_u u := poly_bound_by_ack (by omega)

private theorem ack_is_primrec : Primrec exponential_bound_u := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (house_pow_le_pow_house.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem iterate_ack_is_primrec (k : ℕ) : Primrec (exponential_bound_u^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact ack_is_primrec.comp ih

end step_finite_decomposition

section section_start_12

variable {σ : Type*} {M k : ℕ}

private def bounded_degree_condition_gaussian_theta_transformations (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (iterated_exponential_bound_gaussian_theta_transformations M k) (iterated_exponential_bound_gaussian_theta_transformations M k) p

private def poly_bounded_coeff_gaussian_theta_transformations_2 (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  bounded_degree_coeff_height (iterated_exponential_bound_gaussian_theta_transformations M k) (iterated_exponential_bound_gaussian_theta_transformations M k) P

private theorem bounded_degree_condition_gaussian_theta_transformations.mono {p : MvPolynomial σ ℤ} (h : bounded_degree_condition_gaussian_theta_transformations M k p) {k' : ℕ} (hk : k ≤ k') :
    bounded_degree_condition_gaussian_theta_transformations M k' p :=
  bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.mono h (iterate_ack_monotone M hk) (iterate_ack_monotone M hk)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : poly_bounded_coeff_gaussian_theta_transformations_2 M k P) {k' : ℕ}
    (hk : k ≤ k') : poly_bounded_coeff_gaussian_theta_transformations_2 M k' P :=
  bounded_degree_coeff_height.mono h (iterate_ack_monotone M hk) (iterate_ack_monotone M hk)

private theorem bounded_degree_condition_gaussian_theta_transformations.X (hM : 2 ≤ M) (i : σ) : bounded_degree_condition_gaussian_theta_transformations M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.X i).mono (by rw [iterate_ack_zero]; omega) (by rw [iterate_ack_zero]; omega)

private theorem bounded_degree_condition_gaussian_theta_transformations.one_2 (hM : 2 ≤ M) : bounded_degree_condition_gaussian_theta_transformations M k (1 : MvPolynomial σ ℤ) :=
  (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.one_2 _).mono le_rfl ((by omega : 1 ≤ M).trans (iterate_ack_dominates_start M k))

private theorem bounded_degree_condition_gaussian_theta_transformations.add {p q : MvPolynomial σ ℤ} (hp : bounded_degree_condition_gaussian_theta_transformations M k p) (hq : bounded_degree_condition_gaussian_theta_transformations M k q) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) (p + q) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (hp.add hq).mono (max_le (ack_dominates_identity _) (ack_dominates_identity _)) (sum_bound_by_ack le_rfl le_rfl)

private theorem bounded_degree_condition_gaussian_theta_transformations.sub_2 {p q : MvPolynomial σ ℤ} (hp : bounded_degree_condition_gaussian_theta_transformations M k p) (hq : bounded_degree_condition_gaussian_theta_transformations M k q) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) (p - q) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (hp.sub_2 hq).mono (max_le (ack_dominates_identity _) (ack_dominates_identity _)) (sum_bound_by_ack le_rfl le_rfl)

private theorem bounded_degree_condition_gaussian_theta_transformations.mul {p q : MvPolynomial σ ℤ} (hp : bounded_degree_condition_gaussian_theta_transformations M k p) (hq : bounded_degree_condition_gaussian_theta_transformations M k q) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) (p * q) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (hp.mul hq).mono (sum_bound_by_ack le_rfl le_rfl) (product_bound_by_ack le_rfl le_rfl)

private theorem bounded_degree_condition_gaussian_theta_transformations.pow {p : MvPolynomial σ ℤ} (hp : bounded_degree_condition_gaussian_theta_transformations M k p) {n : ℕ}
    (hn : n ≤ iterated_exponential_bound_gaussian_theta_transformations M k) : bounded_degree_condition_gaussian_theta_transformations M (k + 1) (p ^ n) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (hp.pow n).mono (product_bound_by_ack hn le_rfl) (power_bound_by_ack le_rfl hn)

private theorem bounded_degree_condition_gaussian_theta_transformations.prod_2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ iterated_exponential_bound_gaussian_theta_transformations M k) (h : ∀ i ∈ s, bounded_degree_condition_gaussian_theta_transformations M k (f i)) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) (∏ i ∈ s, f i) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.prod_2 s f h).mono (product_bound_by_ack hs le_rfl) (power_bound_by_ack le_rfl hs)

private theorem bounded_degree_condition_gaussian_theta_transformations.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ iterated_exponential_bound_gaussian_theta_transformations M k) (h : ∀ i j, bounded_degree_condition_gaussian_theta_transformations M k (A i j)) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) A.det := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.det A h).mono (product_bound_by_ack hn le_rfl)
    (factorial_power_bound_by_ack le_rfl hn)

private theorem bounded_degree_condition_gaussian_theta_transformations.shift_degree_to_sup_n {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : bounded_degree_condition_gaussian_theta_transformations M k E) : bounded_degree_condition_gaussian_theta_transformations M (k + 1) (shift_degree_to_sup_n T n E) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (h.shift_degree_to_sup_n T n).mono (by rw [two_mul]; exact sum_bound_by_ack le_rfl le_rfl) (ack_dominates_identity _)

private theorem bounded_degree_condition_gaussian_theta_transformations.mv_bounded_trunc {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : bounded_degree_condition_gaussian_theta_transformations M k E) (hK : K ≤ iterated_exponential_bound_gaussian_theta_transformations M k) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) (mv_bounded_trunc T n K E) := by
  unfold bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (h.mv_bounded_trunc T n K).mono (sum_bound_by_ack le_rfl hK) (ack_dominates_identity _)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : poly_bounded_coeff_gaussian_theta_transformations_2 M k P) (n : ℕ) :
    bounded_degree_condition_gaussian_theta_transformations M k (P.coeff n) :=
  bounded_degree_coeff_height.coeff h n

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.C {p : MvPolynomial σ ℤ} (h : bounded_degree_condition_gaussian_theta_transformations M k p) : poly_bounded_coeff_gaussian_theta_transformations_2 M k (Polynomial.C p) :=
  bounded_degree_coeff_height.C h

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.X (hM : 2 ≤ M) : poly_bounded_coeff_gaussian_theta_transformations_2 M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  bounded_degree_coeff_height.X.mono ((by omega : 1 ≤ M).trans (iterate_ack_dominates_start M k))
    ((by omega : 1 ≤ M).trans (iterate_ack_dominates_start M k))

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.bounded_poly_X_pow (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ iterated_exponential_bound_gaussian_theta_transformations M k) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (bounded_degree_coeff_height.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (iterate_ack_dominates_start M k))

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P)
    (hQ : poly_bounded_coeff_gaussian_theta_transformations_2 M k Q) : poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (P + Q) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (hP.add hQ).mono (max_le (ack_dominates_identity _) (ack_dominates_identity _)) (sum_bound_by_ack le_rfl le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.sub_2 {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P)
    (hQ : poly_bounded_coeff_gaussian_theta_transformations_2 M k Q) : poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (P - Q) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (hP.sub_2 hQ).mono (max_le (ack_dominates_identity _) (ack_dominates_identity _)) (sum_bound_by_ack le_rfl le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P)
    (hQ : poly_bounded_coeff_gaussian_theta_transformations_2 M k Q) : poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (P * Q) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (hP.mul hQ).mono (sum_bound_by_ack le_rfl le_rfl) (product_bound_by_ack le_rfl le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P) {n : ℕ}
    (hn : n ≤ iterated_exponential_bound_gaussian_theta_transformations M k) : poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (P ^ n) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (hP.pow n).mono (product_bound_by_ack hn le_rfl) (power_bound_by_ack le_rfl hn)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.G_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ iterated_exponential_bound_gaussian_theta_transformations M k) (h : ∀ i ∈ s, poly_bounded_coeff_gaussian_theta_transformations_2 M k (f i)) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (∑ i ∈ s, f i) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (bounded_degree_coeff_height.G_sum s f h).mono (ack_dominates_identity _) (product_bound_by_ack hs le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.bounded_poly_derivative {P : Polynomial (MvPolynomial σ ℤ)} (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (Polynomial.derivative P) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact hP.bounded_poly_derivative.mono (ack_dominates_identity _) (product_bound_by_ack le_rfl le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P)
    (hQ : poly_bounded_coeff_gaussian_theta_transformations_2 M k Q) : poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (P.comp Q) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (product_shift_bound_by_ack le_rfl le_rfl))
    (mixed_product_power_bound_by_ack le_rfl le_rfl le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.mod_remainder {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : poly_bounded_coeff_gaussian_theta_transformations_2 M k c) (hP : poly_bounded_coeff_gaussian_theta_transformations_2 M k P) : poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (P %ₘ c) := by
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 at *; rw [iterate_ack_succ]
  exact (bounded_degree_coeff_height.mod_remainder hc hcs hP).mono (product_shift_bound_by_ack le_rfl le_rfl)
    (mixed_product_power_bound_by_ack le_rfl le_rfl le_rfl)

private theorem poly_bounded_coeff_gaussian_theta_transformations_2.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : bounded_degree_condition_gaussian_theta_transformations M k G) (hx : ∀ v, poly_bounded_coeff_gaussian_theta_transformations_2 M k (x v)) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold poly_bounded_coeff_gaussian_theta_transformations_2 bounded_degree_condition_gaussian_theta_transformations at *; rw [iterate_ack_succ]
  exact (bounded_degree_coeff_height.aeval G x hx).mono (product_bound_by_ack hG.1 le_rfl)
    (mixed_product_power_bound_by_ack hG.2 le_rfl hG.1)

private theorem bounded_degree_condition_gaussian_theta_transformations.opaque_real_bound_chain {p : MvPolynomial σ ℤ} (h : bounded_degree_condition_gaussian_theta_transformations M k p) :
    p.totalDegree ≤ iterated_exponential_bound_gaussian_theta_transformations M k ∧ ∀ m, |p.coeff m| ≤ (iterated_exponential_bound_gaussian_theta_transformations M k : ℤ) :=
  ⟨h.1, fun m => bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.coeff_le_bound h m⟩

end section_start_12

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem bounded_poly_from_mv_vec {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (ratio_le_sum_cross : ∀ i, bounded_degree_condition_gaussian_theta_transformations M 0 (v i)) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine poly_bounded_coeff_gaussian_theta_transformations_2.G_sum _ _ (by rw [Finset.card_univ, Fintype.card_fin, iterate_ack_zero]; exact hn)
    fun i _ => ?_
  exact (bounded_degree_coeff_height.bounded_degree_coeff_C_X_pow (ratio_le_sum_cross i) i).mono
    (max_le le_rfl (by rw [iterate_ack_zero]; have := i.2; omega)) le_rfl

private theorem bounded_poly_from_embedding (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → height_bound_roth_theorem 𝒞 d₀ d') :
    poly_bounded_coeff_gaussian_theta_transformations_2 M 1 (poly_from_coefficients_gaussian_theta_transformations fun k => (X (f k) : base_ring_multivariate_polynomial 𝒞 d₀ d')) :=
  bounded_poly_from_mv_vec hd' _ fun _ => bounded_degree_condition_gaussian_theta_transformations.X hM _

private theorem bounded_poly_gaussian_theta_transformations_2 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M 2 (monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((poly_bounded_coeff_gaussian_theta_transformations_2.bounded_poly_X_pow hM (by rw [iterate_ack_zero]; exact hd₀)).mono (by norm_num)).add
    (bounded_poly_from_mv_vec hd₀ _ fun _ => bounded_degree_condition_gaussian_theta_transformations.X hM _)

private theorem bounded_poly_gaussian_theta_transformations_3 (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    poly_bounded_coeff_gaussian_theta_transformations_2 M 2 (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((poly_bounded_coeff_gaussian_theta_transformations_2.bounded_poly_X_pow hM (by rw [iterate_ack_zero]; exact hd')).mono (by norm_num)).add
    (bounded_poly_from_mv_vec hd' _ fun _ => bounded_degree_condition_gaussian_theta_transformations.X hM _)

private theorem char_poly_monic_gaussian_theta_transformations (c : Bool) : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem bounded_poly_gaussian_theta_transformations_4 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → height_bound_roth_theorem 𝒞 d₀ d') :
    poly_bounded_coeff_gaussian_theta_transformations_2 M 4 (poly_eval_in_base c fun k => (X (f k) : base_ring_multivariate_polynomial 𝒞 d₀ d')) := by
  refine poly_bounded_coeff_gaussian_theta_transformations_2.G_sum _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (iterate_ack_dominates_start M 3)
  · exact ((poly_bounded_coeff_gaussian_theta_transformations_2.C (bounded_degree_condition_gaussian_theta_transformations.X hM _)).mono (by norm_num)).mul
      ((bounded_poly_from_embedding hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (iterate_ack_dominates_start M 1))))

private theorem base_case_degree4_bound (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : poly_bounded_coeff_gaussian_theta_transformations_2 M 4 (evaluation_pair (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact bounded_poly_gaussian_theta_transformations_4 hM hd₀ hd' c _
  · exact (bounded_poly_from_embedding hM hd' _).mono (by norm_num)

private theorem step_degree4_to_degree5 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')} (hh : poly_bounded_coeff_gaussian_theta_transformations_2 M k h) (i : Fin d') :
    bounded_degree_condition_gaussian_theta_transformations M (k + 1) (extract_coefficients_gaussian_theta_transformations c h i) :=
  (poly_bounded_coeff_gaussian_theta_transformations_2.mod_remainder (char_poly_monic_gaussian_theta_transformations c) ((bounded_poly_gaussian_theta_transformations_3 hM hd' c).mono hk) hh).coeff i

private theorem triple_step_degree_bound {k : ℕ} {E : base_ring_multivariate_polynomial 𝒞 d₀ d'} (hE : bounded_degree_condition_gaussian_theta_transformations M k E) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 3) (lift_element_gaussian_theta_transformations E) :=
  ((hE.shift_degree_to_sup_n _ _).shift_degree_to_sup_n _ _).shift_degree_to_sup_n _ _

private theorem step_degree4_to_degree5_composite (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')} (hh : poly_bounded_coeff_gaussian_theta_transformations_2 M k h) :
    bounded_degree_condition_gaussian_theta_transformations M (k + 3) (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' h) := by
  refine bounded_degree_condition_gaussian_theta_transformations.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (iterate_ack_dominates_start M _)
  · exact (poly_bounded_coeff_gaussian_theta_transformations_2.mod_remainder (char_poly_monic_gaussian_theta_transformations c) ((bounded_poly_gaussian_theta_transformations_3 hM hd' c).mono (by omega))
      ((poly_bounded_coeff_gaussian_theta_transformations_2.bounded_poly_X_pow hM ((le_of_lt j.2).trans (hd'.trans (iterate_ack_dominates_start M k)))).mul hh)).coeff i

private theorem mvpoly_coefficient_degree3_bound {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : bounded_degree_condition_gaussian_theta_transformations M 3 p := by
  have h := bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.height_of_degree_coeff hD hB
  have h1 : N + 1 ≤ iterated_exponential_bound_gaussian_theta_transformations M 1 := by
    rw [iterate_ack_succ, iterate_ack_zero]; exact sum_bound_by_ack hN (by omega)
  have h2 : Fintype.card τ ≤ iterated_exponential_bound_gaussian_theta_transformations M 1 := by
    rw [iterate_ack_succ, iterate_ack_zero, two_mul] at *
    exact hτ.trans (sum_bound_by_ack le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ iterated_exponential_bound_gaussian_theta_transformations M 2 := by
    rw [iterate_ack_succ]; exact power_bound_by_ack h1 h2
  have h4 : N ≤ iterated_exponential_bound_gaussian_theta_transformations M 2 := hN.trans (iterate_ack_dominates_start M 2)
  refine h.mono (hN.trans (iterate_ack_dominates_start M 3)) ?_
  rw [iterate_ack_succ]; exact product_bound_by_ack h3 h4

end Elements

section spec_map_vanishing

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem degree10_bound_with_finset (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_subspace_bound_2 : ∀ G ∈ coeff_invert_map, bounded_degree_condition_gaussian_theta_transformations M 4 G) (hW : ∀ f, bounded_degree_condition_gaussian_theta_transformations M 4 (𝒞.W f)) (c : Bool)
    (i : index_type_abbrev_gaussian_theta_transformations 𝒞 d' coeff_invert_map) :
    bounded_degree_condition_gaussian_theta_transformations M 10 (build_polynomial_by_case (d₀ := d₀) coeff_invert_map g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (step_degree4_to_degree5 hM hd' (by norm_num) c
      ((bounded_poly_gaussian_theta_transformations_2 hM hd₀ c).comp ((bounded_poly_from_embedding hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (step_degree4_to_degree5 hM hd' (by norm_num) c
      (poly_bounded_coeff_gaussian_theta_transformations_2.aeval (h_subspace_bound_2 G.1 G.2) (base_case_degree4_bound hM hd₀ hd' c)) k).mono (by norm_num)
  · refine step_degree4_to_degree5 hM hd' (by norm_num) c (poly_bounded_coeff_gaussian_theta_transformations_2.sub_2 ?_ ?_) k
    · refine poly_bounded_coeff_gaussian_theta_transformations_2.G_sum _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (iterate_ack_dominates_start M 7)
      · exact ((bounded_poly_from_embedding hM hd' _).mono (by norm_num)).mul
          ((poly_bounded_coeff_gaussian_theta_transformations_2.aeval (hW f) (base_case_degree4_bound hM hd₀ hd' c)).pow (hg.trans (iterate_ack_dominates_start M 5)))
    · exact ((bounded_poly_from_embedding hM hd' _).pow (hg.trans (iterate_ack_dominates_start M 1))).mono (by norm_num)

private theorem degree8_bound_weighted (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.action_2 v ≤ M) (i : index_type_B 𝒞 d') :
    bounded_degree_condition_gaussian_theta_transformations M 8 (gen_family_B (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (step_degree4_to_degree5 hM hd' (by norm_num) true
      ((bounded_poly_gaussian_theta_transformations_3 hM hd' false).comp ((bounded_poly_from_embedding hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (step_degree4_to_degree5 hM hd' (by norm_num) true
      (((bounded_poly_from_embedding hM hd' _).comp (bounded_poly_from_embedding hM hd' _)).sub_2
        ((poly_bounded_coeff_gaussian_theta_transformations_2.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine step_degree4_to_degree5 hM hd' (by norm_num) true (poly_bounded_coeff_gaussian_theta_transformations_2.sub_2 ?_ ?_) k
    · exact ((base_case_degree4_bound hM hd₀ hd' false v).comp
        ((bounded_poly_from_embedding hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((bounded_poly_gaussian_theta_transformations_4 hM hd₀ hd' true _).pow
        ((hwt v).trans (iterate_ack_dominates_start M 4))).mul
        ((base_case_degree4_bound hM hd₀ hd' true v).mono (by norm_num))

private theorem degree9_bound_product_constraint (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ iterated_exponential_bound_gaussian_theta_transformations M 5) (c : Bool) :
    bounded_degree_condition_gaussian_theta_transformations M 9 (gen_derivative_power (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  step_degree4_to_degree5_composite hM hd' (by norm_num) c
    (((((bounded_poly_gaussian_theta_transformations_2 hM hd₀ c).bounded_poly_derivative).comp ((bounded_poly_from_embedding hM hd' _).mono (by norm_num))).mul
      ((bounded_poly_from_embedding hM hd' _).mono (by norm_num))).pow hga)

private theorem degree7_bound_base (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    bounded_degree_condition_gaussian_theta_transformations M 7 (gen_base_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  step_degree4_to_degree5_composite hM hd' (by norm_num) true (bounded_poly_gaussian_theta_transformations_4 hM hd₀ hd' true _)

private theorem pair_degree_k_plus_3 {k : ℕ} {E E' : base_ring_multivariate_polynomial 𝒞 d₀ d'} (hE : bounded_degree_condition_gaussian_theta_transformations M k E)
    (h_k_exists_2 : bounded_degree_condition_gaussian_theta_transformations M k E') : bounded_degree_condition_gaussian_theta_transformations M (k + 3) (combine_with_max_degree E E') := by
  have hK : ∀ (T : height_bound_roth_theorem 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (max_degree_under_predicate T E) (max_degree_under_predicate T E') ≤ iterated_exponential_bound_gaussian_theta_transformations M j := fun T _ j hj =>
    max_le ((taylor_coeff_le_total_degree T E).trans (hE.1.trans (iterate_ack_monotone M hj)))
      ((taylor_coeff_le_total_degree T E').trans (h_k_exists_2.1.trans (iterate_ack_monotone M hj)))
  exact ((hE.mv_bounded_trunc _ _ (hK _ k le_rfl)).mv_bounded_trunc _ _ (hK _ (k + 1) (by omega))).mv_bounded_trunc _ _
    (hK _ (k + 2) (by omega))

private theorem nat_value_bounds (𝒞 : Cone) (g e a : ℕ) :
    (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold exponent_formula_gaussian_theta_transformations
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem degree16_bound_six_params (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    bounded_degree_condition_gaussian_theta_transformations M 16 (relation_family (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ iterated_exponential_bound_gaussian_theta_transformations M 5 := by
    refine le_trans ?_ (iterate_ack_monotone M (by norm_num : 1 ≤ 5))
    rw [iterate_ack_succ, iterate_ack_zero]; exact product_bound_by_ack hg ha
  have h2 : iterated_exponential_bound_gaussian_theta_transformations M 1 ≤ iterated_exponential_bound_gaussian_theta_transformations M 7 := iterate_ack_monotone M (by norm_num)
  have h_sum_le_tower : a * g ≤ iterated_exponential_bound_gaussian_theta_transformations M 1 := by
    rw [iterate_ack_succ, iterate_ack_zero]; exact product_bound_by_ack ha hg
  have hw := nat_value_bounds 𝒞 g e a
  have hneg : (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat ≤ iterated_exponential_bound_gaussian_theta_transformations M 7 := by
    refine hw.2.trans (le_trans ?_ (iterate_ack_monotone M (by norm_num : 2 ≤ 7)))
    rw [iterate_ack_succ]; exact product_bound_by_ack h_sum_le_tower (hk₁.trans (iterate_ack_dominates_start M 1))
  have hpos : (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat ≤ iterated_exponential_bound_gaussian_theta_transformations M 7 := by
    refine hw.1.trans (le_trans ?_ (iterate_ack_monotone M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ iterated_exponential_bound_gaussian_theta_transformations M 1 := by
      rw [iterate_ack_succ, iterate_ack_zero]; exact product_bound_by_ack ha he
    rw [iterate_ack_succ]; exact sum_bound_by_ack this ((by omega : 1 ≤ M).trans (iterate_ack_dominates_start M 1))
  have hnum : bounded_degree_condition_gaussian_theta_transformations M 11 (element_positive_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((bounded_degree_condition_gaussian_theta_transformations.X hM _).pow (by rw [iterate_ack_zero]; exact ha')).mono (by norm_num)).mul
      (degree9_bound_product_constraint hM hd₀ hd' hga true)).mul
      (((degree7_bound_base hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : bounded_degree_condition_gaussian_theta_transformations M 11 (element_negative_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((bounded_degree_condition_gaussian_theta_transformations.X hM _).pow (by rw [iterate_ack_zero]; exact ha')).mono (by norm_num)).mul
      (degree9_bound_product_constraint hM hd₀ hd' hga false)).mul
      (((degree7_bound_base hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((bounded_degree_condition_gaussian_theta_transformations.X hM _).mono (k' := 14) (by norm_num)).mul (pair_degree_k_plus_3 hden hnum)).sub_2
      (((bounded_degree_condition_gaussian_theta_transformations.X hM _).mono (k' := 14) (by norm_num)).mul (pair_degree_k_plus_3 hnum hden))
  · exact (((bounded_degree_condition_gaussian_theta_transformations.X hM _).mono (k' := 1) (by norm_num)).sub_2
      ((bounded_degree_condition_gaussian_theta_transformations.X hM _).mul (bounded_degree_condition_gaussian_theta_transformations.X hM _))).mono (by norm_num)
  · exact ((((bounded_degree_condition_gaussian_theta_transformations.X hM _).mul (bounded_degree_condition_gaussian_theta_transformations.X hM _)).add ((bounded_degree_condition_gaussian_theta_transformations.X hM _).mul (bounded_degree_condition_gaussian_theta_transformations.X hM _))).sub_2
      (bounded_degree_condition_gaussian_theta_transformations.one_2 hM)).mono (by norm_num)

private theorem degree17_bound_delta (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : bounded_degree_condition_gaussian_theta_transformations M 4 (𝒞.Δ α)) :
    bounded_degree_condition_gaussian_theta_transformations M 17 (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : bounded_degree_condition_gaussian_theta_transformations M 2 (X (den true) * X (den false) * X inject_unit : base_ring_multivariate_polynomial 𝒞 d₀ d') :=
    ((bounded_degree_condition_gaussian_theta_transformations.X hM _).mul (bounded_degree_condition_gaussian_theta_transformations.X hM _)).mul ((bounded_degree_condition_gaussian_theta_transformations.X hM _).mono (by norm_num))
  have H_product_rule : bounded_degree_condition_gaussian_theta_transformations M 13 (∏ c : Bool,
      lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (monic_polynomial_degree_dprime c))) *
      lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp (poly_from_X_values c))) *
      lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (poly_from_X_values_c c))) := by
    refine bounded_degree_condition_gaussian_theta_transformations.prod_2 _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (iterate_ack_dominates_start M 12)
    · exact (((triple_step_degree_bound (step_degree4_to_degree5_composite hM hd' (by norm_num) c
          (bounded_poly_gaussian_theta_transformations_3 hM hd' c).bounded_poly_derivative)).mono (by norm_num)).mul
        (triple_step_degree_bound (step_degree4_to_degree5_composite hM hd' (by norm_num) c
          ((bounded_poly_gaussian_theta_transformations_2 hM hd₀ c).bounded_poly_derivative.comp
            ((bounded_poly_from_embedding hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((triple_step_degree_bound (step_degree4_to_degree5_composite hM hd' (by norm_num) c
          ((bounded_poly_from_embedding hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul H_product_rule).mul
    ((triple_step_degree_bound (step_degree4_to_degree5_composite hM hd' (by norm_num) true
      (base_case_degree4_bound hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((triple_step_degree_bound (step_degree4_to_degree5_composite hM hd' (by norm_num) true
      (poly_bounded_coeff_gaussian_theta_transformations_2.aeval hΔ (base_case_degree4_bound hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((triple_step_degree_bound (degree7_bound_base hM hd₀ hd')).mono (by norm_num))

end spec_map_vanishing

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem lower_bound_level1 (hM : 2 ≤ M) : 16 ≤ iterated_exponential_bound_gaussian_theta_transformations M 1 := by
  rw [iterate_ack_succ, iterate_ack_zero]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ exponential_bound_u M := poly_bound_by_ack   (by omega)

private theorem upper_bound_level2 (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ iterated_exponential_bound_gaussian_theta_transformations M 2 := by
  refine hx.trans ?_
  rw [iterate_ack_succ]
  exact product_bound_by_ack (lower_bound_level1 hM)
    (by rw [iterate_ack_succ, iterate_ack_zero]; exact product_bound_by_ack le_rfl le_rfl)

private theorem cardinality_bound_gaussian_theta_transformations (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (height_bound_roth_theorem 𝒞 d₀ d') ≤ iterated_exponential_bound_gaussian_theta_transformations M 2 := by
  refine upper_bound_level2 hM ?_
  simp only [height_bound_roth_theorem, index_type_full_gaussian_theta_transformations, index_type_reduced, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem card_bound_for_constrained_polynomial_set (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (alg_elem_in_bot_over_alg_closed : coeff_invert_map.card ≤ M) :
    Fintype.card (case_analysis_sum_type 𝒞 d' coeff_invert_map) ≤ iterated_exponential_bound_gaussian_theta_transformations M 2 := by
  refine upper_bound_level2 hM ?_
  simp only [case_analysis_sum_type, index_type_abbrev_gaussian_theta_transformations, index_type_B, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul alg_elem_in_bot_over_alg_closed hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def auxiliary_bound_function_gaussian_theta_transformations (N a a' : ℕ) : ℕ := iterated_exponential_bound_gaussian_theta_transformations (N + a + a' + 2) 20

private theorem auxiliary_bound_function_computable :
    Computable (fun x : ℕ × ℕ × ℕ => auxiliary_bound_function_gaussian_theta_transformations x.1 x.2.1 x.2.2) :=
  ((iterate_ack_is_primrec 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem auxiliary_bound_satisfies_degree_property : bounded_degree_bound_gaussian_theta_transformations auxiliary_bound_function_gaussian_theta_transformations := by
  intro 𝒞 N d₀ d' g e a a' a₀ α coeff_invert_map alg_elem_in_bot_over_alg_closed h_subspace_bound_2 hθ hη hΦ hk₁ hwt hW hypothesis_ref_4 h_extra_5 hd₀ hd' hg he
  set M := N + a + a' + 2 with matrix_def_proof
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have bounded_degree_gaussian : ∀ G ∈ coeff_invert_map, bounded_degree_condition_gaussian_theta_transformations M 4 G := fun G hG =>
    (mvpoly_coefficient_degree3_bound hM hN hτ (h_subspace_bound_2 G hG).1 (h_subspace_bound_2 G hG).2).mono (by norm_num)
  have hW' : ∀ f, bounded_degree_condition_gaussian_theta_transformations M 4 (𝒞.W f) := fun f =>
    (mvpoly_coefficient_degree3_bound hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : bounded_degree_condition_gaussian_theta_transformations M 4 (𝒞.Δ α) := (mvpoly_coefficient_degree3_bound hM hN hτ hypothesis_ref_4 h_extra_5).mono (by norm_num)
  have action_le_m : ∀ v, 𝒞.action_2 v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (degree17_bound_delta (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(cardinality_bound_gaussian_theta_transformations hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (iterate_ack_monotone M (by norm_num)),
    (card_bound_for_constrained_polynomial_set hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (alg_elem_in_bot_over_alg_closed.trans hN)).trans (iterate_ack_monotone M (by norm_num)), fun j => ?_⟩,
    hU.opaque_real_bound_chain.1, hU.opaque_real_bound_chain.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((triple_step_degree_bound (degree10_bound_with_finset hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) bounded_degree_gaussian hW' c i)).mono (by norm_num)).opaque_real_bound_chain
  · exact ((triple_step_degree_bound (degree8_bound_weighted hM (hd₀.trans hN) (hd'.trans hN) action_le_m i)).mono
      (by norm_num)).opaque_real_bound_chain
  · exact ((degree16_bound_six_params hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).opaque_real_bound_chain

end Final

theorem computable_degree_bound_exists_gaussian_theta_transformations : exists_computable_degree_bound :=
  ⟨auxiliary_bound_function_gaussian_theta_transformations, auxiliary_bound_function_computable, auxiliary_bound_satisfies_degree_property⟩

end bounded_height_framework_2.gaussian_theta_transformations
