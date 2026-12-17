import Proofs.adic_height_growth_bound

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.cubic_dominated_by_u_cubic_dominated_bounds
open height_bound_conjectures_2 NumberField Height Module Finset HahnSeries
open scoped LaurentSeries

variable {F E : Type} [Field F] [Field E]

def monic_of_neg_degree (k : ℕ) (f : F⸨X⸩) : Prop := f.order = -(k : ℤ) ∧ f.leadingCoeff = 1

section
variable {k l : ℕ} {f g : F⸨X⸩}
theorem monic_of_neg_degree.map_ne_x (h : monic_of_neg_degree k f) : f ≠ 0 := leadingCoeff_ne_zero.1 (h.2 ▸ one_ne_zero)
theorem monic_of_neg_degree.mul (h : monic_of_neg_degree k f) (h' : monic_of_neg_degree l g) : monic_of_neg_degree (k + l) (f * g) :=
  ⟨by rw [order_mul h.map_ne_x h'.map_ne_x, h.1, h'.1]; omega, by rw [leadingCoeff_mul, h.2, h'.2, one_mul]⟩
theorem monic_of_neg_degree.pow (h : monic_of_neg_degree k f) : ∀ n, monic_of_neg_degree (k * n) (f ^ n)
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => pow_succ f n ▸ (h.pow n).mul h
theorem lead_condition_iff : monic_of_neg_degree k f ↔ f.coeff (-k) = 1 ∧ ∀ m < -(k : ℤ), f.coeff m = 0 := by
  refine ⟨fun h => ⟨by rw [← h.1, ← leadingCoeff_eq, h.2], fun m a => coeff_eq_zero_of_lt_order (h.1 ▸ a)⟩, fun h => ?_⟩
  have n : f.coeff (-k) ≠ 0 := h.1 ▸ one_ne_zero
  have : f.order = -k := le_antisymm (order_le_of_coeff_ne_zero n) (not_lt.1 fun a =>
    ne_zero_of_coeff_ne_zero n (coeff_order_eq_zero.1 (h.2 _ a)))
  exact ⟨this, by rw [leadingCoeff_eq, this, h.1]⟩
theorem monic_of_neg_degree.add (h : monic_of_neg_degree k f) (h' : monic_of_neg_degree l g) (a : l < k) (c : F) : monic_of_neg_degree k (f + c • g) := by
  rw [lead_condition_iff] at h h' ⊢
  exact ⟨by simp [h.1, h'.2 (-k) (by omega)], fun m b => by simp [h.2 m b, h'.2 m (by omega)]⟩
end

def fin_to_finsupp_bounded_degree_polynomial_finiteness_3 {R : Type} [CommRing R] (x y : R) (k : ℕ) : R := if k = 1 then 0 else x ^ (k / 2 - k % 2) * y ^ (k % 2)

variable {A : Subalgebra F F⸨X⸩} {x y : A}

theorem smul_fst_commutes (c : F) (a : A) : (c • a).1 = c • a.1 :=
  (Algebra.smul_def c a.1).trans ((congrArg (· * a.1) (ofPowerSeries_C c)).trans C_mul_eq_smul)

theorem coeff_order_bound (hx : monic_of_neg_degree 2 x.1) (hy : monic_of_neg_degree 3 y.1) {k : ℕ} (h : k ≠ 1) : monic_of_neg_degree k (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y k).1 := by
  rw [fin_to_finsupp_bounded_degree_polynomial_finiteness_3, ite_eq_right h]
  convert (hx.pow (k / 2 - k % 2)).mul (hy.pow (k % 2)) using 1
  omega

theorem span_by (h : ∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1) (hx : monic_of_neg_degree 2 x.1) (hy : monic_of_neg_degree 3 y.1) : ∀ (N : ℕ) (a : A),
    (∀ m ≤ -(N : ℤ), a.1.coeff m = 0) → ∃ c : ℕ → F, a = ∑ k ∈ range N, c k • fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y k
  | 0, a, z => ⟨0, Subtype.ext (coeff_order_eq_zero.1 (z _ (h _ a.2).1))⟩
  | N + 1, a, z => by
    obtain ⟨c, e⟩ := span_by h hx hy N (a - a.1.coeff (-N) • fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y N) fun m b => by
      by_cases n : N = 1
      · rw [fin_to_finsupp_bounded_degree_polynomial_finiteness_3, ite_eq_left n, smul_zero, sub_zero]
        by_contra u
        have := order_le_of_coeff_ne_zero u
        have := (h _ a.2).2
        exact ne_zero_of_coeff_ne_zero u (coeff_order_eq_zero.1 (z _ (by omega)))
      obtain ⟨u, v⟩ := lead_condition_iff.1 (coeff_order_bound hx hy n)
      rw [Subalgebra.coe_sub, smul_fst_commutes]
      rcases b.lt_or_eq with b | rfl
      · simp [v m b, z m (by omega)]
      · simp [u]
    refine ⟨Function.update c N (a.1.coeff (-N)), ?_⟩
    rw [sum_range_succ, Function.update_self, sum_congr rfl fun k m => by rw [Function.update_of_ne (mem_range.1 m).ne], ← e,
      sub_add_cancel]

theorem zmodq_module_extension [CharZero F] (h : smooth_subalgebra_with_pole_count 1 A) : (∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1) ∧ ∃ (x y : A) (a b : F),
    monic_of_neg_degree 2 x.1 ∧ monic_of_neg_degree 3 y.1 ∧ y ^ 2 = x ^ 3 + algebraMap F A a * x + algebraMap F A b := by
  obtain ⟨k, e⟩ := Set.encard_eq_one.1 h.2.2
  have g : ∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1 := fun f m => ⟨h.2.1 f m, fun z => e.ge rfl _ (pow_mem m k) (by simp [z])⟩
  obtain rfl : 1 = k := e.le fun f m => (g f m).2
  have ex : ∀ k > 1, ∃ x : A, monic_of_neg_degree k x.1 := fun k b => by
    obtain ⟨f, m, z⟩ : ∃ f ∈ A, f.order = -(k : ℤ) := by_contra fun n => b.ne' (e.le fun f m z => n ⟨f, m, z⟩)
    have n : f.coeff (-k) ≠ 0 := fun u => by
      rw [← z, coeff_order_eq_zero] at u
      simp [u] at z
      omega
    exact ⟨(f.coeff (-k))⁻¹ • ⟨f, m⟩, smul_fst_commutes _ (⟨f, m⟩ : A) ▸ lead_condition_iff.2 ⟨by simp [n], fun i u => by simp [coeff_eq_zero_of_lt_order (z ▸ u)]⟩⟩
  obtain ⟨x, hx⟩ := ex 2 (by omega)
  obtain ⟨y, hy⟩ := ex 3 (by omega)
  obtain ⟨c, e⟩ := span_by g hx hy 6 (y ^ 2 - x ^ 3) fun m b => by
    obtain ⟨u, v⟩ := lead_condition_iff.1 (hx.pow 3)
    obtain ⟨u', v'⟩ := lead_condition_iff.1 (hy.pow 2)
    exact sub_eq_zero.2 (b.lt_or_eq.elim (fun b => (v' m b).trans (v m b).symm) fun b => b ▸ u'.trans u.symm)
  obtain ⟨s, t, r, eval_zero_neg_poly_eq_t_minus_three_sq, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve⟩ : ∃ s t r, c 5 = -2 * s ∧ c 3 = -2 * t ∧ c 4 = 3 * r - s ^ 2 :=
    ⟨-c 5 / 2, -c 3 / 2, (c 4 + c 5 ^ 2 / 4) / 3, by ring, by ring, by ring⟩
  refine ⟨g, x + r • x ^ 0, y + s • x + t • x ^ 0, c 2 + 2 * s * t - 3 * r ^ 2, c 0 + t ^ 2 - r ^ 3 - (c 2 + 2 * s * t - 3 * r ^ 2) * r,
    ?_, ?_, ?_⟩
  · rw [Subalgebra.coe_add, smul_fst_commutes]
    exact hx.add (hx.pow 0) two_pos r
  · rw [Subalgebra.coe_add, Subalgebra.coe_add, smul_fst_commutes, smul_fst_commutes]
    exact (hy.add hx (by omega) s).add (hx.pow 0) three_pos t
  simp [sum_range_succ, fin_to_finsupp_bounded_degree_polynomial_finiteness_3, eval_zero_neg_poly_eq_t_minus_three_sq, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, Algebra.smul_def, map_ofNat] at e ⊢
  linear_combination e

theorem step_indicator_diff_orthogonal_pair_lattice_steps {U : ℕ → E⸨X⸩} {e : ℕ → E} {M : ℕ} (h : ∀ k : ℕ, (∀ m < -(k : ℤ), (U k).coeff m = 0) ∧ (M ≤ k → (U k).coeff (-k) ≠ 0)) :
    ∀ N, (∀ m ≤ -(M : ℤ), (∑ k ∈ range (M + N), e k • U k).coeff m = 0) → ∀ k < N, e (M + k) = 0
  | N + 1, z, k, b => by
    have := z (-(M + N : ℕ)) (by omega)
    rw [← add_assoc, sum_range_succ] at this z
    rw [coeff_add, coeff_sum, sum_eq_zero fun i m => by rw [coeff_smul, (h i).1 _ (neg_lt_neg (Int.ofNat_lt.2 (mem_range.1 m))), smul_zero],
      zero_add] at this
    replace this := (mul_eq_zero.1 this).resolve_right ((h _).2 (by omega))
    exact (Nat.lt_succ_iff_lt_or_eq.1 b).elim (step_indicator_diff_orthogonal_pair_lattice_steps h N (by simpa [this] using z) k) (· ▸ this)

variable {v : AbsoluteValue E ℝ} {k l : ℕ} {z w : E}

variable (v k z) in
structure bounded_val_structure : Prop where
  le : v z ≤ 2 ^ k
  int : IsNonarchimedean v → v z ≤ 1
theorem bounded_val_structure.mono (h : bounded_val_structure v k z) (a : k ≤ l := by norm_num) : bounded_val_structure v l z := ⟨h.1.trans (pow_le_pow_right₀ one_le_two a), h.2⟩
theorem bounded_val_structure.add (h : bounded_val_structure v k z) (h' : bounded_val_structure v k w) : bounded_val_structure v (k + 1) (z + w) :=
  ⟨(v.add_le _ _).trans (by rw [pow_succ]; linarith [h.1, h'.1]), fun n => (n _ _).trans (max_le (h.2 n) (h'.2 n))⟩
theorem bounded_val_structure.mul (h : bounded_val_structure v k z) (h' : bounded_val_structure v l w) : bounded_val_structure v (k + l) (z * w) := by
  constructor <;> rw [map_mul]
  exacts [(mul_le_mul h.1 h'.1 (v.nonneg _) (by positivity)).trans_eq (_root_.pow_add _ _ _).symm,
    fun n => mul_le_one₀ (h.2 n) (v.nonneg _) (h'.2 n)]
theorem bounded_val_structure.neg_mem_2 (h : bounded_val_structure v k z) : bounded_val_structure v k (-z) := ⟨v.map_neg z ▸ h.1, v.map_neg z ▸ h.2⟩
theorem bounded_val_structure.eq (h : bounded_val_structure v k z) (e : z = w) : bounded_val_structure v k w := e ▸ h
theorem bounded_val_structure.sub_2 (h : bounded_val_structure v k z) (h' : bounded_val_structure v k w) : bounded_val_structure v (k + 1) (z - w) := sub_eq_add_neg z w ▸ h.add h'.neg_mem_2
theorem bounded_val_of_le_one (h : v z ≤ 1) : bounded_val_structure v 0 z := ⟨h, fun _ => h⟩
theorem bounded_val_structure.pow (h : bounded_val_structure v k z) : ∀ n, bounded_val_structure v (k * n) (z ^ n)
  | 0 => bounded_val_of_le_one (by simp)
  | n + 1 => pow_succ z n ▸ (h.pow n).mul h
theorem bounded_val_finset_sum {ι : Type} (s : Finset ι) {f : ι → E} (h : ∀ i ∈ s, bounded_val_structure v k (f i)) : bounded_val_structure v (k + #s) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact (bounded_val_of_le_one (by simp)).mono
  | cons i s n ih =>
    rw [sum_cons, card_cons]
    exact ((h i (mem_cons_self _ _)).mono).add (ih fun j m => h j (mem_cons_of_mem m))
theorem bounded_val_nat_self (n : ℕ) : bounded_val_structure v n n := by simpa using bounded_val_finset_sum (v := v) (range n) fun _ _ => bounded_val_of_le_one v.map_one.le

section
open PowerSeries
variable {p q : E⟦X⟧}
variable (v k p) in
def coeff_val_bound : Prop := ∀ i ≤ 6, bounded_val_structure v k (coeff i p)
theorem coeff_val_bound.mul (h : coeff_val_bound v k p) (h' : coeff_val_bound v l q) : coeff_val_bound v (k + l + 7) (p * q) := fun i a => by
  rw [PowerSeries.coeff_mul]
  exact (bounded_val_finset_sum _ fun j m => (h _ (by have := mem_antidiagonal.1 m; omega)).mul (h' _ (by have := mem_antidiagonal.1 m; omega))).mono
    (by simp; omega)
theorem coeff_val_bound.borel_step {i : ℕ} {c : E} (h : coeff_val_bound v k (PowerSeries.C c * (X ^ i * p) + X ^ (i + 1) * q)) (h' : coeff_val_bound v 7 p) (e : constantCoeff p = 1)
    (a : i ≤ 6 := by norm_num) : bounded_val_structure v k c ∧ coeff_val_bound v (k + 8) (X ^ (i + 1) * q) := by
  have b : bounded_val_structure v k c := by simpa [coeff_X_pow_mul', e] using h i a
  refine ⟨b, fun j u => ?_⟩
  have : bounded_val_structure v 7 (PowerSeries.coeff j (X ^ i * p)) := by
    rw [coeff_X_pow_mul']
    split_ifs
    exacts [h' _ (by omega), (bounded_val_of_le_one (by simp)).mono]
  simpa using ((h j u).mono).sub_2 (b.mul this)

theorem elliptic_coefficient_valuation_bound {a b r s t : E} (hp : coeff_val_bound v 0 p) (hq : coeff_val_bound v 0 q) (p1 : constantCoeff p = 1) (q_bracket_bound : constantCoeff q = 1)
    (e : (q - .C s * X * p - .C t * X ^ 3) ^ 2 = (p - .C r * X ^ 2) ^ 3 + .C a * X ^ 4 * (p - .C r * X ^ 2) + .C b * X ^ 6) :
    bounded_val_structure v 200 (12 * r) ∧ bounded_val_structure v 700 (144 * a) ∧ bounded_val_structure v 2000 (1728 * b) := by
  have h0 : coeff_val_bound v 15 (q * q - p * p * p) := fun i u =>
    ((((hq.mul hq) i u).mono).sub_2 (((hp.mul hp).mul hp) i u)).eq (map_sub _ _ _).symm
  have m : ∀ {p}, coeff_val_bound v 0 p → coeff_val_bound v 7 p := fun h i u => (h i u).mono
  rw [show q * q - p * p * p = .C (2 * s) * (X ^ 1 * (p * q)) + X ^ (1 + 1) * (.C (-3 * r - s ^ 2) * (p * p) + X * (.C (2 * t) * q +
    X * (.C (3 * r ^ 2 + a - 2 * s * t) * p + X * (X * .C (b - r ^ 3 - a * r - t ^ 2))))) by
      simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat]; linear_combination e] at h0
  have n : ∀ (i : ℕ) (c g h : E⟦X⟧), X ^ i * (c * g + X * h) = c * (X ^ i * g) + X ^ (i + 1) * h := fun _ _ _ _ => by ring
  obtain ⟨a1, h⟩ := h0.borel_step (hp.mul hq) (by simp [p1, q_bracket_bound])
  rw [n] at h
  obtain ⟨a2, h⟩ := h.borel_step (hp.mul hp) (by simp [p1])
  rw [n] at h
  obtain ⟨a3, h⟩ := h.borel_step (m hq) q_bracket_bound
  rw [n] at h
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, h⟩ := h.borel_step (m hp) p1
  have iterate_ack_four_le_ack_six := h 6 le_rfl
  rw [← mul_assoc, ← pow_succ, coeff_mul_C, coeff_X_pow_self, one_mul] at iterate_ack_four_le_ack_six
  have exponential_size_bound : bounded_val_structure v 200 (12 * r) := by
    refine bounded_val_structure.eq ((((bounded_val_nat_self 4).mul a2).neg_mem_2.mono (l := 199)).sub_2 (a1.pow 2).mono) ?_; push_cast; ring
  have product_le_exponential : bounded_val_structure v 700 (144 * a) := by
    refine bounded_val_structure.eq (((((bounded_val_nat_self 144).mul a_le_t_minus_invR_times_J_with_Q).mono (l := 698)).sub_2 ((bounded_val_nat_self 3).mul (exponential_size_bound.pow 2)).mono).add ((bounded_val_nat_self 72).mul (a1.mul a3)).mono) ?_
    push_cast; ring
  refine ⟨exponential_size_bound, product_le_exponential, ?_⟩
  refine bounded_val_structure.eq (((((bounded_val_nat_self 1728).mul iterate_ack_four_le_ack_six).mono (l := 1998)).add (exponential_size_bound.pow 3).mono).add
    ((product_le_exponential.mul exponential_size_bound).mono.add ((bounded_val_nat_self 432).mul (a3.pow 2)).mono)) ?_
  push_cast; ring
end

theorem elliptic_coefficient_valuation_bound_power_series {f g : E⸨X⸩} {a b r s t : E} (hf : monic_of_neg_degree 2 f) (hg : monic_of_neg_degree 3 g) (f1 : ∀ m, v (f.coeff m) ≤ 1)
    (g1 : ∀ m, v (g.coeff m) ≤ 1) (e : (g - C s * f - C t) ^ 2 = (f - C r) ^ 3 + C a * (f - C r) + C b) :
    bounded_val_structure v 200 (12 * r) ∧ bounded_val_structure v 700 (144 * a) ∧ bounded_val_structure v 2000 (1728 * b) := by
  have k : ∀ {n : ℕ} {f : E⸨X⸩}, monic_of_neg_degree n f → (∀ m, v (f.coeff m) ≤ 1) → ∃ p, coeff_val_bound v 0 p ∧ PowerSeries.constantCoeff p = 1 ∧
      ofPowerSeries ℤ E p = ofPowerSeries ℤ E .X ^ n * f := fun {n f} h u => ⟨f.powerSeriesPart,
    fun i _ => bounded_val_of_le_one (by simpa using u _), by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff, ← h.2, leadingCoeff_eq]; simp,
    by rw [LaurentSeries.ofPowerSeries_powerSeriesPart, h.1, ofPowerSeries_X, single_pow]; simp⟩
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := k hf f1
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := k hg g1
  refine elliptic_coefficient_valuation_bound (s := s) (t := t) p1 q_bracket_bound p2 pm_identity (ofPowerSeries_injective (Γ := ℤ) ?_)
  simp only [map_mul, map_sub, map_add, map_pow, ofPowerSeries_C, two_pow_le_ack_three, ev_negation_identity]
  linear_combination ofPowerSeries ℤ E .X ^ 6 * e

variable [Algebra F E] {n : ℕ} {χ : Fin n → A →ₐ[F] E} {a b : F}

variable (χ x a b) in
def scaled_y0 : Option (Option (Fin n)) → E
  | none => (144 * algebraMap F E a) ^ 3
  | some none => (1728 * algebraMap F E b) ^ 2
  | some (some i) => (12 * χ i x) ^ 6

theorem alg_hom_commutes_with_algebra_map_elliptic_curve_height_bounds_3 (ι : A →ₐ[F] E⸨X⸩) (c : F) : ι (algebraMap F A c) = C (algebraMap F E c) := by
  rw [ι.commutes, algebraMap_apply', PowerSeries.algebraMap_apply, ofPowerSeries_C]

variable (h : ∀ f ∈ A, f.order ≤ 0 ∧ f.order ≠ -1) (hx : monic_of_neg_degree 2 x.1) (hy : monic_of_neg_degree 3 y.1) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
include h hx hy

theorem eval_polynomial_family (mu_is_nonzero : μ ≠ 0) (c : A →₀ E) (k : ℕ) : ∃ (N : ℕ) (d : ℕ → E),
    (c.sum fun a e => e • ι a) = ∑ j ∈ range (k + 1 + N), d j • μ ^ j • ι (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y j) ∧
      ∀ i, (c.sum fun a e => e * χ i a) = ∑ j ∈ range (k + 1 + N), d j * μ ^ j * χ i (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y j) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ u ∈ c.support, (-u.1.order).toNat ≤ N := ⟨_, fun u => le_sup (f := fun u : A => (-u.1.order).toNat)⟩
  choose! γ hγ using fun u (m : u ∈ c.support) => span_by h hx hy (k + 1 + N) u fun j t =>
    coeff_eq_zero_of_lt_order (by have := hN u m; omega)
  refine ⟨N, fun j => (∑ u ∈ c.support, c u * algebraMap F E (γ u j)) / μ ^ j, ?_, fun i => ?_⟩ <;>
    simp only [smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ mu_is_nonzero), sum_smul, sum_mul] <;>
    refine (sum_congr rfl fun u m => ?_).trans sum_comm
  · simp only [congrArg ι (hγ u m), map_sum, Algebra.smul_def (γ _ _), map_mul, alg_hom_commutes_with_algebra_map_elliptic_curve_height_bounds_3, smul_sum, C_mul_eq_smul, smul_smul]
  · simp only [congrArg (χ i) (hγ u m), map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, mul_sum, mul_assoc]

theorem power_series_construction_with_valuation_bound (D : adic_polynomial_approximation_property 1 χ v ι μ) (k : ℕ) (m : k ∈ Set.Icc 2 4) : ∃ (d : ℕ → E) (f : E⸨X⸩),
    f = ∑ j ∈ range k, d j • μ ^ j • ι (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y j) + μ ^ k • ι (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y k) ∧ monic_of_neg_degree k f ∧
      (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (∑ j ∈ range k, d j * μ ^ j * χ i (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y j) + μ ^ k * χ i (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y k)) ≤ 1 := by
  obtain ⟨mu_is_nonzero, o, D⟩ := D
  have L : ∀ {k : ℕ} {u : A}, monic_of_neg_degree k u.1 → monic_of_neg_degree k (μ ^ k • ι u) := fun {k u} m => lead_condition_iff.2 ⟨by
    rw [coeff_smul, ← m.1, ← (o u).1, ← leadingCoeff_eq, (o u).2, m.1, m.2]; simp [mu_is_nonzero],
    fun j c => by rw [coeff_smul, coeff_eq_zero_of_lt_order (by rwa [(o u).1, m.1]), smul_zero]⟩
  obtain ⟨c, f, f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex⟩ := D k m
  obtain ⟨N, d, d1, d2⟩ := eval_polynomial_family (ι := ι) (χ := χ) h hx hy mu_is_nonzero c k
  rw [← f1] at d1
  have U : ∀ j, ∀ m < -((j : ℕ) : ℤ), (μ ^ j • ι (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 x y j)).coeff m = 0 := fun j => by
    by_cases t : j = 1
    · simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3, t]
    · exact (lead_condition_iff.1 (L (coeff_order_bound hx hy t))).2
  have U' := fun j (t : k ≤ j) => (lead_condition_iff.1 (L (coeff_order_bound hx hy (k := j) (by have := m.1; omega)))).1
  have z := step_indicator_diff_orthogonal_pair_lattice_steps (M := k + 1) (fun j => ⟨U j, fun t => (U' j (by omega)).trans_ne one_ne_zero⟩) N fun j t => by
    rw [← d1]; exact coeff_eq_zero_of_lt_order (by omega)
  rw [sum_range_add, sum_eq_zero (s := range N) fun j t => by rw [z j (mem_range.1 t), zero_smul], add_zero, sum_range_succ] at d1
  have d3 := (lead_condition_iff.1 ⟨f2, parametric_hypotheses_imply_cardinality_bound⟩).1
  rw [d1, coeff_add, coeff_sum, sum_eq_zero fun j t => by rw [coeff_smul, U j _ (by simpa using t), smul_zero], coeff_smul, U' k le_rfl,
    zero_add, smul_eq_mul, mul_one] at d3
  refine ⟨d, f, by rw [d1, d3, one_smul], ⟨f2, parametric_hypotheses_imply_cardinality_bound⟩, pair_four_eq_and, fun i => le_of_eq_of_le ?_ (pair_five_eq_ex i)⟩
  rw [d2, sum_range_add, sum_eq_zero (s := range N) fun j t => by rw [z j (mem_range.1 t), zero_mul, zero_mul], add_zero,
    sum_range_succ, d3, one_mul]

theorem discriminant_valuation_bound_elliptic_curve_height_bounds_3 (e : y ^ 2 = x ^ 3 + algebraMap F A a * x + algebraMap F A b) (D : adic_polynomial_approximation_property 1 χ v ι μ) (i) :
    bounded_val_structure v 4000 (μ ^ 12 * scaled_y0 x χ a b i) := by
  obtain ⟨d, f, f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and⟩ := power_series_construction_with_valuation_bound h hx hy D 2 (by simp)
  obtain ⟨d', g, g1, g2, galois_factor_multiplicative, -⟩ := power_series_construction_with_valuation_bound h hx hy D 3 (by simp)
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := elliptic_coefficient_valuation_bound_power_series (a := μ ^ 4 * algebraMap F E a) (b := μ ^ 6 * algebraMap F E b) (r := d 0) (s := d' 2)
    (t := d' 0 - d' 2 * d 0) f2 g2 parametric_hypotheses_imply_cardinality_bound galois_factor_multiplicative (by
      have := congrArg ι e
      simp only [map_add, map_mul, map_pow, alg_hom_commutes_with_algebra_map_elliptic_curve_height_bounds_3] at this
      simp [f1, g1, sum_range_succ, fin_to_finsupp_bounded_degree_polynomial_finiteness_3, ← C_mul_eq_smul, -C_apply]
      linear_combination C μ ^ 6 * this)
  rcases i with _ | _ | i
  · refine bounded_val_structure.eq ((s2.pow 3).mono) ?_; rw [scaled_y0]; ring
  · refine bounded_val_structure.eq ((main_theorem_chain_2_main_implication_chains.pow 2).mono) ?_; rw [scaled_y0]; ring
  · refine bounded_val_structure.eq (((((bounded_val_nat_self 12).mul (bounded_val_of_le_one (pair_four_eq_and i))).mono.sub_2 s1).pow 6).mono) ?_
    simp [scaled_y0, sum_range_succ, fin_to_finsupp_bounded_degree_polynomial_finiteness_3]
    ring

omit h hx hy [Algebra F E] in
theorem admissible_D_bound [NumberField E] {μ : InfinitePlace E → E} {ν : FinitePlace E → E} (mu_is_nonzero : ∀ v, μ v ≠ 0) (weight_bound_mul : ∀ v, ν v ≠ 0)
    (fin : {v : FinitePlace E | v (ν v) ≠ 1}.Finite) {z : Fin 2 → E} (z0 : ∀ i, z i ≠ 0)
    (h : ∀ v i, bounded_val_structure v.1 k (μ v ^ 12 * z i)) (h' : ∀ v i, bounded_val_structure v.1 k (ν v ^ 12 * z i)) : logHeight z ≤ finrank ℚ E * k +
      12 * -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) := by
  have p : ∀ v : AbsoluteValue E ℝ, 0 < ⨆ i, v (z i) := fun v => (v.pos (z0 0)).trans_le (Finite.le_ciSup (fun i => v (z i)) 0)
  have q : ∀ (v : AbsoluteValue E ℝ) (m : E) (c : ℝ), m ≠ 0 → (∀ i, v (m ^ 12 * z i) ≤ Real.exp c) →
      Real.log (⨆ i, v (z i)) ≤ c + -12 * Real.log (v m) := fun v m c m0 u => by
    rw [Real.log_le_iff_le_exp (p v), Real.exp_add, neg_mul, Real.exp_neg, ← Nat.cast_ofNat (n := 12), ← Real.log_pow,
      Real.exp_log (pow_pos (v.pos m0) _)]
    exact ciSup_le fun i => (le_mul_inv_iff₀' (pow_pos (v.pos m0) _)).2 (by simpa using u i)
  have p1 : ∀ v : InfinitePlace E, (⨆ i, v (z i)) ^ v.mult ≠ 0 := fun v => (pow_pos (p v.1) _).ne'
  have p2 : ∀ v : FinitePlace E, 0 < ⨆ i, v (z i) := fun v => p v.1
  have f : (fun v : FinitePlace E => Real.log (v (ν v))).support.Finite := fin.subset fun v m e => m (by simp [e])
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.2 ⟨0, z0 0⟩), Real.log_mul
    (prod_ne_zero_iff.2 fun v _ => p1 v) (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) p2).ne',
    Real.log_prod fun v _ => p1 v, Real.log_finprod p2, mul_neg, ← neg_mul, mul_add, ← add_assoc,
    ← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul, mul_sum, ← sum_add_distrib, mul_finsum]
  refine add_le_add (sum_le_sum fun v _ => ?_) (finsum_le_finsum' ((Set.finite_iUnion fun i =>
    FinitePlace.hasFiniteMulSupport (z0 i)).subset fun v m => by_contra fun u => m ?_) (f.subset (Function.support_mul_subset_right _ _))
    fun v => (q v.1 _ 0 (weight_bound_mul v) fun i => ((h' v i).2 v.add_le).trans_eq Real.exp_zero.symm).trans_eq (zero_add _))
  · rw [Real.log_pow, mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (q v.1 _ k (mu_is_nonzero v) fun i => (h v i).1.trans ((pow_le_pow_left₀ two_pos.le
      Real.exp_one_gt_two.le k).trans_eq (Real.exp_one_pow k))) (Nat.cast_nonneg _)
  · simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at u
    simp [u]

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.cubic_dominated_by_u_cubic_dominated_bounds
