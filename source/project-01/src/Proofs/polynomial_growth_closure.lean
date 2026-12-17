import Proofs.valuation_height_bounds_7
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation lattice_reindexing_linear_maps T_structure)

def polynomially_bounded_transcendence_valuation_bounds (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace polynomially_bounded_transcendence_valuation_bounds
variable {f f' : ℕ → ℕ}
theorem const (a : ℕ) : polynomially_bounded_transcendence_valuation_bounds fun _ => a :=
  ⟨a, fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)⟩
theorem identity_is_polynomial_growth : polynomially_bounded_transcendence_valuation_bounds fun X => X := ⟨1, fun X _ => by simp⟩
theorem mul (h : polynomially_bounded_transcendence_valuation_bounds f) (h' : polynomially_bounded_transcendence_valuation_bounds f') : polynomially_bounded_transcendence_valuation_bounds fun X => f X * f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun X hX => by rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)⟩
theorem add (h : polynomially_bounded_transcendence_valuation_bounds f) (h' : polynomially_bounded_transcendence_valuation_bounds f') : polynomially_bounded_transcendence_valuation_bounds fun X => f X + f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun X hX => ?_⟩
  have a : f X ≤ X ^ (c + c') := (h X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : f' X ≤ X ^ (c + c') := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := Nat.mul_le_mul_left (X ^ (c + c')) hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
theorem pow (h : polynomially_bounded_transcendence_valuation_bounds f) (n : ℕ) : polynomially_bounded_transcendence_valuation_bounds fun X => f X ^ n := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * n, fun X hX => by rw [pow_mul]; exact Nat.pow_le_pow_left (h X hX) n⟩
end polynomially_bounded_transcendence_valuation_bounds

theorem monotone_in_Y_bound {g : ℕ} {τ : valuation_ring_structure g} {Y Y' : ℝ} (h : choice_admissibility τ Y) (hY : Y ≤ Y') : choice_admissibility τ Y' := by
  obtain ⟨n, N, a, b, c, d, e⟩ := h
  exact ⟨n, N, a, b, c, d, e.trans hY⟩

theorem valuation_lt_one_comap_iff {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) (z : E) :
    (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]

theorem valuation_le_comap_iff {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) (a b : E) :
    (O.comap ι).valuation a ≤ (O.comap ι).valuation b ↔ O.valuation (ι a) ≤ O.valuation (ι b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have h1 : 0 < (O.comap ι).valuation b := zero_lt_iff.2 ((map_ne_zero _).2 hb)
  have h2 : 0 < O.valuation (ι b) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero ι).2 hb))
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

theorem valuation_nat_eq_one_when_coprime {F : Type} [Field F] (O : ValuationSubring F) {p n : ℕ} (hp : O.valuation (p : F) < 1)
    (pp : p.Prime) (h : ¬ p ∣ n) : O.valuation (n : F) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O n)) (not_lt.1 fun hn => ?_)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd pp).2 h)
  have e' : (a : F) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 : ∀ (c : ℤ) (x : F), O.valuation x < 1 → O.valuation ((c : F) * x) < 1 := fun c x hx => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O c))) hx
  have := O.valuation.map_add_lt (h1 a _ hp) (h1 b _ hn)
  rw [e', map_one] at this
  exact lt_irrefl _ this

theorem sum_log_weighted_monotone (s : Finset ℕ) {G : ℕ} (hG : 0 < G) (h : ∀ p ∈ s, p.Prime ∧ p ∣ G) :
    ∑ p ∈ s, Real.log p ≤ Real.log G := by
  have hd : ∏ p ∈ s, p ∣ G :=
    Finset.prod_primes_dvd G (fun p hp => (h p hp).1.prime) fun p hp => (h p hp).2
  rw [← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (h p hp).1.ne_zero, ← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos fun p hp => (h p hp).1.pos))
    (Nat.cast_le.2 (Nat.le_of_dvd hG hd))

theorem log_le_pow_bound {G a : ℕ} (hG : 0 < G) (h : G ≤ 2 ^ a) : Real.log G ≤ a := by
  have h1 : Real.log G ≤ Real.log ((2 : ℝ) ^ a) :=
    Real.log_le_log (Nat.cast_pos.2 hG) (by exact_mod_cast h)
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  exact h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg a) h2)

theorem is_predicate_monotone_in_X {g M m : ℕ} {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : index_data_structure g M m} {X X' : ℕ}
    {ξ : Fin m → E} {t : adic_completion_fundamentals g M} (h : Is I X ξ t) (hX : X ≤ X') : Is I X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, z_sub_x_ne_zero⟩
    · simpa using congrArg φ (reduction_coordinate_height_dichotomy c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem over_invariant_under_field_equiv {σ L : Type} [Field L] [CharZero L] {T : σ → L} {π : MvPolynomial σ ℤ} {O : ValuationSubring L}
    (h : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) π O) (s : L ≃ₐ[kernel_sub T] L) : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) π (prime_subgroup O s) := by
  intro x
  have e : (s : L →+* L) (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 T x :=
    s.commutes ⟨eval_ring_hom_transcendence_valuation_bounds_3 T x, linear_recurrence_and_polynomial_bounds.aeval_in_over_ring (kernel_sub T) (linear_recurrence_and_polynomial_bounds.mem_adjoin_range_T T) x⟩
  unfold prime_subgroup
  rw [valuation_lt_one_comap_iff, ValuationSubring.mem_comap, e]
  exact h x

theorem good_parameters_imply_positive_M {g M : ℕ} (h : growth_parameters g M) : 0 < M := by
  obtain ⟨-, ⟨_, h, -⟩, -⟩ := h
  exact h.1
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
