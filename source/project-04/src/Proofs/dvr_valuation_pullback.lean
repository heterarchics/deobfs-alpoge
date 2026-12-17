import Proofs.derivation_valuation_bound_2
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_pullback_differential_ideals.C
open derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J

section
variable {K L : Type} [Field K] [Field L] {O : ValuationSubring K} {π π' : K}
theorem color_branch_selection (φ : K →+* L) (O : ValuationSubring L) (a b : K) :
    (O.comap φ).valuation a ≤ (O.comap φ).valuation b ↔ O.valuation (φ a) ≤ O.valuation (φ b) :=
  Valuation.isEquiv_of_val_le_one (v := (O.comap φ).valuation) (v' := O.valuation.comap φ) (fun x => by
    rw [Valuation.comap_apply, O.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl) a b
theorem uniformizer_valuation_equal_valuation_pullback_and_differential_ideals (a : uniform_random_variable O π) (b : uniform_random_variable O π') : O.valuation π = O.valuation π' := (b.2.2 _ a.2.1).antisymm (a.2.2 _ b.2.1)
theorem is_discrete_valuation_ring_of_valuation_powers (d : IsDiscreteValuationRing O) : ∃ π, uniform_random_variable O π ∧ ∀ a ≠ 0, a ∈ O → ∃ e : ℕ, O.valuation a = O.valuation π ^ e := by
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have l := (O.valuation_lt_one_iff π).1 i.not_isUnit
  have h : ∀ a ≠ 0, a ∈ O → ∃ e : ℕ, O.valuation a = O.valuation π ^ e := fun a n m => by
    obtain ⟨e, u, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨a, m⟩) (fun z => n (congrArg Subtype.val z)) i
    exact ⟨e, by rw [show a = (u : O) * (π : K) ^ e from congrArg Subtype.val q, map_mul, O.valuation_unit, one_mul, map_pow]⟩
  refine ⟨π, ⟨fun z => i.ne_zero (Subtype.ext z), l, fun a q => ?_⟩, h⟩
  by_cases n : a = 0
  · simp [n]
  obtain ⟨e, r⟩ := h a n ((O.valuation_le_one_iff a).1 q.le)
  exact r.trans_le (pow_le_of_le_one zero_le l.le fun z => q.ne (by rw [r, z, pow_zero]))
theorem distance_p1X_2L (u : uniform_random_variable O π) {a b : K} (h : O.valuation a < O.valuation b) : O.valuation a ≤ O.valuation (π * b) := by
  have p := zero_le.trans_lt h
  have := u.2.2 (a / b) (by rwa [map_div₀, div_lt_one₀ p])
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
end
theorem comap_uniformizer_surjectivity {K L : Type} [Field K] [Field L] (φ : K →+* L) {U : ValuationSubring L} {π : K} (u : uniform_random_variable (U.comap φ) π) :
    U.valuation (φ π) < 1 ∧ ¬ ∀ a, φ a ∈ U := ⟨by simpa using mt (color_branch_selection φ U 1 π).2 (by simpa using u.2.1), fun t => by
  have := ((U.comap φ).valuation_le_one_iff π⁻¹).2 (t _)
  rw [map_inv₀, inv_le_one₀ ((U.comap φ).valuation.pos_iff.2 u.1)] at this
  exact this.not_gt u.2.1⟩
theorem epsilon_closure (m μ : ℕ) : m ⌈/⌉ μ ≤ m := μ.eq_zero_or_pos.elim (fun z => by simp [z]) fun p =>
  (ceilDiv_le_iff_le_mul p).2 (Nat.le_mul_of_pos_left m p)
theorem le_of_le_default {w r μ e c m : ℕ} (poly_f : 0 < r) (mu_is_nonzero : 0 < μ) (a : w ⌈/⌉ r = c + 1) (b : w ⌈/⌉ μ ≤ e * c) :
    m ⌈/⌉ μ ≤ e * (m ⌈/⌉ (r + 1)) := by
  have p := not_le.1 (mt (ceilDiv_le_iff_le_mul (b := w) (c := c) poly_f).2 (by omega))
  rw [ceilDiv_le_iff_le_mul mu_is_nonzero, ← mul_assoc] at b ⊢
  exact ((ceilDiv_le_iff_le_mul r.succ_pos).1 le_rfl).trans (Nat.mul_le_mul_right _ (lt_of_mul_lt_mul_right' (p.trans_le b)))

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
  {O : ValuationSubring K} {π : K} {m : ℕ}
theorem all (t : ∀ a, cone_small_valuation D O 1 a 1) (m0 : 0 < m) (a : K) : cone_small_valuation D O m a 1 := by
  obtain ⟨b, hb⟩ := O.valuation_surjective (max 1 (O.valuation a))
  obtain ⟨u, p, q⟩ := t b
  rw [hb, one_mul, pow_one, max_le_iff] at q
  exact ⟨u, p, q.2.trans ((le_self_pow q.1 m0.ne').trans_eq (one_mul _).symm)⟩
theorem approximation_valuation_monotone {a b : K} (h : cone_small_valuation D O m a 1) (l : O.valuation b ≤ O.valuation a) : cone_small_valuation D O m b 1 := h.imp fun _ q => ⟨q.1, l.trans q.2⟩
theorem swap {E : Type} [Field E] (φ : E →+* K) (un : uniform_random_variable O π) {ϖ a : E} (u : uniform_random_variable (O.comap φ) ϖ) {s : ℕ}
    (h : cone_small_valuation D O m (φ a * π ^ s) 1) : cone_small_valuation D O m (φ (a * ϖ ^ s)) 1 := approximation_valuation_monotone h (by
  simp only [map_mul, map_pow]
  exact mul_le_mul_right (pow_le_pow_left' (un.2.2 _ (comap_uniformizer_surjectivity φ u).1) s) _)

variable [CharZero k] (lifted_char_poly_eval : implies_full_data) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (f : tangent_space_structure z D)
include lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f
theorem log_cubed_bound (height_data_distance : derivation_on_ideal_derivation_extension_algebraic k O) (un : uniform_random_variable O π) (m0 : 0 < m) {c : ℕ} (cm : c ≤ m) (g : K) :
    cone_small_valuation D O m (g * π ^ (m - c)) 1 ↔ ∃ u : σ → K, O.valuation g ≤ O.valuation (π ^ c * (wronskian_det_derivation_valuation_bounds_6 D u / ∏ i, u i) ^ m) := by
  have p0 := O.valuation.pos_iff.2 un.1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le cm
  rw [Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow]
  rcases derivation_valuation_dichotomy k K f.fg σ z D f O height_data_distance with t | ⟨u, i, monomial_weight, membership_implies_cauchy⟩
  · refine iff_of_true (all t m0 _) ?_
    obtain ⟨u, p, q⟩ := all t m0 (g / π ^ c)
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos p0 c), mul_comm] at q
    refine ⟨u, q.trans (mul_le_mul_right (pow_le_pow_left' ?_ _) _)⟩
    by_cases n : ∏ i, u i = 0
    · obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 n
      rw [show wronskian_det_derivation_valuation_bounds_6 D u = 0 from Matrix.det_eq_zero_of_column_eq_zero j fun a => (congrArg (D a) e).trans (map_zero _), zero_div]
    · rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 n)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => p j))
  obtain ⟨-, valuation_subring_from_family, -, -, q, -⟩ := valuation_extension_property_instance k K f.fg σ O u i monomial_weight
  have e : ∀ x, O.valuation π ^ c * x ^ (c + s) * O.valuation π ^ s = (x * O.valuation (u i)) ^ (c + s) := fun x => by
    rw [uniformizer_valuation_equal_valuation_pullback_and_differential_ideals membership_implies_cauchy un, mul_pow, mul_right_comm, ← pow_add, mul_comm]
  rw [(height_function_diameter_properties_from_analyticity k K f.fg σ z D f O height_data_distance).2.1 u i _ _ _ monomial_weight membership_implies_cauchy, one_mul, map_mul, map_pow]
  refine ⟨fun h => ⟨u, le_of_mul_le_mul_right (h.trans ((pow_le_pow_left' ?_ _).trans_eq (e _).symm)) (pow_pos p0 s)⟩,
    fun ⟨y, h⟩ => (mul_le_mul_left h _).trans ((e _).trans_le (pow_le_pow_left' ?_ _))⟩
  · rw [map_div₀, div_mul_eq_mul_div, le_div_iff₀ (O.valuation.pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j _ => monomial_weight.1.1.ne_zero j)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => valuation_subring_from_family j))) _
  · obtain ⟨⟨E, g, -⟩, ch⟩ := lifted_char_poly_eval k K f.fg σ u monomial_weight.1
    rw [map_div₀, div_mul_eq_mul_div, (ch z D f).2 E g y, map_mul, mul_assoc, ← map_mul, map_prod, mul_div_assoc]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ (q E g y).1 zero_le)

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] {z' : σ → L} {D' : σ → Derivation F L L} (f' : tangent_space_structure z' D')
  (φ : K →+* L) (valuation_ratio_of_bases : ∀ u, wronskian_det_derivation_valuation_bounds_6 D' (φ ∘ u) = φ (wronskian_det_derivation_valuation_bounds_6 D u)) {U : ValuationSubring L} {ϖ : L} (height_data_distance : derivation_on_ideal_derivation_extension_algebraic F U) (un : uniform_random_variable U ϖ)
include valuation_ratio_of_bases
omit lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity [CharZero k] [CharZero F] in
theorem triv (t : ∀ a, φ a ∈ U) (l : U.valuation ϖ < 1) (g : K) (s : ℕ) : cone_small_valuation D' U m (φ g * ϖ ^ s) 1 := ⟨φ ∘ z, fun _ => t _, by
  rw [valuation_ratio_of_bases, show wronskian_det_derivation_valuation_bounds_6 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, one_mul]
  exact (U.valuation_le_one_iff _).2 (mul_mem (t g) (pow_mem ((U.valuation_le_one_iff _).1 l.le) s))⟩
include f' height_data_distance un
theorem up (valuation_extension_2 : derivation_on_ideal_derivation_extension_algebraic k (U.comap φ)) {g : K} {c c' : ℕ} (le : c' ≤ c) (cm : c ≤ m)
    (h : ∀ π, uniform_random_variable (U.comap φ) π → cone_small_valuation D (U.comap φ) m (g * π ^ (m - c)) 1) : cone_small_valuation D' U m (φ g * ϖ ^ (m - c')) 1 := by
  obtain ⟨π, u0, -⟩ := is_discrete_valuation_ring_of_valuation_powers valuation_extension_2.1
  rcases m.eq_zero_or_pos with rfl | m0
  · obtain ⟨u, p, q⟩ := h π u0
    simp only [Nat.zero_sub, pow_zero, mul_one, ValuationSubring.valuation_le_one_iff] at q
    exact ⟨φ ∘ u, p, by simpa using q⟩
  obtain ⟨u, q⟩ := (log_cubed_bound lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f valuation_extension_2 u0 m0 cm g).1 (h π u0)
  have l := un.2.2 _ (comap_uniformizer_surjectivity φ u0).1
  refine (log_cubed_bound lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f' height_data_distance un m0 (le.trans cm) _).2 ⟨φ ∘ u, ((color_branch_selection φ U _ _).1 q).trans ?_⟩
  simp only [valuation_ratio_of_bases, map_mul, map_pow, map_div₀ φ, map_prod φ, Function.comp_apply]
  exact mul_le_mul_left ((pow_le_pow_left' l c).trans (pow_le_pow_right_of_le_one' un.2.1.le le)) _

theorem last_active_index (valuation_extension_2 : derivation_on_ideal_derivation_extension_algebraic k (U.comap φ)) {g b : K} {r μ w : ℕ} (poly_f : 0 < r) (mu_is_nonzero : 0 < μ) (kronecker_delta_index : 0 < w)
    (h : ∀ π, uniform_random_variable (U.comap φ) π → cone_small_valuation D (U.comap φ) m (g * π ^ (m - m ⌈/⌉ (r + 1))) 1) (u0 : uniform_random_variable (U.comap φ) π)
    (nb : ¬ cone_small_valuation D (U.comap φ) w (b * π ^ (w - w ⌈/⌉ r)) 1) (hb : cone_small_valuation D' U w (φ b * ϖ ^ (w - w ⌈/⌉ μ)) 1) :
    cone_small_valuation D' U m (φ g * ϖ ^ (m - m ⌈/⌉ μ)) 1 := by
  rcases m.eq_zero_or_pos with rfl | m0
  · exact up lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f f' φ valuation_ratio_of_bases height_data_distance un valuation_extension_2 (by simp) (epsilon_closure _ _) h
  obtain ⟨u, q⟩ := (log_cubed_bound lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f valuation_extension_2 u0 m0 (epsilon_closure _ _) g).1 (h π u0)
  obtain ⟨y, p⟩ := (log_cubed_bound lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f' height_data_distance un kronecker_delta_index (epsilon_closure _ _) _).1 hb
  have n := distance_p1X_2L u0 (not_le.1 fun a => nb ((log_cubed_bound lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f valuation_extension_2 u0 kronecker_delta_index (epsilon_closure _ _) b).2 ⟨u, a⟩))
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero fun a : w ⌈/⌉ r = 0 => kronecker_delta_index.not_ge ((ceilDiv_le_iff_le_mul poly_f).1 a.le)
  obtain ⟨h_param_15, u', power_2⟩ := is_discrete_valuation_ring_of_valuation_powers height_data_distance.1
  obtain ⟨e, he⟩ := power_2 (φ π) ((map_ne_zero φ).2 u0.1) (((U.comap φ).valuation_le_one_iff π).1 u0.2.1.le)
  have p0 := U.valuation.pos_iff.2 un.1
  have J : wronskian_det_derivation_valuation_bounds_6 D' (φ ∘ u) / ∏ i, (φ ∘ u) i = φ (wronskian_det_derivation_valuation_bounds_6 D u / ∏ i, u i) := by rw [valuation_ratio_of_bases, map_div₀, map_prod]; rfl
  rw [color_branch_selection] at q n
  rw [log_cubed_bound lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f' height_data_distance un m0 (epsilon_closure _ _)]
  simp only [map_mul, map_pow, he, uniformizer_valuation_equal_valuation_pullback_and_differential_ideals u' un, hc] at q n p ⊢
  rcases lt_or_ge (U.valuation (φ (wronskian_det_derivation_valuation_bounds_6 D u / ∏ i, u i))) (U.valuation (wronskian_det_derivation_valuation_bounds_6 D' y / ∏ i, y i)) with l | l
  · refine ⟨y, q.trans ((mul_le_of_le_one_left' (pow_le_one' (pow_le_one' un.2.1.le _) _)).trans
      ((pow_le_pow_left' (distance_p1X_2L un l) m).trans ?_))⟩
    rw [map_mul, mul_pow]
    exact mul_le_mul_left (pow_le_pow_right_of_le_one' un.2.1.le (epsilon_closure _ _)) _
  refine ⟨φ ∘ u, q.trans ?_⟩
  rw [J]
  rcases eq_zero_or_pos (U.valuation (φ (wronskian_det_derivation_valuation_bounds_6 D u / ∏ i, u i))) with o | o
  · rw [o, zero_pow m0.ne', mul_zero, mul_zero]
  rw [pow_succ', mul_assoc] at n
  have := le_of_mul_le_mul_right ((le_of_mul_le_mul_left n (pow_pos p0 e)).trans
    (p.trans (mul_le_mul_right (pow_le_pow_left' l w) _))) (pow_pos o w)
  rw [← pow_mul, pow_le_pow_iff_right_of_lt_one₀ p0 un.2.1] at this
  rw [← pow_mul]
  exact mul_le_mul_left (pow_le_pow_right_of_le_one' un.2.1.le (le_of_le_default poly_f mu_is_nonzero hc this)) _

end transcendence_main_conjectures.valuation_pullback_differential_ideals.C
