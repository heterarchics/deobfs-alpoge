import Proofs.jacobian_chart_bundle
import Proofs.hahn_series_algebra_map
import Proofs.smooth_discriminant_result

noncomputable section

open Set
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.full_equivalence_data.transcendental_integrability.transcendental_pair_hyperelliptic
open integral_covering_and_lifting
open HahnSeries (single)

variable {K : Type} [Field K]

theorem hahn_order_preserved {u : K⸨X⸩} {m : ℤ} (hm : u.coeff m ≠ 0) (h : ∀ n < m, u.coeff n = 0) : u.order = m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) <| not_lt.1 fun hlt =>
    HahnSeries.ne_zero_of_coeff_ne_zero hm (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))

theorem order_of_vanishing_series {k : ℕ} {u : K⸨X⸩} (h : leading_term_at_k k u) : u ≠ 0 ∧ u.order = -k :=
  have h1 : u.coeff (-k) ≠ 0 := h.1 ▸ one_ne_zero
  ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, hahn_order_preserved h1 h.2⟩

theorem order_of_sum_dominates {u v : K⸨X⸩} (h : u.order < v.order) (frame_derivative_formula : v.order ≤ 0) : (u + v).order = u.order := by
  have hu : u ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.order_zero] at h
    omega
  refine hahn_order_preserved ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order h, add_zero]
    exact fun h0 => hu (HahnSeries.coeff_order_eq_zero.1 h0)
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hn,
      HahnSeries.coeff_eq_zero_of_lt_order (hn.trans h), add_zero]

theorem constant_map_order_zero (c : K) : (algebraMap K K⸨X⸩ c).order = 0 := by
  rw [hahn_algebra_map_single_zero]
  by_cases hc : c = 0
  · simp [hc]
  · exact HahnSeries.order_single hc

theorem aeval_order_even {x : K⸨X⸩} (hx : leading_term_at_k 2 x) (P : Polynomial K) : ∃ n : ℕ,
    (Polynomial.aeval x P).order = -(2 * n) ∧ (n = 0 → ∃ c, Polynomial.aeval x P = algebraMap K _ c) := by
  induction P using Polynomial.recOnHorner with
  | M0 => exact ⟨0, by simp, fun _ => ⟨0, by simp⟩⟩
  | MC P a _ _ ih =>
    obtain ⟨n, hn, hc⟩ := ih
    rw [map_add, Polynomial.aeval_C]
    rcases n.eq_zero_or_pos with h0 | h0
    · obtain ⟨c, hc⟩ := hc h0
      rw [hc, ← map_add]
      exact ⟨0, constant_map_order_zero _, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨n, (order_of_sum_dominates (by rw [hn, constant_map_order_zero]; omega) (constant_map_order_zero a).le).trans hn, fun h => by omega⟩
  | MX P _ ih =>
    obtain ⟨n, hn, -⟩ := ih
    rw [map_mul, Polynomial.aeval_X]
    by_cases h0 : Polynomial.aeval x P = 0
    · exact ⟨0, by simp [h0], fun _ => ⟨0, by simp [h0]⟩⟩
    · refine ⟨n + 1, ?_, fun h => by omega⟩
      rw [HahnSeries.order_mul h0 (order_of_vanishing_series hx).1, hn, (order_of_vanishing_series hx).2]
      push_cast
      ring

open MvPolynomial in
theorem binomial_relation_implies_polynomial_condition {a b : ℕ} (hab : 0 < a * b) {w z : K⸨X⸩} {c : K} (h : z ^ a = w ^ b + algebraMap K _ c) :
    bivariate_vanishing_with_weighted_degree_bound a b w z (X 1 ^ a - X 0 ^ b - C c) := by
  refine ⟨by simp [h], fun m hm => ?_⟩
  have : (X 1 ^ a - X 0 ^ b - C c - X 1 ^ a + X 0 ^ b : MvPolynomial (Fin 2) K) = monomial 0 (-c) := by
    rw [← C_apply, map_neg]
    ring
  rw [this] at hm
  rw [Finset.mem_singleton.1 (support_monomial_subset hm)]
  simpa using hab

theorem predicate_preserved_under_iso {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : graded_automorphism 1 Φ) {k : ℕ} {u : K⸨X⸩} (h : leading_term_at_k k u) :
    leading_term_at_k k (Φ u) :=
  ⟨by simpa [h.1] using (hΦ _ u h.2).2, (hΦ _ u h.2).1⟩

theorem single_neg_k_is_order_k (k : ℕ) : leading_term_at_k k (single (-(k : ℤ)) (1 : K)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

structure good_pair_transcendental_pair_hyperelliptic (g : ℕ) (x y : K⸨X⸩) : Prop where
  left : leading_term_at_k 2 x
  right : leading_term_at_k (2 * g + 1) y
  eqn : y ^ 2 = x ^ (2 * g + 1) + 1

variable {g : ℕ} {x y : K⸨X⸩}

theorem good_pair_transcendental_pair_hyperelliptic.index_indicator (h : good_pair_transcendental_pair_hyperelliptic g x y) (k : ℤ) :
    (∃ f ∈ Algebra.adjoin K {x, y}, f.order = k) ↔ ∃ i : ℕ, k = i * -2 ∨ k = i * -2 + -(2 * g + 1) := by
  obtain ⟨hx0, hx2⟩ := order_of_vanishing_series h.left
  obtain ⟨hy0, h_recursion_snd⟩ := order_of_vanishing_series h.right
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨P, Q, rfl⟩ : ∃ P Q : Polynomial K, f = Polynomial.aeval x P + Polynomial.aeval x Q * y := by
      induction hf using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        exacts [⟨.X, 0, by simp⟩, ⟨0, 1, by simp⟩]
      | algebraMap c => exact ⟨.C c, 0, by simp⟩
      | add _ _ _ _ h₁ h₂ =>
        obtain ⟨P, Q, rfl⟩ := h₁
        obtain ⟨P', Q', rfl⟩ := h₂
        exact ⟨P + P', Q + Q', by simp only [map_add]; ring⟩
      | mul _ _ _ _ h₁ h₂ =>
        obtain ⟨P, Q, rfl⟩ := h₁
        obtain ⟨P', Q', rfl⟩ := h₂
        refine ⟨P * P' + Q * Q' * (.X ^ (2 * g + 1) + 1), P * Q' + Q * P', ?_⟩
        simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, ← h.eqn]
        ring
    obtain ⟨n, hn, -⟩ := aeval_order_even h.left P
    obtain ⟨m, hm, -⟩ := aeval_order_even h.left Q
    by_cases h0 : Polynomial.aeval x Q = 0
    · exact ⟨n, Or.inl (by rw [h0, zero_mul, add_zero]; omega)⟩
    have hm' := HahnSeries.order_mul h0 hy0
    rcases lt_or_gt_of_ne (show (Polynomial.aeval x P).order ≠ (Polynomial.aeval x Q * y).order by omega) with hl | hl
    · exact ⟨n, Or.inl (by rw [order_of_sum_dominates hl (by omega)]; omega)⟩
    · exact ⟨m, Or.inr (by rw [add_comm (Polynomial.aeval x P), order_of_sum_dominates hl (by omega)]; omega)⟩
  · have hxA : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (Or.inl rfl)
    have hyA : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (Or.inr rfl)
    rintro ⟨i, rfl | rfl⟩
    · exact ⟨x ^ i, pow_mem hxA i, by simp [HahnSeries.order_pow, hx2]⟩
    · exact ⟨x ^ i * y, mul_mem (pow_mem hxA i) hyA, by
        simp [HahnSeries.order_mul (pow_ne_zero i hx0) hy0, HahnSeries.order_pow, hx2, h_recursion_snd]⟩

theorem good_pair_transcendental_pair_hyperelliptic.cardinality_delta_norm_bounds (h : good_pair_transcendental_pair_hyperelliptic g x y) : (∀ f ∈ Algebra.adjoin K {x, y}, f.order ≤ 0) ∧
    {k : ℕ | ∀ f ∈ Algebra.adjoin K {x, y}, f.order ≠ -k}.encard = g := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (h.index_indicator _).1 ⟨f, hf, rfl⟩
    omega
  have : {k : ℕ | ∀ f ∈ Algebra.adjoin K {x, y}, f.order ≠ -k} = ↑((Finset.range g).image fun i => 2 * i + 1) := by
    ext k
    simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun hk => by_contra fun hn => ?_, fun ⟨j, hj, e⟩ f hf hk => ?_⟩
    · obtain ⟨f, hf, e⟩ := (h.index_indicator (-k)).2 (by
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · exact ⟨j, Or.inl (by omega)⟩
        · have : ¬j < g := fun hj => hn ⟨j, hj, rfl⟩
          exact ⟨j - g, Or.inr (by omega)⟩)
      exact hk f hf e
    · obtain ⟨i, hi⟩ := (h.index_indicator _).1 ⟨f, hf, hk⟩
      omega
  rw [this, encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ fun a b e => by omega, Finset.card_range]

theorem good_pair_transcendental_pair_hyperelliptic.map {L : Type} [Field L] (ρ : K →+* L) (h : good_pair_transcendental_pair_hyperelliptic g x y) : good_pair_transcendental_pair_hyperelliptic g (x.map ρ) (y.map ρ) := by
  have monic : ∀ {k : ℕ} {u : K⸨X⸩}, leading_term_at_k k u → leading_term_at_k k (u.map ρ) := fun hu =>
    ⟨by rw [HahnSeries.map_coeff, hu.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hu.2 n hn, map_zero]⟩
  refine ⟨monic h.left, monic h.right, ?_⟩
  let φ : K⸨X⸩ →+* L⸨X⸩ :=
    { toFun := fun u => u.map ρ
      map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
      map_mul' := fun _ _ => HahnSeries.map_mul ρ.toNonUnitalRingHom
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  have e := congrArg φ h.eqn
  rwa [map_pow, map_add, map_pow, map_one] at e

theorem good_pair_transcendental_pair_hyperelliptic.evaluation_2 (h : good_pair_transcendental_pair_hyperelliptic g x y) {b : K} (hb : b ^ 2 = 1) : ∃ χ : Algebra.adjoin K {x, y} →ₐ[K] K,
    ∀ f, (f.1 = x → χ f = 0) ∧ (f.1 = y → χ f = b) := by
  have hr : Algebra.adjoin K {x, y} = (MvPolynomial.aeval ![x, y]).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons, Matrix.range_cons_empty, singleton_union]
  rw [hr]
  have hk : RingHom.ker (MvPolynomial.aeval (R := K) ![x, y]).rangeRestrict.toRingHom ≤
      RingHom.ker (MvPolynomial.aeval (R := K) ![0, b]).toRingHom := fun G hG => by
    obtain ⟨H, rfl⟩ := (integral_covering_and_lifting.coefficient_bundle.canonical_chain.height_with_iff.relation K 2 (2 * g + 1) x y two_pos (by omega) (by simp) h.left
      h.right).2.2.1 _ G (binomial_relation_implies_polynomial_condition (c := 1) (by omega) (by simp [h.eqn])) (congrArg Subtype.val hG)
    simp [RingHom.mem_ker, hb]
  have key := AlgHom.liftOfSurjective_apply _ (AlgHom.rangeRestrict_surjective _) _ hk
  refine ⟨AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) _ hk, fun f =>
    ⟨fun e => .trans ?_ ((key (.X 0)).trans (by simp)), fun e => .trans ?_ ((key (.X 1)).trans (by simp))⟩⟩
  all_goals exact congrArg _ (Subtype.ext (by simpa using e))

variable [CharZero K]

theorem integrally_closed_from_good_pair [IsAlgClosed K] {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) (x y : C.ring) (h : good_pair_transcendental_pair_hyperelliptic g x.1 y.1) :
    IsIntegrallyClosed C.ring := by
  refine ((integral_covering_and_lifting.coefficient_bundle.canonical_chain.ideal_integral_closure_2 g).1 K C hC).1.2 fun χ => ?_
  have hχ : χ y ^ 2 = χ x ^ (2 * g + 1) + 1 := by
    have h' : y ^ 2 = x ^ (2 * g + 1) + 1 := Subtype.ext h.eqn
    rw [← map_pow, h', map_add, map_pow, map_one]
  by_cases h0 : χ y = 0
  · have hx0 : χ x ≠ 0 := fun h' => by simp [h0, h'] at hχ
    refine ⟨_, by simp [RingHom.mem_ker], (((integral_covering_and_lifting.coefficient_bundle.canonical_chain.root_valuation_transfer_holds K g (2 * g + 1) 2 C y x _ hC (by omega) two_pos
      (by simp) h.right h.left (binomial_relation_implies_polynomial_condition (c := -1) (by omega) (by simp [h.eqn]))).2 χ).1 ?_).2⟩
    simpa [hx0] using (Nat.cast_ne_zero (R := K)).2 (2 * g).succ_ne_zero
  · refine ⟨_, by simp [RingHom.mem_ker], (((integral_covering_and_lifting.coefficient_bundle.canonical_chain.root_valuation_transfer_holds K g 2 (2 * g + 1) C x y _ hC two_pos (by omega)
      (by simp) h.left h.right (binomial_relation_implies_polynomial_condition (c := 1) (by omega) (by simp [h.eqn]))).2 χ).1 ?_).2⟩
    simpa using h0

theorem good_pair_transcendental_pair_hyperelliptic.good_pair_adjoin_is (h : good_pair_transcendental_pair_hyperelliptic g x y) (hg : 0 < g) : smooth_subalgebra_with_pole_count g (Algebra.adjoin K {x, y}) := by
  obtain ⟨C, hC, -, mv_poly_bounded⟩ := (integral_covering_and_lifting.coefficient_bundle.canonical_chain.height_with_iff.h_order_valuation K g _).1 h.cardinality_delta_norm_bounds.1 h.cardinality_delta_norm_bounds.2
  refine ⟨mv_poly_bounded ▸ diophantine_approximation_main.main_result_164 integral_covering_and_lifting.coefficient_bundle.canonical_chain K g C hg
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) hC fun L _ _ ρ => ?_, h.cardinality_delta_norm_bounds⟩
  have := ρ.charZero_iff ρ.injective |>.1 inferInstance
  obtain ⟨hV, -, -, hmem, -⟩ := (integral_covering_and_lifting.coefficient_bundle.canonical_chain.height_with_iff.ring_span_char K g C hC).2.2.2.2.2.1 L ρ
  exact iff_of_true ⟨(), by simp⟩ (integrally_closed_from_good_pair hV ⟨_, hmem x (mv_poly_bounded ▸ Algebra.subset_adjoin (Or.inl rfl))⟩
    ⟨_, hmem y (mv_poly_bounded ▸ Algebra.subset_adjoin (Or.inr rfl))⟩ (h.map ρ))

variable (K g) in
theorem exists_y_for_good_pair_single : ∃ y : K⸨X⸩, good_pair_transcendental_pair_hyperelliptic g (single (-(2 : ℕ) : ℤ) 1) y := by
  have hm : leading_term_at_k (2 * (2 * g + 1)) (single (-(2 * (2 * g + 1) : ℕ) : ℤ) (1 : K) + 1) :=
    ⟨by rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same, HahnSeries.coeff_one, if_neg (by omega), add_zero],
      fun n hn => by rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne hn.ne, HahnSeries.coeff_one,
        if_neg (by omega), add_zero]⟩
  obtain ⟨Φ, ⟨hΦ, e⟩, -⟩ := integral_covering_and_lifting.coefficient_bundle.canonical_chain.height_with_iff.root K _ _ (by omega)
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))) hm
  have hΨ : graded_automorphism 1 Φ.symm := by simpa using (((integral_covering_and_lifting.coefficient_bundle.canonical_chain.height_with_iff.jacobian_groupoid_props K).2 1).2 Φ hΦ).1
  refine ⟨_, single_neg_k_is_order_k 2, predicate_preserved_under_iso hΨ (single_neg_k_is_order_k _), ?_⟩
  have e₁ : 2 • (-(2 * g + 1 : ℕ) : ℤ) = -(2 * (2 * g + 1) : ℕ) := by push_cast; ring
  have e₂ : (2 * g + 1) • (-(2 : ℕ) : ℤ) = -(2 * (2 * g + 1) : ℕ) := by rw [nsmul_eq_mul]; push_cast; ring
  rw [← map_pow, Φ.symm_apply_eq, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow, e₁, e₂, e]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.full_equivalence_data.transcendental_integrability.transcendental_pair_hyperelliptic
