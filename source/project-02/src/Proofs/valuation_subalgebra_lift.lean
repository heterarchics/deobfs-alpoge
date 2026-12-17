import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace order_prop_13_main_theorem

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_over_adjoin_from_valuation (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : field_membership_via_valuation_subring j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def sqrt_2 (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | field_membership_via_valuation_subring j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem valuation_subalgebra_mem_iff {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ sqrt_2 j ↔ field_membership_via_valuation_subring j f := Iff.rfl

theorem negative_order_not_in_base {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem exists_poly_eval_eq_c_times_valued [CharZero k] (e : core_hypotheses_bundle) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : transcendental_growth_condition k K g) {φ c : K} (hφ : (j φ).order < 0) (field_membership : field_membership_via_valuation_subring j φ) (hc : c ≠ 0)
    (co_intertwining : field_membership_via_valuation_subring j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, field_membership_via_valuation_subring j q ∧ aeval φ P = c * q := by
  obtain ⟨pred_trace, hfd, -⟩ := hK.2 φ (negative_order_not_in_base hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ pred_trace hfd
  obtain ⟨r, hr, hr0, m, hm, h_m_le_n⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← h_m_le_n, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ sqrt_2 j := Algebra.adjoin_le (Set.singleton_subset_iff.2 field_membership)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (valuation_subalgebra_mem_iff).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ co_intertwining _


theorem valuation_image_in_target (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : field_membership_via_valuation_subring j f) : j f ∈ valuation_adjoin_subalgebra j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def transition_sum_vanishes (j : K →ₐ[k] k⸨X⸩) : sqrt_2 j →ₐ[k] valuation_adjoin_subalgebra j :=
  (j.comp (sqrt_2 j).val).codRestrict (valuation_adjoin_subalgebra j) fun f => valuation_image_in_target j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : valuation_adjoin_subalgebra j →+* ℂ) : sqrt_2 j →+* ℂ :=
  χ.comp (transition_sum_vanishes j).toRingHom

theorem pull_apply_eq_mul (j : K →ₐ[k] k⸨X⸩) (χ : valuation_adjoin_subalgebra j →+* ℂ) {f : K} (hf : f ∈ sqrt_2 j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, valuation_image_in_target j hf⟩ := rfl

theorem pull_comp_eq_pull_comap (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : valuation_adjoin_subalgebra j →+* ℂ)
    (hχ : χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ) :
    (pull j χ).comp (algebraMap k (sqrt_2 j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem ev_aeval_mvPolynomial {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem eval_zero_if_factor_vanishes {j : K →ₐ[k] k⸨X⸩} (ε : sqrt_2 j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (sqrt_2 j)) = σ) {φ c q : K} (field_membership : φ ∈ sqrt_2 j) (co_intertwining : c ∈ sqrt_2 j)
    (h_valuation_nonneg_2 : q ∈ sqrt_2 j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, co_intertwining⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, field_membership⟩) = 0 := by
  have e : aeval (⟨φ, field_membership⟩ : sqrt_2 j) P = ⟨c, co_intertwining⟩ * ⟨q, h_valuation_nonneg_2⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (sqrt_2 j) ⟨φ, field_membership⟩
  rw [← ev_aeval_mvPolynomial ε hε, e, map_mul, h, zero_mul]

theorem laurent_derivative_of_single_one_valuation_integral_lifted_tiles :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem derivation_quotient_rule_sqrt (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 residual_vector f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : residual_vector ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * residual_vector) :
    D f * (2 * residual_vector * aeval x0 s ^ 2) = 2 * residual_vector * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * residual_vector) * aeval x0 s - (aeval x0 p + aeval x0 q * residual_vector) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * residual_vector * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * residual_vector * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem scaled_polynomial_eval_expansion (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem scaled_eval_in_subalgebra (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [scaled_polynomial_eval_expansion r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem ring_hom_scaled_eval_formula (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, scaled_eval_in_subalgebra hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, scaled_eval_in_subalgebra hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [scaled_polynomial_eval_expansion r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem ring_hom_quotient_formula (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_smul_eq_2 : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, h_smul_eq_2⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have h_prime_contains : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_rat_between : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, scaled_eval_in_subalgebra hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, scaled_eval_in_subalgebra hc hcx p h_prime_contains⟩ +
        ⟨_, scaled_eval_in_subalgebra hc hcx q h_rat_between⟩ * ⟨_, h_smul_eq_2⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [ring_hom_scaled_eval_formula ε hc hcx hε s hsN h0, ring_hom_scaled_eval_formula ε hc hcx hε p h_prime_contains h0,
    ring_hom_scaled_eval_formula ε hc hcx hε q h_rat_between h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, h_smul_eq_2⟩ = ε ⟨c, hc⟩ * (ε ⟨_, h_smul_eq_2⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem ring_hom_sqrt_ratio_squared (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_smul_eq_2 : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, h_smul_eq_2⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, scaled_eval_in_subalgebra hc hcx G le_rfl⟩ : B) =
      ⟨_, h_smul_eq_2⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [ring_hom_scaled_eval_formula ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section section_start

def shift_label (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def unit_real_strip (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem unit_strip_is_open (n : ℤ) : IsOpen (unit_real_strip n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def top_index (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem strip_index_consistent {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ unit_real_strip (4 * k + (i : ℕ))) : top_index u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [top_index, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem strip_translation_equiv {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ unit_real_strip (4 * k + (i : ℕ)) ↔ u - shift_label i k ∈ unit_real_strip k := by
  simp only [unit_real_strip, shift_label, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def chart_scheme (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  unit_real_strip (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - shift_label p.1 p.2) ⁻¹' U p.1

def union_translated_tiles (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, chart_scheme U p

def bounded_hull {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (top_index u).1 (u - shift_label (top_index u).1 (top_index u).2)

theorem union_translated_tiles_is_open {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (union_translated_tiles U) :=
  isOpen_iUnion fun p => (unit_strip_is_open _).inter ((hU p.1).preimage (by fun_prop))

theorem span_equals_integer_span {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ unit_real_strip (4 * k + (i : ℕ))) : bounded_hull F u = F i (u - shift_label i k) := by
  simp only [bounded_hull, strip_index_consistent hu]

theorem lifted_function_eventually_eq_on_tile {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ unit_real_strip (4 * k + (i : ℕ))) : bounded_hull F =ᶠ[nhds u] fun v => F i (v - shift_label i k) :=
  Filter.eventually_of_mem ((unit_strip_is_open _).mem_nhds hu) fun _ frame_derivative_formula => span_equals_integer_span F frame_derivative_formula

theorem mem_union_translated_tiles_iff {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ union_translated_tiles U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ unit_real_strip (4 * k + (i : ℕ)) ∧ u - shift_label i k ∈ U i := by
  simp only [union_translated_tiles, chart_scheme, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem deriv_lifted_function_on_tile (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ unit_real_strip (4 * k + (i : ℕ))) : deriv (bounded_hull Φ) u = deriv (Φ i) (u - shift_label i k) := by
  rw [(lifted_function_eventually_eq_on_tile Φ hu).deriv_eq, deriv_comp_sub_const]

theorem lifted_function_differentiable {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (bounded_hull Φ) (union_translated_tiles U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := mem_union_translated_tiles_iff.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - shift_label i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (lifted_function_eventually_eq_on_tile Φ hs)).differentiableWithinAt

theorem lifted_function_measurable {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (bounded_hull h) := by
  have : bounded_hull h = (fun q : ℂ × ℤ =>
      h (top_index (q.2 : ℂ)).1 (q.1 - shift_label (top_index (q.2 : ℂ)).1 (top_index (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [bounded_hull, top_index]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (top_index (n : ℂ)).1).comp (measurable_id.sub_const (shift_label (top_index (n : ℂ)).1 (top_index (n : ℂ)).2))

end section_start

section eventually_proj_converges

theorem tiles_are_pairwise_disjoint : Pairwise (Function.onFun Disjoint unit_real_strip) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem tile_piece_as_preimage (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    chart_scheme U (i, k) = (fun u => u - shift_label i k) ⁻¹' (unit_real_strip k ∩ U i) := by
  ext u
  simp only [chart_scheme, Set.mem_inter_iff, Set.mem_preimage, strip_translation_equiv]

theorem integral_bound_lifted_vs_branches {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in union_translated_tiles U, bounded_hull h u * ‖deriv (bounded_hull Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in chart_scheme U p, bounded_hull h u * ‖deriv (bounded_hull Φ) u‖ₑ ^ 2 =
      ∫⁻ z in unit_real_strip p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (unit_real_strip k ∩ U i) := ((unit_strip_is_open k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in unit_real_strip k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (shift_label i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← tile_piece_as_preimage]
    refine setLIntegral_congr_fun ((tile_piece_as_preimage U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [span_equals_integer_span h hu.1, deriv_lifted_function_on_tile Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((unit_strip_is_open k).inter (hU i)).measurableSet)
    (fun m n hmn => (tiles_are_pairwise_disjoint hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def integer_real_part_set : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem integer_real_part_set_measure_zero : volume integer_real_part_set = 0 := by
  have hl : integer_real_part_set = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [integer_real_part_set]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem image_of_integer_real_part_under_diff_map_measure_zero {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ integer_real_part_set)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right integer_real_part_set_measure_zero)

theorem fiber_sum_bound_lifted_vs_branches {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ integer_real_part_set)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ union_translated_tiles U | bounded_hull Φ u = T ∧ deriv (bounded_hull Φ) u ≠ 0}, bounded_hull h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz hypothesis_z ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, hypothesis_z⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + shift_label i ⌊z.re⌋ ∈ unit_real_strip (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz hypothesis_z
    rw [strip_translation_equiv, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz hypothesis_z ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ union_translated_tiles U | bounded_hull Φ u = T ∧ deriv (bounded_hull Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + shift_label x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, hypothesis_z, hd⟩ := x
      have hm := hs i z hz hypothesis_z
      refine ⟨mem_union_translated_tiles_iff.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [span_equals_integer_span Φ hm, add_sub_cancel_right, hypothesis_z]
      · rw [deriv_lifted_function_on_tile Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, hypothesis_z, hd⟩ ⟨i', z', hz', hz_in_prime_comp, hd'⟩ hee
    have hu : z + shift_label i ⌊z.re⌋ = z' + shift_label i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := strip_index_consistent (hs i z hz hypothesis_z)
    have h2 := strip_index_consistent (hs i' z' hz' hz_in_prime_comp)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), bounded_hull h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, hypothesis_z, hd⟩ := z
        simp only [e]
        rw [span_equals_integer_span h (hs i z hz hypothesis_z), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => bounded_hull h u.1)

theorem change_of_variables_integral_bound (holo_poly_eval : holomorphic_polynomial_eval) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ integer_real_part_set)) = 0 :=
    measure_iUnion_null fun i => image_of_integer_real_part_under_diff_map_measure_zero (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ union_translated_tiles U | bounded_hull Φ u = T ∧ deriv (bounded_hull Φ) u ≠ 0}, bounded_hull h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact fiber_sum_bound_lifted_vs_branches Φ h hT
    _ ≤ ∫⁻ u in union_translated_tiles U, bounded_hull h u * ‖deriv (bounded_hull Φ) u‖ₑ ^ 2 :=
        holo_poly_eval _ _ _ (union_translated_tiles_is_open hU) (lifted_function_differentiable hU hΦ) (lifted_function_measurable hh)
    _ ≤ _ := integral_bound_lifted_vs_branches hU Φ hh

end eventually_proj_converges

section special_element_transfer

def branch_sign (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def branch_multiplier (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem branch_multiplier_squared_times_sign_eq_one (i : Fin 4) : branch_multiplier i ^ 2 * branch_sign i = 1 := by
  fin_cases i <;> simp [branch_multiplier, branch_sign]

def single_element (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := branch_multiplier i * (branch_sign i * Gc.eval z) ^ (2⁻¹ : ℂ)

def image_subring (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | branch_sign i * Gc.eval z ∈ Complex.slitPlane}

theorem tube_is_open (Gc : ℂ[X]) (i : Fin 4) : IsOpen (image_subring Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem sqrt_branch_squares_to_original (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : single_element Gc i z ^ 2 = Gc.eval z := by
  rw [single_element, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, branch_multiplier_squared_times_sign_eq_one, one_mul]

theorem sqrt_branch_nonzero_on_domain {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ image_subring Gc i) : single_element Gc i z ≠ 0 := by
  intro h
  have h2 := sqrt_branch_squares_to_original Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : branch_sign i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem sqrt_branch_has_derivative {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ image_subring Gc i) :
    HasDerivAt (single_element Gc i) ((derivative Gc).eval z / (2 * single_element Gc i z)) z := by
  have hd : HasDerivAt (fun z => branch_sign i * Gc.eval z) (branch_sign i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (branch_multiplier i)
  refine h.congr_deriv ?_
  have hb := sqrt_branch_nonzero_on_domain hz
  have hs : (branch_sign i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [single_element, h0, mul_zero]
  have e1 : (branch_sign i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((branch_sign i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, single_element]
  have hk := branch_multiplier_squared_times_sign_eq_one i
  have hbf : branch_multiplier i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (branch_sign i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc branch_multiplier i * (2⁻¹ * r⁻¹ * (branch_sign i * (derivative Gc).eval z))
      = (branch_multiplier i ^ 2 * branch_sign i) * (derivative Gc).eval z / (2 * (branch_multiplier i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem sqrt_branch_surjective {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ image_subring Gc i ∧ single_element Gc i z = w := by
  have key : ∀ i, z ∈ image_subring Gc i → single_element Gc i z = w ∨ single_element Gc i z = -w := by
    intro i _
    have h := sqrt_branch_squares_to_original Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, branch_multiplier (i + 1 + 1 - 1 - 1) = branch_multiplier i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have k_nonneg : z ∈ image_subring Gc 0 := by simpa [image_subring, branch_sign] using hs
    have h_coeff_eq_15 : z ∈ image_subring Gc 1 := by simpa [image_subring, branch_sign] using hs
    rcases key 0 k_nonneg with h | h
    · exact ⟨0, k_nonneg, h⟩
    · refine ⟨1, h_coeff_eq_15, ?_⟩
      have : single_element Gc 1 z = -single_element Gc 0 z := by simp [single_element, branch_multiplier, branch_sign]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun hasFDeriv_re_of_hasDerivAt => hG (Complex.ext hasFDeriv_re_of_hasDerivAt hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ image_subring Gc 2 := by simpa [image_subring, branch_sign] using hs'
    have h_g3_fixed : z ∈ image_subring Gc 3 := by simpa [image_subring, branch_sign] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, h_g3_fixed, ?_⟩
      have : single_element Gc 3 z = -single_element Gc 2 z := by simp [single_element, branch_multiplier, branch_sign]
      rw [this, h, neg_neg]

end special_element_transfer

section differential_operator_structure

def polynomial_wronskian_like_expr {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def polynomial_wronskian {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem wronskian_like_commutes_with_ring_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (polynomial_wronskian_like_expr G Q S).map f = polynomial_wronskian_like_expr (G.map f) (Q.map f) (S.map f) := by
  simp [polynomial_wronskian_like_expr, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem wronskian_commutes_with_ring_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (polynomial_wronskian P S).map f = polynomial_wronskian (P.map f) (S.map f) := by
  simp [polynomial_wronskian, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem nonvanishing_derivative_under_seminormative_condition [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => rational_in_zmultiples_implies_zero (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact rational_in_zmultiples_implies_zero h

theorem has_deriv_at_quotient_on_section {Gc exponential_nilpotent diophantine_condition Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ image_subring Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (exponential_nilpotent.eval z + diophantine_condition.eval z * single_element Gc i z) / Sc.eval z)
      (((polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval z + (polynomial_wronskian exponential_nilpotent Sc).eval z * single_element Gc i z) /
        (2 * single_element Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((exponential_nilpotent.hasDerivAt z).add ((diophantine_condition.hasDerivAt z).mul (sqrt_branch_has_derivative hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := sqrt_branch_nonzero_on_domain hz
  have hsq := sqrt_branch_squares_to_original Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, polynomial_wronskian_like_expr, polynomial_wronskian, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative diophantine_condition).eval z * Sc.eval z - 2 * diophantine_condition.eval z * (derivative Sc).eval z) * hsq

theorem derivation_quotient_rule_valuation_integral_lifted_tiles (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 residual_vector f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : residual_vector ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * residual_vector) :
    D f * (2 * residual_vector * aeval x0 s ^ 2) = aeval x0 (polynomial_wronskian_like_expr G q s) + aeval x0 (polynomial_wronskian p s) * residual_vector := by
  rw [derivation_quotient_rule_sqrt D hx hy hf]
  simp only [polynomial_wronskian_like_expr, polynomial_wronskian, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem pair_test_set {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (h_deformation : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := h_deformation f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, ev_aeval_mvPolynomial ε₁ h₁, ev_aeval_mvPolynomial ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem comb_factorization_exists [CharZero k] (e : core_hypotheses_bundle) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : transcendental_growth_condition k K g)
    (hr_intro : ∀ f : K, ∃ c ≠ 0, field_membership_via_valuation_subring j c ∧ field_membership_via_valuation_subring j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ field_membership_via_valuation_subring j D ∧
      (∀ l, field_membership_via_valuation_subring j (E l)) ∧ ∀ f, field_membership_via_valuation_subring j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨pred_trace, hfd, -⟩ := hK.2 φ (negative_order_not_in_base hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ pred_trace hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d moller_character_formula le_mul_of_one main_theorem_assembly_3 using fun l : s => hr_intro (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => moller_character_formula l, ?_, ?_, ?_⟩
  · exact (valuation_subalgebra_mem_iff).1 (Subalgebra.prod_mem _ fun l _ => le_mul_of_one l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show field_membership_via_valuation_subring j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (valuation_subalgebra_mem_iff).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => le_mul_of_one l') (main_theorem_assembly_3 l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := integral_over_adjoin_from_valuation j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem countable_specialization_set [CharZero k] (e : core_hypotheses_bundle) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : transcendental_growth_condition k K g)
    {φ : K} (hφ : (j φ).order < 0) (field_membership : field_membership_via_valuation_subring j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : field_membership_via_valuation_subring j u) :
    {T : ℂ | ∃ χ : valuation_adjoin_subalgebra j →+* ℂ, χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧
      χ ⟨j φ, valuation_image_in_target j field_membership⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, h_valuation_nonneg_2, hP⟩ := exists_poly_eval_eq_c_times_valued e j hK hφ field_membership hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact eval_zero_if_factor_vanishes (pull j χ) (pull_comp_eq_pull_comap j χ hχ) field_membership huo h_valuation_nonneg_2 hP h0

theorem norm_inequality_with_square_root {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem b_eq_at_q {finite_place_ratio h_ratio_elem h_nonzero_8 smul_zero_is_zero graded_eigenspace_structure height_bound_implications N2 w : ℂ} (theorem_aux : h_nonzero_8 ≠ 0) (hS : graded_eigenspace_structure ≠ 0) (hw : w ≠ 0)
    (hd : finite_place_ratio + h_ratio_elem * w ≠ 0) (hp : height_bound_implications + N2 * w ≠ 0) (hm : height_bound_implications - N2 * w ≠ 0) :
    (finite_place_ratio * (2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * height_bound_implications) + h_ratio_elem * -(2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * N2) * w ^ 2 +
      (finite_place_ratio * -(2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * N2) + h_ratio_elem * (2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * height_bound_implications)) * w) /
        (h_nonzero_8 * (height_bound_implications ^ 2 - N2 ^ 2 * w ^ 2)) / ((finite_place_ratio + h_ratio_elem * w) / h_nonzero_8) =
      smul_zero_is_zero / (w * ((height_bound_implications + N2 * w) / (2 * w * graded_eigenspace_structure ^ 2))) := by
  have e : finite_place_ratio * (2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * height_bound_implications) + h_ratio_elem * -(2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * N2) * w ^ 2 +
      (finite_place_ratio * -(2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * N2) + h_ratio_elem * (2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * height_bound_implications)) * w =
      2 * smul_zero_is_zero * graded_eigenspace_structure ^ 2 * (finite_place_ratio + h_ratio_elem * w) * (height_bound_implications - N2 * w) := by ring
  have e2 : height_bound_implications ^ 2 - N2 ^ 2 * w ^ 2 = (height_bound_implications + N2 * w) * (height_bound_implications - N2 * w) := by ring
  have hm' : height_bound_implications - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : height_bound_implications + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end differential_operator_structure

end order_prop_13_main_theorem

theorem order_prop_13_main_theorem : chain_to_mordell_heights_and_laurent_derivatives_5 := by
  intro e generalized_eigenspace_mul_pow alg_closed_filtration_parametrization holo_poly_eval k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ top_val_eq
  classical
  obtain ⟨h2, hsep, total_coeff_degree, -⟩ := hG
  have norm_pos_x : 0 < G.natDegree := by omega
  have term_rlfrrq : 2 ≤ G.natDegree := by omega
  have h_min_spec : G ≠ 0 := fun h => by simp [h] at total_coeff_degree
  obtain ⟨h_trace_eq_3, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => h_trace_eq_3 ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G h_min_spec; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨phi_is_nonzero, field_membership, hφ⟩ := e.has_neg_order_element k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, hr_intro⟩ := e.cardinality_delta_norm_bounds k K g j hgen ⟨_, ht⟩
  obtain ⟨intertwining_structured_decomposition_partition_3, -⟩ := e.main_hypotheses_bundle k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := alg_closed_filtration_parametrization k K G x y h2 hsep norm_pos_x hH
  obtain ⟨c1, c1_nonneg, h_destructured_4, h_c1_property⟩ := hr_intro x
  obtain ⟨c2, h_nu_eval, h_c2_property, h_c2_bound⟩ := hr_intro y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero c1_nonneg h_nu_eval
  have co_intertwining : c1 * c2 ∈ order_prop_13_main_theorem.sqrt_2 j := Subalgebra.mul_mem _ h_destructured_4 h_c2_property
  have hcx : c1 * c2 * x ∈ order_prop_13_main_theorem.sqrt_2 j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ h_c1_property h_c2_property
  have h_smul_eq_2 : c1 * c2 * y ∈ order_prop_13_main_theorem.sqrt_2 j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ h_destructured_4 h_c2_bound
  obtain ⟨⟨P, Q, S, hS0, h_adjoin_ratio⟩, -⟩ := hrep phi_is_nonzero
  obtain ⟨D, hD⟩ := generalized_eigenspace_mul_pow k
  have rep_zero_witness : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, order_prop_13_main_theorem.laurent_derivative_of_single_one_valuation_integral_lifted_tiles]
  have h_rxj_in_o : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have h_ne_zero_11 : j phi_is_nonzero * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j h_adjoin_ratio
  have h_d := order_prop_13_main_theorem.derivation_quotient_rule_valuation_integral_lifted_tiles D rep_zero_witness h_rxj_in_o h_ne_zero_11
  set n1 := order_prop_13_main_theorem.polynomial_wronskian_like_expr G Q S with hn1
  set shift_two_2 := order_prop_13_main_theorem.polynomial_wronskian P S with hn2
  set ν := aeval x n1 + aeval x shift_two_2 * y with hν
  have h_n_le_j_nu : j ν = aeval (j x) n1 + aeval (j x) shift_two_2 * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have h_mem_filter_10 : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have h_im_le_flatness : j y ≠ 0 := (map_ne_zero j).2 hy0
  have deriv_nonzero : D (j phi_is_nonzero) ≠ 0 := by rw [hD]; exact order_prop_13_main_theorem.nonvanishing_derivative_under_seminormative_condition hφ
  have h_nonneg_7 : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [h_n_le_j_nu, ← h_d] at h'
    have h_pow_le_n : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero deriv_nonzero (mul_ne_zero (mul_ne_zero h_pow_le_n h_im_le_flatness) (pow_ne_zero 2 h_mem_filter_10)) h'
  have hν' : aeval x n1 - aeval x shift_two_2 * y ≠ 0 := by
    intro h
    have h' := hind n1 (-shift_two_2) (by rw [map_neg]; linear_combination h)
    apply h_nonneg_7; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - shift_two_2 ^ 2 * G with h_m_def
  have hm : aeval x m = ν * (aeval x n1 - aeval x shift_two_2 * y) := by
    simp only [h_m_def, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x shift_two_2) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero h_nonneg_7 hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with hf_def
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * shift_two_2)) * y := by
    rw [hm, hf_def]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, moller_character_formula, le_mul_of_one, h_moller_formula⟩ := hr_intro f
  obtain ⟨⟨pd, weighted_matrix_sum, sd, h_weighted_sum_3, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * shift_two_2) with hB
  have h_aeval_eq_12 : d * f * aeval x (sd * m) = aeval x (pd * A + weighted_matrix_sum * B * G) +
      aeval x (pd * B + weighted_matrix_sum * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x weighted_matrix_sum * aeval x B) * hy
  have hφA : j phi_is_nonzero ∈ valuation_adjoin_subalgebra j := order_prop_13_main_theorem.valuation_image_in_target j field_membership
  have h_val_nonneg : j d ∈ valuation_adjoin_subalgebra j := order_prop_13_main_theorem.valuation_image_in_target j le_mul_of_one
  have h_in_z : j (d * f) ∈ valuation_adjoin_subalgebra j := order_prop_13_main_theorem.valuation_image_in_target j h_moller_formula
  refine ⟨⟨j phi_is_nonzero, hφA⟩, ⟨j (d * f), h_in_z⟩, ⟨j d, h_val_nonneg⟩, ?_, ?_, ?_⟩
  · intro h; exact moller_character_formula ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j phi_is_nonzero) ^ 1
    rw [pow_one, ← hD]
    have kernel_nonzero : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have h_pow_le_n : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero h_pow_le_n h_im_le_flatness) (pow_ne_zero 2 h_mem_filter_10)
    have h_d_eval : D (j phi_is_nonzero) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff kernel_nonzero,
        h_n_le_j_nu]
      exact h_d
    rw [h_d_eval, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [hf_def]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, diophantine_approx_class, E, e_bound, h_factorization_9, order_k_property, h_deformation⟩ := order_prop_13_main_theorem.comb_factorization_exists e j hgen hr_intro hφ
    obtain ⟨⟨apply_endomorphism_to_poly_coefficients, bounded_rat_expr, h_remaining_18, h_rep_condition, norm_quotient_ge_one⟩, -⟩ := hrep diophantine_approx_class
    choose pE e_poly weight_function_algebraic_independence_transformed_family h_transformed h_alg_map_nonzero using fun l => (hrep (E l)).1
    set c := c1 * c2 with h_c_def_4
    set Gc := G.map σ with h_continuous_on_4
    set exponential_nilpotent := P.map σ with hPc
    set diophantine_condition := Q.map σ with one_minus_eps_commutes_with_ad
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => order_prop_13_main_theorem.image_subring Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (exponential_nilpotent.eval z + diophantine_condition.eval z * order_prop_13_main_theorem.single_element Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (order_prop_13_main_theorem.single_element Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (order_prop_13_main_theorem.tube_is_open Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have h_nat_degree_le : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (order_prop_13_main_theorem.has_deriv_at_quotient_on_section hz.1 hz.2).differentiableAt.differentiableWithinAt
    have monic_proof : ∀ i, Measurable (hh i) := fun i => by
      have commutator_in_r : Measurable (order_prop_13_main_theorem.single_element Gc i) := by
        unfold order_prop_13_main_theorem.single_element
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (commutator_in_r.mul (measurable_deriv _))).enorm.pow_const 2
    have h_sqrt_mem : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ order_prop_13_main_theorem.sqrt_2 j := fun r =>
      order_prop_13_main_theorem.scaled_eval_in_subalgebra co_intertwining hcx r le_rfl
    have h_aeval_ne_zero_4 : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (valuation_adjoin_subalgebra j →+* ℂ) → Prop := fun χ =>
      order_prop_13_main_theorem.pull j χ ⟨c, co_intertwining⟩ ≠ 0 ∧ order_prop_13_main_theorem.pull j χ ⟨c * y, h_smul_eq_2⟩ ≠ 0 ∧
      order_prop_13_main_theorem.pull j χ ⟨_, h_sqrt_mem S⟩ ≠ 0 ∧ order_prop_13_main_theorem.pull j χ ⟨_, h_sqrt_mem m⟩ ≠ 0 ∧
      order_prop_13_main_theorem.pull j χ ⟨d, le_mul_of_one⟩ ≠ 0 ∧ order_prop_13_main_theorem.pull j χ ⟨_, h_sqrt_mem sd⟩ ≠ 0 ∧
      order_prop_13_main_theorem.pull j χ ⟨diophantine_approx_class, h_factorization_9⟩ ≠ 0 ∧ order_prop_13_main_theorem.pull j χ ⟨_, h_sqrt_mem h_remaining_18⟩ ≠ 0 ∧
      ∀ l, order_prop_13_main_theorem.pull j χ ⟨_, h_sqrt_mem (weight_function_algebraic_independence_transformed_family l)⟩ ≠ 0
    let bad_locus : Set ℂ := {T | ∃ χ : valuation_adjoin_subalgebra j →+* ℂ, χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧
      χ ⟨j phi_is_nonzero, hφA⟩ = T ∧ ¬ good χ}
    have ht_result : bad_locus.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : field_membership_via_valuation_subring j u) =>
        order_prop_13_main_theorem.countable_specialization_set e j hgen hφ field_membership σ hu0 huo
      refine (((((((((Z _ hc0 co_intertwining).union (Z _ (mul_ne_zero hc0 hy0) h_smul_eq_2)).union
        (Z _ (h_aeval_ne_zero_4 S hS0) (h_sqrt_mem S))).union (Z _ (h_aeval_ne_zero_4 m hmp) (h_sqrt_mem m))).union
        (Z _ moller_character_formula le_mul_of_one)).union (Z _ (h_aeval_ne_zero_4 sd h_weighted_sum_3) (h_sqrt_mem sd))).union (Z _ e_bound h_factorization_9)).union
        (Z _ (h_aeval_ne_zero_4 h_remaining_18 h_rep_condition) (h_sqrt_mem h_remaining_18))).union
        (Set.countable_iUnion fun l => Z _ (h_aeval_ne_zero_4 (weight_function_algebraic_independence_transformed_family l) (h_transformed l)) (h_sqrt_mem (weight_function_algebraic_independence_transformed_family l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have last_component_3 : ∀ T, T ∉ bad_locus → (∑' χ : {χ : valuation_adjoin_subalgebra j →+* ℂ //
        χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧ χ ⟨j phi_is_nonzero, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), h_in_z⟩ / χ.1 ⟨j d, h_val_nonneg⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have cone_satisfaction : ∀ χ : valuation_adjoin_subalgebra j →+* ℂ, χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ →
          χ ⟨j phi_is_nonzero, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (valuation_adjoin_subalgebra j →+* ℂ) → ℂ := fun χ =>
        order_prop_13_main_theorem.pull j χ ⟨c * x, hcx⟩ / order_prop_13_main_theorem.pull j χ ⟨c, co_intertwining⟩
      let omega_matrix_def : (valuation_adjoin_subalgebra j →+* ℂ) → ℂ := fun χ =>
        order_prop_13_main_theorem.pull j χ ⟨c * y, h_smul_eq_2⟩ / order_prop_13_main_theorem.pull j χ ⟨c, co_intertwining⟩
      have key : ∀ χ : {χ : valuation_adjoin_subalgebra j →+* ℂ //
          χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧ χ ⟨j phi_is_nonzero, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            order_prop_13_main_theorem.single_element Gc i (zc χ.1) = omega_matrix_def χ.1 ∧
            ‖χ.1 ⟨j (d * f), h_in_z⟩ / χ.1 ⟨j d, h_val_nonneg⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, galois_factor_multiplicative, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := cone_satisfaction χ h1 h2
        have hε := order_prop_13_main_theorem.pull_comp_eq_pull_comap j χ h1
        have exists_lift_with_decomposition := order_prop_13_main_theorem.ring_hom_sqrt_ratio_squared (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε h_smul_eq_2 hy term_rlfrrq g1
        have hw0 : omega_matrix_def χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, commutator_in_r⟩ := order_prop_13_main_theorem.sqrt_branch_surjective exists_lift_with_decomposition hw0
        have ev := fun r : k[X] =>
          order_prop_13_main_theorem.ring_hom_scaled_eval_formula (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε r (le_refl r.natDegree) g1
        have h_intro_107 : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply galois_factor_multiplicative; rw [ev S, h0, mul_zero]
        have h_convolution_2 : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply analytic_zeta_polynomial_dependence_result; rw [ev m, h0, mul_zero]
        have h_eval_nonzero_4 : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply auxiliary_lie_divisor_coefficient_bound; rw [ev sd, h0, mul_zero]
        have h_phi_prop_3 := order_prop_13_main_theorem.ring_hom_quotient_formula (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε h_smul_eq_2 field_membership h_adjoin_ratio g1 h_intro_107
        have det_nonzero_2 := order_prop_13_main_theorem.ring_hom_quotient_formula (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε h_smul_eq_2 le_mul_of_one hdr g1 h_eval_nonzero_4
        have h_ring_hom_quotient := order_prop_13_main_theorem.ring_hom_quotient_formula (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε h_smul_eq_2 h_moller_formula h_aeval_eq_12 g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero h_eval_nonzero_4 h_convolution_2)
        have homogeneous_poly_deriv_at_zero := (order_prop_13_main_theorem.has_deriv_at_quotient_on_section (exponential_nilpotent := exponential_nilpotent) (diophantine_condition := diophantine_condition) hzi h_intro_107).deriv
        have hN : (m.map σ).eval (zc χ) = (order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) ^ 2 -
            (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [h_m_def, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            order_prop_13_main_theorem.wronskian_like_commutes_with_ring_map, order_prop_13_main_theorem.wronskian_commutes_with_ring_map, eval_sub, eval_mul, eval_pow]
          rfl
        have det_function_exists : (order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) +
            (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ) * omega_matrix_def χ ≠ 0 := by
          intro h0; apply h_convolution_2; rw [hN, ← exists_lift_with_decomposition]; linear_combination
            ((order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) - (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ) * omega_matrix_def χ) * h0
        have h_weyl_neg_inv : (order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) -
            (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ) * omega_matrix_def χ ≠ 0 := by
          intro h0; apply h_convolution_2; rw [hN, ← exists_lift_with_decomposition]; linear_combination
            ((order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) + (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ) * omega_matrix_def χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, h_intro_107⟩, ?_, ?_, commutator_in_r, ?_⟩
        · show (exponential_nilpotent.eval _ + diophantine_condition.eval _ * order_prop_13_main_theorem.single_element Gc i _) / Sc.eval _ = T
          rw [commutator_in_r]
          exact h_phi_prop_3.symm.trans h2
        · show deriv (fun z => (exponential_nilpotent.eval z + diophantine_condition.eval z * order_prop_13_main_theorem.single_element Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [homogeneous_poly_deriv_at_zero, commutator_in_r]
          exact div_ne_zero det_function_exists (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 h_intro_107))
        · show ‖χ ⟨j (d * f), h_in_z⟩ / χ ⟨j d, h_val_nonneg⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (order_prop_13_main_theorem.single_element Gc i (zc χ) * deriv (fun z => (exponential_nilpotent.eval z + diophantine_condition.eval z *
              order_prop_13_main_theorem.single_element Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), h_in_z⟩ = order_prop_13_main_theorem.pull j χ ⟨d * f, h_moller_formula⟩ := rfl
          have hb : χ ⟨j d, h_val_nonneg⟩ = order_prop_13_main_theorem.pull j χ ⟨d, le_mul_of_one⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (weighted_matrix_sum.map σ).eval (zc χ) * omega_matrix_def χ ≠ 0 := by
            intro h0; apply integer_null_vector_existence_result; rw [det_nonzero_2, h0, zero_div]
          rw [ha, hb, h_ring_hom_quotient, det_nonzero_2, homogeneous_poly_deriv_at_zero, commutator_in_r]
          have h_pullback_base : omega_matrix_def χ ^ 2 = (G.map σ).eval (zc χ) := exists_lift_with_decomposition
          have eval_zc_chi : (order_prop_13_main_theorem.polynomial_wronskian_like_expr (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (order_prop_13_main_theorem.polynomial_wronskian (P.map σ) (S.map σ)).eval (zc χ) * omega_matrix_def χ ≠ 0 := det_function_exists
          have valuation_tile_bound : (order_prop_13_main_theorem.polynomial_wronskian_like_expr (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (order_prop_13_main_theorem.polynomial_wronskian (P.map σ) (S.map σ)).eval (zc χ) * omega_matrix_def χ ≠ 0 := h_weyl_neg_inv
          have h_size_param_class : (S.map σ).eval (zc χ) ≠ 0 := h_intro_107
          have subalgebra_le_e : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, order_prop_13_main_theorem.wronskian_like_commutes_with_ring_map]
            rfl
          have hb_applied : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, order_prop_13_main_theorem.wronskian_commutes_with_ring_map]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have h_valuation_sq_sub : (order_prop_13_main_theorem.polynomial_wronskian_like_expr Gc diophantine_condition Sc).eval (zc χ) ^ 2 -
              (order_prop_13_main_theorem.polynomial_wronskian exponential_nilpotent Sc).eval (zc χ) ^ 2 * omega_matrix_def χ ^ 2 ≠ 0 := by
            rw [exists_lift_with_decomposition]; rwa [hN] at h_convolution_2
          rw [subalgebra_le_e, hb_applied, hN, ← h_pullback_base]
          exact order_prop_13_main_theorem.b_eq_at_q h_eval_nonzero_4 h_intro_107 hw0 hnum det_function_exists h_weyl_neg_inv
      have group_convolution_form : ∀ χ : {χ : valuation_adjoin_subalgebra j →+* ℂ //
          χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧ χ ⟨j phi_is_nonzero, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ order_prop_13_main_theorem.sqrt_2 j) (pu rational_units_to_U_map value_group_s : k[X]),
          u * aeval x value_group_s = aeval x pu + aeval x rational_units_to_U_map * y →
          order_prop_13_main_theorem.pull j χ.1 ⟨_, h_sqrt_mem value_group_s⟩ ≠ 0 →
          order_prop_13_main_theorem.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (rational_units_to_U_map.map σ).eval (zc χ.1) * omega_matrix_def χ.1) / (value_group_s.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu rational_units_to_U_map value_group_s hr kernel_nonzero
        have hε := order_prop_13_main_theorem.pull_comp_eq_pull_comap j χ h1
        have g1 := (cone_satisfaction χ h1 h2).1
        have log_height_upper_bound_height_bounds_and_monotonicity : (value_group_s.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply kernel_nonzero
          rw [order_prop_13_main_theorem.ring_hom_scaled_eval_formula (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε value_group_s le_rfl g1, h0,
            mul_zero]
        exact order_prop_13_main_theorem.ring_hom_quotient_formula (order_prop_13_main_theorem.pull j χ) co_intertwining hcx hε h_smul_eq_2 hu hr g1 log_height_upper_bound_height_bounds_and_monotonicity
      choose ii hzi h_phi_y hdi hwi hsum using key
      let emb : {χ : valuation_adjoin_subalgebra j →+* ℂ //
          χ.comp (algebraMap k (valuation_adjoin_subalgebra j)) = σ ∧ χ ⟨j phi_is_nonzero, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, h_phi_y χ, hdi χ⟩
      have h_next_component : Function.Injective emb := by
        intro h_chi_prop_3 h_chi_prop h12
        have hi : ii h_chi_prop_3 = ii h_chi_prop := congrArg Sigma.fst h12
        have hz : zc h_chi_prop_3.1 = zc h_chi_prop.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : omega_matrix_def h_chi_prop_3.1 = omega_matrix_def h_chi_prop.1 := by rw [← hwi h_chi_prop_3, ← hwi h_chi_prop, hi, hz]
        obtain ⟨-, -, -, -, -, -, h_remaining_result, obtain_component_5, h_last_19⟩ := cone_satisfaction h_chi_prop_3.1 h_chi_prop_3.2.1 h_chi_prop_3.2.2
        obtain ⟨-, -, -, -, -, -, -, h_result_6, h_last_component_30⟩ := cone_satisfaction h_chi_prop.1 h_chi_prop.2.1 h_chi_prop.2.2
        have h_sum_le_tower := order_prop_13_main_theorem.pair_test_set (order_prop_13_main_theorem.pull j h_chi_prop_3.1) (order_prop_13_main_theorem.pull j h_chi_prop.1)
          (order_prop_13_main_theorem.pull_comp_eq_pull_comap j h_chi_prop_3.1 h_chi_prop_3.2.1) (order_prop_13_main_theorem.pull_comp_eq_pull_comap j h_chi_prop.1 h_chi_prop.2.1)
          ⟨phi_is_nonzero, field_membership⟩ ⟨diophantine_approx_class, h_factorization_9⟩ (fun l => ⟨E l, order_k_property l⟩) (h_chi_prop_3.2.2.trans h_chi_prop.2.2.symm)
          (by rw [group_convolution_form h_chi_prop_3 diophantine_approx_class h_factorization_9 apply_endomorphism_to_poly_coefficients bounded_rat_expr h_remaining_18 norm_quotient_ge_one obtain_component_5, group_convolution_form h_chi_prop diophantine_approx_class h_factorization_9 apply_endomorphism_to_poly_coefficients bounded_rat_expr h_remaining_18 norm_quotient_ge_one h_result_6, hz, hw])
          h_remaining_result
          (fun l => by
            rw [group_convolution_form h_chi_prop_3 (E l) (order_k_property l) (pE l) (e_poly l) (weight_function_algebraic_independence_transformed_family l) (h_alg_map_nonzero l) (h_last_19 l),
              group_convolution_form h_chi_prop (E l) (order_k_property l) (pE l) (e_poly l) (weight_function_algebraic_independence_transformed_family l) (h_alg_map_nonzero l) (h_last_component_30 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := h_deformation f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (intertwining_structured_decomposition_partition_3 v.1).1 v.2
        have frame_derivative_formula : v = ⟨j f, order_prop_13_main_theorem.valuation_image_in_target j hfo⟩ := Subtype.ext hfv.symm
        rw [frame_derivative_formula]
        exact h_sum_le_tower ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective h_next_component
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ht_result.measure_zero volume)] with T hT
          exact last_component_3 T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := order_prop_13_main_theorem.change_of_variables_integral_bound holo_poly_eval hUo h_nat_degree_le monic_proof
      _ ≤ ∑ _i : Fin 4, top_val pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact order_prop_13_main_theorem.norm_inequality_with_square_root (order_prop_13_main_theorem.sqrt_branch_squares_to_original Gc i z) (order_prop_13_main_theorem.sqrt_branch_nonzero_on_domain hz.1)
      _ = 4 * top_val pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := top_val_eq

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
