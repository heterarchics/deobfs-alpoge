module
public import Proofs.q_expansion_conjecture_2
import Proofs.q_expansion_algebra

@[expose] public section

namespace valuation_height_bounds_3.shimura_valuation_approximation

open UpperHalfPlane
open scoped MatrixGroups Classical

open Function.Periodic Finset.HasAntidiagonal

variable {A Ω : Type} [CommRing A] [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {κ : A →+* Ω}
  {x₁ x₂ : Ω} {Λ : WithTop ℝ} {D : ℕ}

theorem valuation_mul_lower_bound {a b : Ω} (ha : Λ ≤ ν a) (hb : 0 ≤ ν b) : Λ ≤ ν (a * b) := by
  rw [AddValuation.map_mul]
  simpa using add_le_add ha hb

theorem valuation_mul_upper_bound {a b : Ω} {r M : ℝ} (ha : ν a ≤ (M : WithTop ℝ))
    (h : ((r + M : ℝ) : WithTop ℝ) ≤ ν (a * b)) : (r : WithTop ℝ) ≤ ν b := by
  rw [AddValuation.map_mul, WithTop.coe_add, add_comm] at h
  exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).1 (h.trans (add_le_add_left ha _))

private lemma valuation_pow_nonneg_shimura_valuation_approximation {a : Ω} (ha : 0 ≤ ν a) (k : ℕ) : 0 ≤ ν (a ^ k) := by
  rw [AddValuation.map_pow]
  exact nsmul_nonneg ha k

theorem valuation_int_nonneg_shimura_valuation_approximation (k : ℤ) : 0 ≤ ν (k : Ω) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; exact AddValuation.map_le_add ν ih (by simp)
  | pred k ih => push_cast at ih ⊢; exact AddValuation.map_le_sub ν ih (by simp)

theorem valuation_finset_prod_bound {E : Type} (s : Finset E) {f : E → Ω} {r : ℝ}
    (h : ∀ e, ν (f e) ≤ (r : WithTop ℝ)) :
    ν (∏ e ∈ s, f e) ≤ ((s.card * r : ℝ) : WithTop ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, AddValuation.map_mul, Finset.card_insert_of_notMem hi,
      show (((s.card + 1 : ℕ) : ℝ) * r) = r + s.card * r by push_cast; ring, WithTop.coe_add]
    exact add_le_add (h i) ih

def grid_range (D : ℕ) : Finset (ℕ × ℕ) := Finset.range (D + 1) ×ˢ Finset.range (D + 1)

private lemma mem_grid_range_iff {q : ℕ × ℕ} : q ∈ grid_range D ↔ q.1 ≤ D ∧ q.2 ≤ D := by
  simp [grid_range]

def partial_sum_in_set (κ : A →+* Ω) (x₁ x₂ : Ω) (D : ℕ) (c : ℕ × ℕ → A) : Ω :=
  ∑ q ∈ grid_range D, κ (c q) * x₁ ^ q.1 * x₂ ^ q.2

structure valuation_bound_data (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (x₁ x₂ : Ω)
    (Λ : WithTop ℝ) (D : ℕ) : Prop where
  coeff : ∀ z, 0 ≤ ν (κ z)
  left : 0 ≤ ν x₁
  right : 0 ≤ ν x₂
  multilinear_eval_pow : Λ ≤ ν (x₁ ^ (D + 1))
  lambda_le_valuation : Λ ≤ ν (x₂ ^ (D + 1))
  nonneg : 0 ≤ Λ

private lemma valuation_bound_data.valuation_bound_term_nonneg (h : valuation_bound_data ν κ x₁ x₂ Λ D) (z : A) (a b : ℕ) :
    0 ≤ ν (κ z * x₁ ^ a * x₂ ^ b) :=
  valuation_mul_lower_bound (valuation_mul_lower_bound (h.coeff z) (valuation_pow_nonneg_shimura_valuation_approximation h.left a))
    (valuation_pow_nonneg_shimura_valuation_approximation h.right b)

private lemma valuation_bound_data.valuation_bound_outside_grid (h : valuation_bound_data ν κ x₁ x₂ Λ D) (z : A) {q : ℕ × ℕ}
    (hq : q ∉ grid_range D) : Λ ≤ ν (κ z * x₁ ^ q.1 * x₂ ^ q.2) := by
  rw [mem_grid_range_iff, not_and_or, not_le, not_le] at hq
  rcases hq with hq | hq
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hq
    rw [show κ z * x₁ ^ q.1 * x₂ ^ q.2 = x₁ ^ (D + 1) * (κ z * x₁ ^ k * x₂ ^ q.2) by
      rw [hk]; ring]
    exact valuation_mul_lower_bound h.multilinear_eval_pow (h.valuation_bound_term_nonneg _ _ _)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hq
    rw [show κ z * x₁ ^ q.1 * x₂ ^ q.2 = x₂ ^ (D + 1) * (κ z * x₁ ^ q.1 * x₂ ^ k) by
      rw [hk]; ring]
    exact valuation_mul_lower_bound h.lambda_le_valuation (h.valuation_bound_term_nonneg _ _ _)

private lemma valuation_bound_data.partial_sum_nonneg_valuation (h : valuation_bound_data ν κ x₁ x₂ Λ D) (D' : ℕ)
    (c : ℕ × ℕ → A) : 0 ≤ ν (partial_sum_in_set κ x₁ x₂ D' c) :=
  AddValuation.map_le_sum ν fun _ _ => h.valuation_bound_term_nonneg _ _ _

theorem valuation_bound_data.tail_valuation_bound (h : valuation_bound_data ν κ x₁ x₂ Λ D) {D' : ℕ} (hD : D ≤ D')
    (c : ℕ × ℕ → A) : Λ ≤ ν (partial_sum_in_set κ x₁ x₂ D' c - partial_sum_in_set κ x₁ x₂ D c) := by
  have hsub : grid_range D ⊆ grid_range D' := fun q hq => by
    rw [mem_grid_range_iff] at hq ⊢
    omega
  rw [partial_sum_in_set, partial_sum_in_set, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  exact AddValuation.map_le_sum ν fun q hq => h.valuation_bound_outside_grid _ (Finset.mem_sdiff.1 hq).2

variable [Algebra A ℂ] {N : ℕ}

def approximates_shimura_valuation_approximation (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (x₁ x₂ : Ω) (Λ : WithTop ℝ)
    (D N : ℕ) (f : ℍ → ℍ → ℂ) (y : Ω) : Prop :=
  ∃ c : ℕ × ℕ → A, (∀ τ σ : ℍ, HasSum (fun q : ℕ × ℕ =>
    algebraMap A ℂ (c q) * qParam N τ ^ q.1 * qParam N σ ^ q.2) (f τ σ)) ∧
    Λ ≤ ν (y - partial_sum_in_set κ x₁ x₂ D c)

variable {f g : ℍ → ℍ → ℂ} {y z : Ω}

theorem approximates_shimura_valuation_approximation.congr (hf : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N f y) (h : ∀ τ σ, g τ σ = f τ σ)
    (hz : z = y) : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N g z := by
  rwa [show g = f from funext fun τ => funext (h τ), hz]

theorem approximates_shimura_valuation_approximation.add (hf : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N f y) (hg : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N g z) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => f τ σ + g τ σ) (y + z) := by
  obtain ⟨c, hc, hy⟩ := hf
  obtain ⟨d, hd, hz⟩ := hg
  refine ⟨c + d, fun τ σ => ?_, ?_⟩
  · simpa only [Pi.add_apply, map_add, add_mul] using (hc τ σ).add (hd τ σ)
  · convert AddValuation.map_le_add ν hy hz using 2
    simp only [partial_sum_in_set, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring

private lemma has_sum_antidiagonal_mul [Finset.HasAntidiagonal (ℕ × ℕ)] {F G : ℕ × ℕ → ℂ} {a b : ℂ}
    (hF : HasSum F a) (hG : HasSum G b) :
    HasSum (fun q => ∑ u ∈ antidiagonal q, F u.1 * G u.2) (a * b) := by
  have hF' : Summable fun q => ‖F q‖ := summable_norm_iff.2 hF.summable
  have hG' : Summable fun q => ‖G q‖ := summable_norm_iff.2 hG.summable
  have hFG : Summable fun u : (ℕ × ℕ) × (ℕ × ℕ) => F u.1 * G u.2 :=
    summable_mul_of_summable_norm hF' hG'
  rw [← hF.tsum_eq, ← hG.tsum_eq,
    hF.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hG.summable hFG]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hFG).hasSum

theorem approximates_shimura_valuation_approximation.mul (h : valuation_bound_data ν κ x₁ x₂ Λ D) (hf : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N f y)
    (hg : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N g z) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => f τ σ * g τ σ) (y * z) := by
  obtain ⟨c, hc, hy⟩ := hf
  obtain ⟨d, hd, hz⟩ := hg
  let : Finset.HasAntidiagonal (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
  refine ⟨fun q => ∑ u ∈ antidiagonal q, c u.1 * d u.2, fun τ σ => ?_, ?_⟩
  · convert has_sum_antidiagonal_mul (hc τ σ) (hd τ σ) using 2 with q
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← mem_antidiagonal.1 hu]
    simp only [Prod.fst_add, Prod.snd_add, pow_add, map_mul]
    ring
  · set G : (ℕ × ℕ) × (ℕ × ℕ) → Ω := fun u =>
      κ (c u.1 * d u.2) * x₁ ^ (u.1 + u.2).1 * x₂ ^ (u.1 + u.2).2 with hG
    have e₁ : partial_sum_in_set κ x₁ x₂ D c * partial_sum_in_set κ x₁ x₂ D d =
        ∑ u ∈ grid_range D ×ˢ grid_range D, G u := by
      rw [partial_sum_in_set, partial_sum_in_set, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [hG, Prod.fst_add, Prod.snd_add, pow_add, map_mul]
      ring
    have e₂ : partial_sum_in_set κ x₁ x₂ D (fun q => ∑ u ∈ antidiagonal q, c u.1 * d u.2) =
        ∑ u ∈ (grid_range D ×ˢ grid_range D).filter fun u => u.1 + u.2 ∈ grid_range D, G u := by
      rw [← Finset.sum_fiberwise_eq_sum_filter, partial_sum_in_set]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr ?_ fun u hu => ?_
      · ext u
        simp only [mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
          mem_grid_range_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hq ⊢
        omega
      · rw [hG, ← (Finset.mem_filter.1 hu).2]
    have h₃ : Λ ≤ ν (partial_sum_in_set κ x₁ x₂ D c * partial_sum_in_set κ x₁ x₂ D d -
        partial_sum_in_set κ x₁ x₂ D (fun q => ∑ u ∈ antidiagonal q, c u.1 * d u.2)) := by
      rw [e₁, e₂, ← Finset.sum_filter_add_sum_filter_not _ fun u => u.1 + u.2 ∈ grid_range D,
        add_sub_cancel_left]
      exact AddValuation.map_le_sum ν fun u hu => h.valuation_bound_outside_grid _ (Finset.mem_filter.1 hu).2
    have hz₀ : 0 ≤ ν z := by
      simpa using AddValuation.map_le_add ν (h.nonneg.trans hz) (h.partial_sum_nonneg_valuation D d)
    convert AddValuation.map_le_add ν (AddValuation.map_le_add ν (valuation_mul_lower_bound hy hz₀)
      (valuation_mul_lower_bound hz (h.partial_sum_nonneg_valuation D c))) h₃ using 2
    ring

theorem approximates_monomial (h : valuation_bound_data ν κ x₁ x₂ Λ D) (u : A) (a b : ℕ) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => algebraMap A ℂ u * qParam N τ ^ a * qParam N σ ^ b)
      (κ u * x₁ ^ a * x₂ ^ b) := by
  refine ⟨Pi.single (a, b) u, fun τ σ => ?_, ?_⟩
  · convert hasSum_single (a, b) fun q hq => ?_ using 1 <;> simp [*]
  · by_cases hq : (a, b) ∈ grid_range D
    · rw [partial_sum_in_set, Finset.sum_eq_single_of_mem (a, b) hq fun q _ hq => by simp [hq]]
      simp
    · rw [partial_sum_in_set, Finset.sum_eq_zero fun q hq' => by
        simp [show q ≠ (a, b) from fun e => hq (e ▸ hq')], sub_zero]
      exact h.valuation_bound_outside_grid u hq

theorem approximates_shimura_valuation_approximation.eval_finset_sum_valuation_height_bounds_5 (h : valuation_bound_data ν κ x₁ x₂ Λ D) {E : Type} (s : Finset E)
    {f : E → ℍ → ℍ → ℂ} {y : E → Ω} (hf : ∀ e ∈ s, approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (f e) (y e)) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => ∑ e ∈ s, f e τ σ) (∑ e ∈ s, y e) := by
  induction s using Finset.induction_on with
  | empty => exact (approximates_monomial h 0 0 0).congr (by simp) (by simp)
  | insert i s hi ih =>
    exact ((hf i (by simp)).add (ih fun e he => hf e (by simp [he]))).congr
      (fun _ _ => Finset.sum_insert hi) (Finset.sum_insert hi)

theorem approximates_shimura_valuation_approximation.finset_prod_x (h : valuation_bound_data ν κ x₁ x₂ Λ D) {E : Type} (s : Finset E)
    {f : E → ℍ → ℍ → ℂ} {y : E → Ω} (hf : ∀ e ∈ s, approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (f e) (y e)) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => ∏ e ∈ s, f e τ σ) (∏ e ∈ s, y e) := by
  induction s using Finset.induction_on with
  | empty => exact (approximates_monomial h 1 0 0).congr (by simp) (by simp)
  | insert i s hi ih =>
    exact ((hf i (by simp)).mul h (ih fun e he => hf e (by simp [he]))).congr
      (fun _ _ => Finset.prod_insert hi) (Finset.prod_insert hi)

private lemma approximates_shimura_valuation_approximation.sub_eval_monotone (hA : Function.Injective (algebraMap A ℂ)) (hN : 0 < N)
    (hy : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N f y) (hz : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N f z) : Λ ≤ ν (y - z) := by
  obtain ⟨c, hc, hy⟩ := hy
  obtain ⟨d, hd, hz⟩ := hz
  have hcd : c = d := by
    set e : ℕ × ℕ → ℂ := fun q => algebraMap A ℂ (c q) - algebraMap A ℂ (d q) with he
    have h0 : ∀ τ σ : ℍ, HasSum (fun q : ℕ × ℕ => e q * qParam N τ ^ q.1 * qParam N σ ^ q.2) 0 :=
      fun τ σ => by simpa only [he, sub_mul, sub_self] using (hc τ σ).sub (hd τ σ)
    funext q
    refine hA (sub_eq_zero.1 ?_)
    refine ModularForm.qparam_hassum_zero_implies_coeff_zero hN (d := fun b => e (q.1, b))
      (fun σ => ?_) q.2
    have hs : ∀ a, Summable fun b => e (a, b) * qParam N σ ^ b := fun a => by
      have h1 := (h0 I σ).summable.prod_factor a
      have hq : qParam N (I : ℍ) ^ a ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
      refine ((h1.mul_left (qParam N (I : ℍ) ^ a)⁻¹).congr fun b => ?_)
      field_simp
    have h2 := ModularForm.qparam_hassum_zero_implies_coeff_zero hN
      (d := fun a => ∑' b, e (a, b) * qParam N σ ^ b) (fun τ => (h0 τ σ).prod_fiberwise fun a => ?_)
      q.1
    · exact h2 ▸ (hs q.1).hasSum
    · convert (hs a).hasSum.mul_right (qParam N τ ^ a) using 2
      ring
  subst hcd
  simpa using AddValuation.map_le_sub ν hy hz

theorem has_sum_diagonal_reindexing {γ : ℕ → ℂ} {S X : ℂ} (h : HasSum (fun i => γ i * S ^ i) X)
    (T : ℂ) :
    HasSum (fun q : ℕ × ℕ => (if q.2 = 0 then γ q.1 else 0) * S ^ q.1 * T ^ q.2) X ∧
      HasSum (fun q : ℕ × ℕ => (if q.1 = 0 then γ q.2 else 0) * T ^ q.1 * S ^ q.2) X := by
  have h1 : HasSum (fun q : ℕ × ℕ => (if q.2 = 0 then γ q.1 else 0) * S ^ q.1 * T ^ q.2) X := by
    refine ((Prod.mk_left_injective (0 : ℕ)).hasSum_iff fun q hq => ?_).1 ?_
    · have : q.2 ≠ 0 := fun e => hq ⟨q.1, Prod.ext rfl e.symm⟩
      simp [this]
    · simpa [Function.comp_def] using h
  refine ⟨h1, ?_⟩
  convert (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h1 using 2
  exact mul_right_comm _ _ _

private lemma approximation_from_truncated_sum (h : valuation_bound_data ν κ x₁ x₂ Λ D) {γ : ℕ → A} {φ : ℍ → ℂ}
    (hφ : ∀ τ : ℍ, HasSum (fun i => algebraMap A ℂ (γ i) * qParam N τ ^ i) (φ τ)) {D' : ℕ}
    (hD : D ≤ D') (hy : Λ ≤ ν (y - ∑ i ∈ Finset.range (D' + 1), κ (γ i) * x₁ ^ i)) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ _ => φ τ) y := by
  refine ⟨fun q => if q.2 = 0 then γ q.1 else 0, fun τ σ => ?_, ?_⟩
  · simpa only [apply_ite (algebraMap A ℂ), map_zero] using (has_sum_diagonal_reindexing (hφ τ) _).1
  · convert AddValuation.map_le_add ν hy
      (h.tail_valuation_bound hD fun q => if q.2 = 0 then γ q.1 else 0) using 2
    simp [partial_sum_in_set, grid_range, Finset.sum_product, apply_ite κ]

theorem approximates_shimura_valuation_approximation.swap (hf : approximates_shimura_valuation_approximation ν κ x₂ x₁ Λ D N f y) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => f σ τ) y := by
  obtain ⟨c, hc, hy⟩ := hf
  refine ⟨fun q => c q.swap, fun τ σ => ?_, ?_⟩
  · convert (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hc σ τ) using 2
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  · convert hy using 3
    simp only [partial_sum_in_set, grid_range, Finset.sum_product, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
    simp only [mul_right_comm]

theorem qexp_bound_transfer (h : valuation_bound_data ν κ x₁ x₂ Λ D) (hN : 0 < N) {c : ℕ → ℤ}
    (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun i => (c i : ℂ)) {J : Ω}
    (left_kernel_of_one_minus_eps : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D →
      Λ ≤ ν (J * x₁ ^ N - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₁ ^ (N * i))) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ _ => qParam N τ ^ N * modular_j_invariant_ratio τ) (x₁ ^ N * J) := by
  obtain ⟨D₀, h_eventually_2⟩ := left_kernel_of_one_minus_eps
  have hinj : Function.Injective fun i : ℕ => N * i := mul_right_injective₀ hN.ne'
  refine approximation_from_truncated_sum h (γ := fun i => if N ∣ i then (c (i / N) : A) else 0) (fun τ => ?_)
    (D' := N * (D₀ + D)) (by nlinarith) ?_
  · refine (hinj.hasSum_iff fun i hi => ?_).1 ?_
    · have : ¬ N ∣ i := fun ⟨k, hk⟩ => hi ⟨k, hk.symm⟩
      simp [this]
    · have h1 := hc.2 τ
      rw [ModularForm.qparam_one_pow_p hN, pow_one] at h1
      simpa [Function.comp_def, pow_mul, Nat.mul_div_cancel_left _ hN] using h1
  · rw [mul_comm]
    convert h_eventually_2 (D₀ + D) (by omega) using 3
    symm
    refine Finset.sum_of_injOn (fun i => N * i) hinj.injOn (fun i hi => ?_) (fun i hi hi' => ?_)
      fun i _ => by simp [Nat.mul_div_cancel_left _ hN]
    · simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff] at hi ⊢
      exact Nat.mul_le_mul_left _ hi
    · have : ¬ N ∣ i := by
        rintro ⟨k, rfl⟩
        refine hi' ⟨k, ?_, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Nat.lt_succ_iff] at hi ⊢
        exact Nat.le_of_mul_le_mul_left hi hN
      simp [this]

private lemma approximation_multivariate_polynomial_combination (h : valuation_bound_data ν κ x₁ x₂ Λ D) {J₁ J₂ : Ω}
    (h₁ : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ _ => qParam N τ ^ N * modular_j_invariant_ratio τ) (x₁ ^ N * J₁))
    (h₂ : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun _ σ => qParam N σ ^ N * modular_j_invariant_ratio σ) (x₂ ^ N * J₂))
    {P : MvPolynomial (Fin 2) A} {a : ℕ} (hP₁ : P.degreeOf 0 ≤ a / N) (hP₂ : P.degreeOf 1 ≤ a / N) :
    approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N
      (fun τ σ => qParam N τ ^ a * qParam N σ ^ a * MvPolynomial.aeval ![modular_j_invariant_ratio τ, modular_j_invariant_ratio σ] P)
      (x₁ ^ a * x₂ ^ a * MvPolynomial.eval₂ κ ![J₁, J₂] P) := by
  have hle : ∀ d ∈ P.support, N * d 0 ≤ a ∧ N * d 1 ≤ a := fun d hd =>
    ⟨(Nat.mul_le_mul_left N ((MvPolynomial.monomial_le_degreeOf 0 hd).trans hP₁)).trans
      (Nat.mul_div_le a N),
    (Nat.mul_le_mul_left N ((MvPolynomial.monomial_le_degreeOf 1 hd).trans hP₂)).trans
      (Nat.mul_div_le a N)⟩
  have key : ∀ {R : Type} [CommRing R] (u s t j k : R), ∀ d ∈ P.support,
      s ^ a * t ^ a * (u * (j ^ d 0 * k ^ d 1)) = u * s ^ (a - N * d 0) * t ^ (a - N * d 1) *
        (∏ _i ∈ Finset.range (d 0), s ^ N * j) * ∏ _i ∈ Finset.range (d 1), t ^ N * k := by
    intro R _ u s t j k d hd
    obtain ⟨e₁, he₁⟩ := Nat.exists_eq_add_of_le (hle d hd).1
    obtain ⟨e₂, he₂⟩ := Nat.exists_eq_add_of_le (hle d hd).2
    rw [show a - N * d 0 = e₁ by omega, show a - N * d 1 = e₂ by omega,
      show s ^ a = s ^ (N * d 0 + e₁) by rw [← he₁], show t ^ a = t ^ (N * d 1 + e₂) by rw [← he₂]]
    simp only [Finset.prod_const, Finset.card_range]
    ring
  refine (approximates_shimura_valuation_approximation.eval_finset_sum_valuation_height_bounds_5 h P.support fun d _ => ((approximates_monomial h (P.coeff d) (a - N * d 0)
    (a - N * d 1)).mul h (approximates_shimura_valuation_approximation.finset_prod_x h (Finset.range (d 0)) fun _ _ => h₁)).mul h
      (approximates_shimura_valuation_approximation.finset_prod_x h (Finset.range (d 1)) fun _ _ => h₂)).congr (fun τ σ => ?_) ?_
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => by simpa using key _ _ _ _ _ d hd
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => by simpa using key _ _ _ _ _ d hd

theorem approximates_shimura_valuation_approximation.approximation_vanishing_implies_valuation_bound (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    (hA : Function.Injective (algebraMap A ℂ)) (hN : 0 < N) (h : valuation_bound_data ν κ x₁ x₂ Λ D)
    {J₁ J₂ : Ω}
    (h₁ : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ _ => qParam N τ ^ N * modular_j_invariant_ratio τ) (x₁ ^ N * J₁))
    (h₂ : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun _ σ => qParam N σ ^ N * modular_j_invariant_ratio σ) (x₂ ^ N * J₂)) {a : ℕ}
    (hf : approximates_shimura_valuation_approximation ν κ x₁ x₂ Λ D N (fun τ σ => qParam N τ ^ a * qParam N σ ^ a * f τ σ) y)
    (hf₁ : ∀ (γ : SL(2, ℤ)) τ σ, f (γ • τ) σ = f τ σ)
    (hf₂ : ∀ (γ : SL(2, ℤ)) τ σ, f τ (γ • σ) = f τ σ)
    (h0 : ∀ P : MvPolynomial (Fin 2) A, (∀ τ σ, f τ σ = MvPolynomial.aeval ![modular_j_invariant_ratio τ, modular_j_invariant_ratio σ] P) →
      MvPolynomial.eval₂ κ ![J₁, J₂] P = 0) : Λ ≤ ν y := by
  obtain ⟨c, hc, -⟩ := id hf
  obtain ⟨P, hP₁, hP₂, -, hP⟩ := card_lower_bound_2 A ⊤ N a a (fun i j => c (i, j)) f hN hf₁ hf₂
    (fun _ _ => Submodule.mem_top) hc
  have h3 := (approximation_multivariate_polynomial_combination h h₁ h₂ hP₁ hP₂).congr
    (g := fun τ σ => qParam N τ ^ a * qParam N σ ^ a * f τ σ) (fun τ σ => by rw [hP]) rfl
  simpa [h0 P hP] using hf.sub_eval_monotone hA hN h3

end valuation_height_bounds_3.shimura_valuation_approximation
