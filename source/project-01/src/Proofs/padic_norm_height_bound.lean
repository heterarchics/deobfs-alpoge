module
public import Proofs.roth_height_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open bounded_height_framework_2.One bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

namespace padic_norm_comparison_lemmas

theorem padicNorm_le_one_iff_padicValRat_nonneg {q : ℕ} [Fact q.Prime] (z : ℚ) : padicNorm q z ≤ 1 ↔ 0 ≤ padicValRat q z := by
  by_cases hz : z = 0
  · simp [hz]
  have hq : (1 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [padicNorm.eq_zpow_of_nonzero hz, zpow_le_one_iff_right₀ hq]
  omega

theorem archimedean_abs_val_le_iff (z c : ℚ) : weighted_norm_adelic_transcendence_setup none z ≤ c ↔ |z| ≤ c := by
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  constructor <;> intro h <;> exact_mod_cast h

theorem padic_abs_val_le_iff_padicNorm (q : Nat.Primes) (z c : ℚ) : weighted_norm_adelic_transcendence_setup (some q) z ≤ c ↔ padicNorm q z ≤ c := by
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  constructor <;> intro h <;> exact_mod_cast h

theorem mem_and_inv_mem_implies_reduction_nonzero {ι κ : Type} [Fintype κ] {R : ℕ} (hR : 0 < R) {x u u' : ι → ℚ} {g y y' : κ → ℚ}
    (h : ∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
      ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) (i : κ) :
    (y i = 0 ∧ y' i = 0) ∨ ∃ l, x l = g i ∧ u l = y i ∧ u' l = y' i := by
  classical
  have he : ∀ j, |(Pi.single i 1 : κ → ℤ) j| ≤ R := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  simpa [Pi.single_apply] using h _ he

theorem self_le_one_mul {a b : ℚ} (ha : a ≤ 1) (corollary_Q : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

end padic_norm_comparison_lemmas

open padic_norm_comparison_lemmas in
theorem namespace_assembly_height_bound_roth_theorem : padic_norm_comparison_lemmas := by
  intro _ ball ι κ _ _ w R x u u' I g y y' hR hx hu hu' hg hk hk' hc
  classical
  obtain ⟨-, hball⟩ := ball ι x hx
  have one : (w.elim (1 : ℝ) fun _ => (1 : ℝ)) = 1 := by cases w <;> rfl
  have hy : ∀ i, weighted_norm_adelic_transcendence_setup w (y i) ≤ 1 ∧ weighted_norm_adelic_transcendence_setup w (y' i) ≤ 1 := by
    intro i
    rcases mem_and_inv_mem_implies_reduction_nonzero hR hc i with ⟨h0, k_nonneg_2⟩ | ⟨l, hxl, hul, h_std_basis_case⟩
    · rw [h0, k_nonneg_2]
      cases w <;> simp [weighted_norm_adelic_transcendence_setup]
    · have a := (((hball w 1 u).1 hu l).1 (hxl ▸ hg i))
      have a' := (((hball w 1 u').1 hu' l).1 (hxl ▸ hg i))
      rw [one] at a a'
      exact ⟨hul ▸ a, h_std_basis_case ▸ a'⟩
  rcases w with _ | q
  ·
    have hr : ∀ (v : ι → ℚ), witt_coefficient_filter_condition none 1 x v → ∀ l, |v l / x l| ≤ 1 := fun v ratio_le_sum_cross l =>
      (archimedean_abs_val_le_iff _ 1).1 (by exact_mod_cast ratio_le_sum_cross l)
    have fr_implies_property : ∀ i, |y i| ≤ 1 ∧ |y' i| ≤ 1 := fun i =>
      ⟨(archimedean_abs_val_le_iff _ 1).1 (by exact_mod_cast (hy i).1),
        (archimedean_abs_val_le_iff _ 1).1 (by exact_mod_cast (hy i).2)⟩
    have key : |∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))| ≤ 2 * card κ := by
      calc |∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))|
          ≤ ∑ i, |y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : κ, (2 : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc |y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))|
              ≤ |y' i * (u (I i) / x (I i))| + |y i * (u' (I i) / x (I i))| := abs_sub _ _
            _ = |y' i| * |u (I i) / x (I i)| + |y i| * |u' (I i) / x (I i)| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 + 1 * 1 := by
              gcongr
              exacts [(fr_implies_property i).2, hr u hu _, (fr_implies_property i).1, hr u' hu' _]
            _ = 2 := by norm_num
        _ = 2 * card κ := by simp [mul_comm]
    have := (archimedean_abs_val_le_iff _ (2 * card κ)).2 key
    simpa using this
  ·
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have fr_implies_property : ∀ i, padicNorm q (y i) ≤ 1 ∧ padicNorm q (y' i) ≤ 1 := fun i =>
      ⟨(padic_abs_val_le_iff_padicNorm q _ 1).1 (by exact_mod_cast (hy i).1),
        (padic_abs_val_le_iff_padicNorm q _ 1).1 (by exact_mod_cast (hy i).2)⟩
    have hgq : ∀ i, padicNorm q (g i) ≤ 1 := fun i => (padic_abs_val_le_iff_padicNorm q _ 1).1 (by exact_mod_cast hg i)
    simp only [Option.elim]
    split_ifs with hR'
    ·
      have hl : ∀ v : ι → ℚ, witt_coefficient_filter_condition (some q) 1 x v → ∃ c : ℚ, ∀ l,
          padicNorm q (v l / x l - c * padicValRat q (x l)) ≤ 1 := by
        intro v ratio_le_sum_cross
        obtain ⟨c, -, hc⟩ := ratio_le_sum_cross
        exact ⟨c, fun l => (padicNorm_le_one_iff_padicValRat_nonneg _).2 (hc l)⟩
      obtain ⟨c, hα⟩ := hl u hu
      obtain ⟨c', hα'⟩ := hl u' hu'
      set e : κ → ℤ := fun i => padicValRat q (x (I i)) with he
      set α : κ → ℚ := fun i => u (I i) / x (I i) - c * e i with h_alpha_def
      set α' : κ → ℚ := fun i => u' (I i) / x (I i) - c' * e i with h_alpha_prime_def
      have split : ∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))) =
          ∑ i, (y' i * α i - y i * α' i) + (c * ∑ i, e i * y' i - c' * ∑ i, e i * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_alpha_def, h_alpha_prime_def]
        ring
      have triangular_wave_sq : ∀ (v : ι → ℚ) (b : ℚ), ∑ i, g i * (v (I i) / x (I i)) = 0 →
          (∀ l, padicNorm q (v l / x l - b * padicValRat q (x l)) ≤ 1) →
          padicNorm q (b * ∑ i, e i * g i) ≤ 1 := by
        intro v b ratio_le_sum_cross hb
        have : b * ∑ i, e i * g i = -∑ i, g i * (v (I i) / x (I i) - b * e i) := by
          have h2 : ∑ i, g i * (v (I i) / x (I i) - b * e i) = ∑ i, g i * (v (I i) / x (I i)) -
              b * ∑ i, e i * g i := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h2, ratio_le_sum_cross]; ring
        rw [this, padicNorm.neg]
        refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
        rw [padicNorm.mul]
        simpa using self_le_one_mul (hgq i) (padicNorm.nonneg _) (hb (I i))
      have hT : padicNorm q (∑ i, (y' i * α i - y i * α' i)) ≤ 1 := by
        refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
        refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
        · exact self_le_one_mul (fr_implies_property i).2 (padicNorm.nonneg _) (hα (I i))
        · exact self_le_one_mul (fr_implies_property i).1 (padicNorm.nonneg _) (hα' (I i))
      have hB : padicNorm q (c * ∑ i, e i * y' i - c' * ∑ i, e i * y i) ≤ 1 := by
        rcases hc e (fun i => hR' i) with ⟨h0, k_nonneg_2⟩ | ⟨l, hxl, hul, h_std_basis_case⟩
        · simp [h0, k_nonneg_2]
        · have hxu : ∀ v : ι → ℚ, v l = x l * (v l / x l - c * padicValRat q (x l) +
              c * padicValRat q (x l)) := fun v => by
            rw [sub_add_cancel, mul_div_cancel₀ _ (hx l)]
          have h_val_eq : ∀ v : ι → ℚ, v l = x l * (v l / x l - c' * padicValRat q (x l) +
              c' * padicValRat q (x l)) := fun v => by
            rw [sub_add_cancel, mul_div_cancel₀ _ (hx l)]
          have eq : c * ∑ i, e i * y' i - c' * ∑ i, e i * y i =
              (c * x l) * (u' l / x l - c' * padicValRat q (x l)) -
                (c' * x l) * (u l / x l - c * padicValRat q (x l)) := by
            rw [← hul, ← h_std_basis_case]
            conv_lhs => rw [h_val_eq u', hxu u]
            ring
          have hcx : padicNorm q (c * x l) ≤ 1 := by rw [hxl]; exact triangular_wave_sq u c hk hα
          have h_mul_eq_r : padicNorm q (c' * x l) ≤ 1 := by rw [hxl]; exact triangular_wave_sq u' c' hk' hα'
          rw [eq]
          refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
          · exact self_le_one_mul hcx (padicNorm.nonneg _) (hα' l)
          · exact self_le_one_mul h_mul_eq_r (padicNorm.nonneg _) (hα l)
      have hS : padicNorm q (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤ 1 := by
        rw [split]; exact padicNorm.nonarchimedean.trans (max_le hT hB)
      exact_mod_cast (padic_abs_val_le_iff_padicNorm q _ 1).2 hS
    ·
      have hr : ∀ (v : ι → ℚ), witt_coefficient_filter_condition (some q) 1 x v → ∀ l, padicNorm q (v l / x l) ≤ (q : ℕ) := fun v ratio_le_sum_cross l =>
        (padic_abs_val_le_iff_padicNorm q _ _).1 (by exact_mod_cast ((hball (some q) 1 v).1 ratio_le_sum_cross l).2)
      have hq : (0 : ℚ) ≤ (q : ℕ) := Nat.cast_nonneg _
      have key : padicNorm q (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤ (q : ℕ) := by
        refine padicNorm.sum_le' (fun i _ => ?_) hq
        refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
        · simpa using mul_le_mul (fr_implies_property i).2 (hr u hu (I i)) (padicNorm.nonneg _) zero_le_one
        · simpa using mul_le_mul (fr_implies_property i).1 (hr u' hu' (I i)) (padicNorm.nonneg _) zero_le_one
      have := (padic_abs_val_le_iff_padicNorm q _ _).2 key
      exact_mod_cast this

end bounded_height_framework_2.V.height_bound_roth_theorem
