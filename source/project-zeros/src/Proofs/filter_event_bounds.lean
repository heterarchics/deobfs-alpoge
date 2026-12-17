module

public import Proofs.rational_factorizability

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace growth_class_entropy_decomposition_determinant_3
variable {O : growth_class_entropy_decomposition_determinant_3} {p q : ℝ → ℕ → Prop}

def lift_chain_structure (O : growth_class_entropy_decomposition_determinant_3) (p : ℝ → ℕ → Prop) : Prop :=
  ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → p C n

theorem lift_chain_structure.mono (h : O.lift_chain_structure p) (hpq : ∀ C, 1 ≤ C → ∀ n, p C n → q C n) : O.lift_chain_structure q := by
  obtain ⟨n₀, hn₀, h⟩ := h
  exact ⟨n₀, hn₀, fun C hC n hn => hpq C hC n (h C hC n hn)⟩

theorem lift_chain_structure.and_complexity (h : O.lift_chain_structure p) (h' : O.lift_chain_structure q) : O.lift_chain_structure fun C n => p C n ∧ q C n := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  obtain ⟨k, hk, hfg⟩ := O.max f hf g hg
  exact ⟨k, hk, fun C hC n hn =>
    ⟨h C hC n ((hfg C hC).1.trans hn), h' C hC n ((hfg C hC).2.trans hn)⟩⟩

theorem filter_contains_threshold (O : growth_class_entropy_decomposition_determinant_3) (n₁ : ℝ) : O.lift_chain_structure fun _ n => n₁ ≤ n :=
  ⟨fun _ => n₁, O.const n₁, fun _ _ _ hn => hn⟩

theorem lift_chain_structure.scaling (h : O.lift_chain_structure p) {K : ℝ} (hK : 1 ≤ K) :
    O.lift_chain_structure fun C n => K * C ≤ n ∧ ∀ l : ℕ, n ≤ K * l → p (K * C) l := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, hfg⟩ := O.max f hf _ (O.const 0)
  obtain ⟨k, hk, hgk⟩ := O.lin g hg K hK
  refine ⟨k, hk, fun C hC n hn => ?_⟩
  have hKC : 1 ≤ K * C := by nlinarith
  obtain ⟨h1, h2⟩ := hfg (K * C) hKC
  have h3 := hgk C hC
  have hg0 : 0 ≤ K * g (K * C) := mul_nonneg (by linarith) h2
  refine ⟨by linarith, fun l hl => h _ hKC l (h1.trans ?_)⟩
  exact le_of_mul_le_mul_left (by linarith) (by linarith : (0 : ℝ) < K)

theorem lift_chain_structure.filter_event_scale_K_simple (h : O.lift_chain_structure p) {K : ℝ} (hK : 1 ≤ K) :
    O.lift_chain_structure fun C n => K * C ≤ n ∧ p (K * C) n :=
  (h.scaling hK).mono fun _ _ n hn => ⟨hn.1, hn.2 n (le_mul_of_one_le_left n.cast_nonneg hK)⟩

end growth_class_entropy_decomposition_determinant_3

namespace summation_exp_bounds

theorem exp_sum_bound_summation_exp_bounds {a a' b : ℝ} (h : b + 1 ≤ a) (h' : b + 1 ≤ a') :
    Real.exp (-a) + Real.exp (-a') ≤ Real.exp (-b) := by
  have h1 : Real.exp (-a) ≤ Real.exp (-b - 1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-a') ≤ Real.exp (-b - 1) := Real.exp_le_exp.2 (by linarith)
  have he : Real.exp (-b) = Real.exp (-b - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (-b - 1)]

theorem subadditive_exp_bound (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

theorem pow_bound_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (x * n) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (subadditive_exp_bound x) n

theorem linear_le_exp_summation_exp_bounds_3 {r η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 2 * r / η ^ 2 ≤ n) :
    r * n ≤ Real.exp (η * n) := by
  have h1 : 2 * r ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 hn
  nlinarith [Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg),
    mul_nonneg hη.le n.cast_nonneg, mul_nonneg (sub_nonneg.2 h1) n.cast_nonneg]

theorem exp_double_exp_bound {η C : ℝ} (hη : 0 < η) (hC : 1 ≤ C) {n : ℕ} (hc_le_n : C ≤ n)
    (hn : (9 + 4 / η ^ 2) / η ≤ n) :
    ∃ a : ℕ, (a : ℝ) ≤ Real.exp (2 * (η * n)) ∧
      Real.exp (η * n) * Real.exp (Real.exp (η * n)) ^ 2 / 2 ^ a ≤ Real.exp (-(C * n + 1)) := by
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_eta_nonneg_2 : 0 ≤ η * n := mul_nonneg hη.le quadratic_form_real_part_nonnegativity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (η * n) := ⟨_, rfl⟩
  rw [← hE]
  have fourier_parity : 1 ≤ E := hE ▸ Real.one_le_exp h_eta_nonneg_2
  have hle : η * n ≤ E := hE ▸ subadditive_exp_bound _
  have h_sub_ne_zero : 9 + 4 / η ^ 2 ≤ E := by linarith [(div_le_iff₀ hη).1 hn]
  have hc_le_n : 2 * C * n ≤ 4 / η ^ 2 * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hE ▸ Real.quadratic_le_exp_of_nonneg h_eta_nonneg_2,
      mul_le_mul_of_nonneg_right hc_le_n (by positivity : (0 : ℝ) ≤ n * η ^ 2)]
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + C * n + η * n + 2 * E := ⟨_, rfl⟩
  refine ⟨⌈2 * b⌉₊, ?_, ?_⟩
  · have ha := Nat.ceil_lt_add_one (by nlinarith : 0 ≤ 2 * b)
    rw [show 2 * (η * n) = η * n + η * n by ring, Real.exp_add, ← hE]
    nlinarith
  · have h2 : Real.exp (1 / 2) ≤ 2 :=
      (Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])).trans_eq (Real.exp_log two_pos)
    have exp_nilpotent_intertiner : Real.exp b ≤ 2 ^ ⌈2 * b⌉₊ := by
      calc Real.exp b ≤ Real.exp (⌈2 * b⌉₊ * (1 / 2)) :=
            Real.exp_le_exp.2 (by linarith [Nat.le_ceil (2 * b)])
        _ ≤ 2 ^ ⌈2 * b⌉₊ := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 _
    have : E * Real.exp E ^ 2 = Real.exp (-(C * n + 1)) * Real.exp b := by
      rw [hb, hE, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [div_le_iff₀ (by positivity), this]
    gcongr

end summation_exp_bounds

end entropy_decomposition_determinant
