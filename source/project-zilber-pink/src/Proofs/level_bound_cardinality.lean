import Proofs.iterated_power_tower
import Proofs.polynomial_growth_closure
set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
variable {i j k R a : ℕ} {α β : Type}
theorem le_ninety_nine_bound_approximation_growth_bounds (hR : growth_param_conditions R) (h : Le 99 (E 0 R) a) : a ≤ iterated_power_tower_bounded_height_finiteness 99 R := h hR
namespace Le
theorem mu_applied_to_base (h : a ≤ R) : Le j (E k R) a := le_of_le_R (le_R_implies_le_E k h)
theorem le_transitive_in_level (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := le_of_le_R (up h hik)
theorem le_fin_card {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.Le_antitone (by convert (Fintype.card_fin a).le)
theorem le_sum_card_x [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').Le_antitone (by convert Fintype.card_sum.le)
theorem le_prod_card [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').Le_antitone (by convert (Fintype.card_prod α β).le)
theorem le_option_card [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) rational_num_bound).Le_antitone (by convert Fintype.card_option.le)
theorem le_subtype_card [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.Le_antitone (Fintype.card_subtype_le p)
theorem le_fun_card [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).Le_antitone (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem le_power_sum_bound {b b' c y B : ℕ} {x A : ℝ} (hb : growth_param_conditions b') (h1 : b ≤ b') (h2 : c ≤ b') (mem_A_zero_iff : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ mem_A_zero_iff (Nat.le_ceil A) c
  have hR : growth_param_conditions (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := le_one_of_le_enum hR ((Le.le_of_le_R (h1.trans (Nat.le_add_right _ _))).add
    ((Le.le_of_le_R (Nat.le_add_left _ _)).pow (Le.le_of_le_R (h2.trans (Nat.le_add_right _ _)))))
  refine approximate_function hR ((Le.le_of_le_R ?_).add (Le.le_of_le_R (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← E_add_cancel]
  exact hB.trans (E_monotone j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end approximation_growth_bounds

namespace theta_series_lie_algebra
def polynomial_growth_bounds_5 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace polynomial_growth_bounds_5
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem bound_witness (h : polynomial_growth_bounds_5 c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : polynomial_growth_bounds_5 a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem one_2 : polynomial_growth_bounds_5 1 fun _ => 1 := by simpa using const 1
theorem iterate_R_ge_two : polynomial_growth_bounds_5 2 fun _ => 2 := by simpa using const 2
theorem identity_is_polynomial_growth : polynomial_growth_bounds_5 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : polynomial_growth_bounds_5 c f) (h' : polynomial_growth_bounds_5 c' f') : polynomial_growth_bounds_5 (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : polynomial_growth_bounds_5 c f) (h' : polynomial_growth_bounds_5 c' f') : polynomial_growth_bounds_5 (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : polynomial_growth_bounds_5 c f) (n : ℕ) : polynomial_growth_bounds_5 (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end polynomial_growth_bounds_5
def poly_bound (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace poly_bound
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem bound_witness (x : poly_bound a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : poly_bound k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem identity_is_polynomial_growth : poly_bound 1 fun W => W := fun _ _ => by simp
theorem mul (x : poly_bound a f) (y : poly_bound b h) : poly_bound (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : poly_bound a f) (y : poly_bound b h) : poly_bound (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : poly_bound a f) (k : ℕ) : poly_bound (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end poly_bound
def shifted_polynomial_growth (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace shifted_polynomial_growth
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem bound_witness (x : shifted_polynomial_growth a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : shifted_polynomial_growth a f) (y : a ≤ b) : shifted_polynomial_growth b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : shifted_polynomial_growth c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem identity_is_polynomial_growth : shifted_polynomial_growth 1 fun N => N := fun N => by simp
theorem mul (x : shifted_polynomial_growth a f) (y : shifted_polynomial_growth b h) : shifted_polynomial_growth (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : shifted_polynomial_growth a f) (y : shifted_polynomial_growth b h) : shifted_polynomial_growth (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : shifted_polynomial_growth a f) (k : ℕ) : shifted_polynomial_growth (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : shifted_polynomial_growth a f) (y : shifted_polynomial_growth b h) : shifted_polynomial_growth ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem extract_witness_from_existential_bounded_field_degree_framework (κ : Type) [Fintype κ] : shifted_polynomial_growth ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (pade_approximation_main.extract_witness_from_existential_bounded_field_degree_framework κ) :=
  (const _).mul ((identity_is_polynomial_growth.add (const 1)).pow _)
theorem bound_composed (κ : Type) [Fintype κ] : shifted_polynomial_growth ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (pade_approximation_main.bound_composed κ) := (extract_witness_from_existential_bounded_field_degree_framework κ).comp ((const _).mul (identity_is_polynomial_growth.mul identity_is_polynomial_growth))
end shifted_polynomial_growth
end theta_series_lie_algebra
