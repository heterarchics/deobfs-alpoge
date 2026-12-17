import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace bounded_height_framework_2.witt_vector_valuation_filtration

def aux_expr_T_g (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def aux_expr_T_g_n (T g n : ℕ) : ℕ := g * (g + aux_expr_T_g T g * (n * g + g + 1) + 1)

def aux_expr_T_g_n_len (T g n len : ℕ) : ℕ :=
  ((g + n + g + aux_expr_T_g T g + 2) * (aux_expr_T_g_n T g n + 2) ^ len) ^ 10

def aux_expr_T_g_n_len_full (T g n len : ℕ) : ℕ := aux_expr_T_g_n_len T g n len ^ 3 + aux_expr_T_g T g + 2 * g + 4

theorem bound_aux_expr_g_n_pow_le_full (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    aux_expr_T_g_n T g n * (aux_expr_T_g_n T g n + 2) ^ a ≤ aux_expr_T_g_n_len_full T g n len := by
  unfold aux_expr_T_g_n_len_full aux_expr_T_g_n_len
  set H := aux_expr_T_g_n T g n
  set K := g + n + g + aux_expr_T_g T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem aux_expr_plus_one_le_full (T g n len : ℕ) :
    aux_expr_T_g_n_len T g n len + 1 ≤ aux_expr_T_g_n_len_full T g n len := by
  unfold aux_expr_T_g_n_len_full
  have h : aux_expr_T_g_n_len T g n len ≤ aux_expr_T_g_n_len T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end bounded_height_framework_2.witt_vector_valuation_filtration
