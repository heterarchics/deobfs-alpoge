import Proofs.fast_growing_bounds_algebraic
import Proofs.ackermann_growth_bounds_2

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.N
variable {F : ℕ → ℕ} {α : Type} [has_real_valuation_class α] {c : α} {j R a : ℕ} {x : ℝ}
theorem ackermann_bound_by_function (g : fast_growing_structure F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem scaled_matrix (g : fast_growing_structure F) : Sc F := ⟨g.mono, fun b => (tower_one_lower_bound b).trans (ackermann_bound_by_function g b)⟩
theorem e6_weight_finset (g : fast_growing_structure F) : ackermann_dominating_class F := ⟨ackermann_bound_by_function g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : bounded_by_iterated F 99 R c] : seminorm_structure (iterate_99 F) R c := ⟨h.le⟩
instance [Sc F] : Sc (iterate_99 F) := inferInstanceAs (Sc (iterate_le_g_r F (98 + 1)))
theorem operator_increases_value [Sc F] (R : ℕ) : F R ≤ iterate_99 F R := bound_A_monotone 98 _
instance [Sc F] [s : ackermann_dominating_class F] : ackermann_dominating_class (iterate_99 F) := ⟨fun b => (s.le b).trans (operator_increases_value b)⟩
theorem g_implies_g_iterated (g : fast_growing_structure F) : fast_growing_structure (iterate_99 F) := have := scaled_matrix g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (operator_increases_value R)⟩
theorem g_implies_g (g : fast_growing_structure F) : fast_growing_structure (one_le_pow_2 F) := by
  have s := scaled_matrix g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (bound_A_monotone (F := F) 1) h
  exact ⟨fun a b h => (tower_index_monotone _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem A_compose_function_bound (a : ℕ) [h : seminorm_structure (iterate_99 F) R a] : a ≤ iterate_99 F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def abs_le_iterated_F (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.of_exists_and_bound [h : bounded_by_iterated F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem abs_le_iterated_F.of_exists_and_bound [h : bounded_by_iterated F j R x] : abs_le_iterated_F F j R x := h.le
theorem Le.trace_JAJA (h : Le F j R a) : seminorm_structure (iterate_le_g_r F j) R a := bounded_by_G_intro h
theorem abs_le_iterated_F.trace_JAJA (h : abs_le_iterated_F F j R x) : seminorm_structure (iterate_le_g_r F j) R x := ⟨h⟩
theorem term_mabcwn (R : ℕ) : growth_param_conditions (R + 65536) := le_add_self

end fast_growing_bounds_algebraic.N
