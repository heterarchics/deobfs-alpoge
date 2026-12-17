module

public import Proofs.polynomial_interpolation_coloring
public import Proofs.convex_approximation_bounds
import Proofs.entropy_insert_bound
import Proofs.multilinear_quadratic_form

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace valuation_class_entropy_decomposition_determinant_2
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem chain_property {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (T m) y)) (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (shift_admissible_point.entropy_lower_bound_subset F T y hS h).trans
    (F.project_x (approximation_data_structure_inner_product_convergence.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩

private theorem submodular_insertion_monotone (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    shift_admissible_point.finset_sum_over_subtype F y (insert q A) - shift_admissible_point.finset_sum_over_subtype F y A ≤ shift_admissible_point.finset_sum_over_subtype F y (insert q S) - shift_admissible_point.finset_sum_over_subtype F y S := by
  have hc : ∀ z : V → Bool, constant_on_finset_indicator A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v boolean_component_weight => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA boolean_component_weight)))
  have h1 := F.valuation_bound_indicator_vs_T (constant_on_finset_indicator (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.project_x (S := constant_on_finset_indicator (A := Bool) (insert q A)) (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, a)) fun z => by
    simp only [constant_on_finset_indicator, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v boolean_component_weight => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem boolean_component_weight)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v boolean_component_weight => (hq u hu).trans (hq v boolean_component_weight).symm) y) h1
  rw [F.val_subset_eq_g_times_log_card, F.val_subset_eq_g_times_log_card] at h2
  have nonvanishing_log_representation : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ nonvanishing_log_representation
  unfold shift_admissible_point.finset_sum_over_subtype
  linarith

theorem f_g_union_intersection_inequality (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, shift_admissible_point.finset_sum_over_subtype F y (B ∪ S) - shift_admissible_point.finset_sum_over_subtype F y S ≤
      shift_admissible_point.finset_sum_over_subtype F y (B ∪ S ∩ T) - shift_admissible_point.finset_sum_over_subtype F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.submodular_insertion_monotone y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold shift_admissible_point.finset_sum_over_subtype at hT
  linarith

theorem f_g_triangle_inequality (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  have hper : 0 ≤ F.d a b + F.d b c + F.d c a :=
    add_nonneg (add_nonneg (F.d_nonneg_cone_color_count ..) (F.d_nonneg_cone_color_count ..)) (F.d_nonneg_cone_color_count ..)
  refine shift_admissible_point.le_of_n_mul_le_n_mul_add (c := F.d a b + F.d b c + F.d c a) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ (F.d a b + F.d b c + F.d c a) * Real.log (2 * k + 1) :=
    shift_admissible_point.graph_times_log_bound F ![a, b, c] k
  have nonvanishing_log_representation : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left nonvanishing_log_representation hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end valuation_class_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
