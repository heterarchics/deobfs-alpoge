module

public import Proofs.coloring_entropy_bound
public import Proofs.entropy_valuation_convexity
import Proofs.weighted_sum_permutation
import Proofs.quadratic_form_identity
import Proofs.lagrange_basis_interpolation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace valuation_class_entropy_decomposition_determinant_3
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P)

theorem Z_F_property {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mk_problem_instance (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mk_problem_instance (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (filtration_data_field_galois_approximation.valuation_bound_over_finset F T y hS h).trans (F.mono _ _ y
    (approximation_data_structure_inner_product_convergence.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [filtration_data_field_galois_approximation.power_two_thousand_bound]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [filtration_data_field_galois_approximation.constant_second_component_simplification hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem increment_monotone_submodular (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    filtration_data_field_galois_approximation.finset_sum_over_subtype F y (insert q A) - filtration_data_field_galois_approximation.finset_sum_over_subtype F y A ≤
      filtration_data_field_galois_approximation.finset_sum_over_subtype F y (insert q S) - filtration_data_field_galois_approximation.finset_sum_over_subtype F y S := by
  have h1 := F.coloring_entropy_bound_general (M := Bool) (of_finset_x (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v boolean_component_weight => by
      unfold of_finset_x at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA boolean_component_weight)
      · exact absurd rfl hx) q
  have h2 : F.val (mk_problem_instance (of_finset_x (A := Bool) (insert q A)) y) ≤ F.val (mk_problem_instance (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then of_finset_x (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (approximation_data_structure_inner_product_convergence.sub' (fun _ b => (b, b)) fun x => ?_) (basis_element_nonzero_entropy_decomposition_determinant _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [of_finset_x]
    split_ifs <;> first | rfl | grind
  rw [F.subset_uniform_entropy] at h2
  have h3 := h2.trans h1
  rw [F.subset_uniform_entropy] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold filtration_data_field_galois_approximation.finset_sum_over_subtype
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem g_submodular_inequality (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, filtration_data_field_galois_approximation.finset_sum_over_subtype F y (B ∪ S) - filtration_data_field_galois_approximation.finset_sum_over_subtype F y S ≤
      filtration_data_field_galois_approximation.finset_sum_over_subtype F y (B ∪ (S ∩ T)) - filtration_data_field_galois_approximation.finset_sum_over_subtype F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.increment_monotone_submodular y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold filtration_data_field_galois_approximation.finset_sum_over_subtype at this
  linarith

theorem g_triangle_inequality (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine lagrange_interp_polynomials.linear_inequality_cancel_lagrange_interp_polynomials (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := filtration_data_field_galois_approximation.triangle_inequality_log_bound F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.d_is_nonneg a b) (F.d_is_nonneg b c)) (F.d_is_nonneg c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end valuation_class_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
