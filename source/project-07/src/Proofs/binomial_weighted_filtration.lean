module

public import Proofs.pi_submodule_lattice
public import Proofs.empty_module_18

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def submodule_of_sub (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem mem_iff_eval_at_unit {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ submodule_of_sub A := Iff.rfl
theorem sub_unit_le_implies_mem {A B : M.Sub Unit} (h : A ≤ B) : submodule_of_sub A ≤ submodule_of_sub B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def binomial_matrix_filtration_bounds_and_binomial_weights (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def monomial_weight (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem co_zero_above_length {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem at_zero_equals_sum {e : ℕ} (f : Fin e → M.W) : base_tag_true M.W (ev K e) f () = ∑ i, f i := by simp [mulVec_apply_x, ev]

theorem co_zero_equals_sum {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem triangular_map_entry_formula {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    base_tag_true M.W (monomial_weight K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [mulVec_apply_x, monomial_weight]

private theorem choose_sum_identity {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem co_triangular_shift {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (base_tag_true M.W (monomial_weight K e) f) = co (j + 1) f := by
  simp only [co, triangular_map_entry_formula, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← choose_sum_identity (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem triangular_map_injective {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : base_tag_true M.W (monomial_weight K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (triangular_map_entry_formula f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def poly_degree_bound_structure (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  singletons_iInf (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (singletons_iInf fun j : Fin e => P (l - j)).reindex_T (binomial_matrix_filtration_bounds_and_binomial_weights K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (poly_degree_bound_structure A A' P e l).map (ev K e)

variable {A A' P}
theorem constrained_submodule_membership_filtration_bounds_and_binomial_weights {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (poly_degree_bound_structure A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ submodule_of_sub (A i) ∧ f i ∈ submodule_of_sub (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ submodule_of_sub (P (l - j)) := by
  refine and_congr (pi_sub_mem_iff _ _) ((pi_sub_mem_iff _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [co_zero_above_length hj]; exact zero_mem _

theorem val_membership_iff {e : ℕ} {l : ℤ} {y : M.W} : y ∈ submodule_of_sub (Val A A' P e l) ↔ ∃ f ∈ (poly_degree_bound_structure A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (at_zero_equals_sum f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (at_zero_equals_sum f).trans h⟩⟩

theorem val_leq_P_l (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := val_membership_iff.1 (mem_iff_eval_at_unit.1 hy)
  have := (constrained_submodule_membership_filtration_bounds_and_binomial_weights.1 hf).2 0
  rwa [co_zero_equals_sum, h, Nat.cast_zero, sub_zero] at this

theorem constrained_submodule_trivial {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : poly_degree_bound_structure A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (constrained_submodule_membership_filtration_bounds_and_binomial_weights.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem triangular_map_preserves_constraint {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (poly_degree_bound_structure A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    base_tag_true M.W (monomial_weight K e) f ∈ (poly_degree_bound_structure A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := constrained_submodule_membership_filtration_bounds_and_binomial_weights.1 hf
  refine constrained_submodule_membership_filtration_bounds_and_binomial_weights.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : base_tag_true M.W (monomial_weight K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, triangular_map_entry_formula, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, sub_unit_le_implies_mem (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [triangular_map_entry_formula]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [sub_unit_le_implies_mem (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [co_triangular_shift, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem length_bound_decomposition (e : ℕ) (l : ℤ) :
    log_cubed_bound (poly_degree_bound_structure A A' P (e + 1) l) ≤ log_cubed_bound (Val A A' P (e + 1) l) + log_cubed_bound (poly_degree_bound_structure A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := poly_degree_bound_structure A A' P (e + 1) l ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (ev K (e + 1)) ⊥ with morphism_evaluation_at_points
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (at_zero_equals_sum f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (monomial_weight K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => triangular_map_injective (zero f hf.1) hf.2
  have im : Z.map (monomial_weight K e) ≤ poly_degree_bound_structure A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact triangular_map_preserves_constraint hA hA' hf.1 (zero f hf)
  rw [entropy_map_add_comap (ev K (e + 1)), ← morphism_evaluation_at_points, entropy_map_add_comap (monomial_weight K e) Z, ker, val_bot_eq_zero_matroid_filtration_valuation, add_zero]
  exact add_le_add le_rfl (rank_mono_x im)

theorem weight_bound_for_shifted_sequence {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    log_cubed_bound (poly_degree_bound_structure A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, log_cubed_bound (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [constrained_submodule_trivial h, val_bot_eq_zero_matroid_filtration_valuation]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (length_bound_decomposition hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
