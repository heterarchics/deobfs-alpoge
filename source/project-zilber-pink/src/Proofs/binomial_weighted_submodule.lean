module
public import Proofs.pi_map_submodule_rank
public import Proofs.empty_module_7

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def submodule_of_sub (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem submodule_unit_apply {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ submodule_of_sub A := Iff.rfl
theorem sub_le_implies_sub_le {A B : M.Sub Unit} (h : A ≤ B) : submodule_of_sub A ≤ submodule_of_sub B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def epsilon_difference_divisibility (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def dvd_map (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem co_zero_above_length {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem cumulative_sum_zero_index {e : ℕ} (f : Fin e → M.W) : multiplicative_action_instance M.W (ev K e) f () = ∑ i, f i := by
  simp [mulVec_apply_x, ev]

theorem co_zero_equals_sum {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem cumulative_sum_formula {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    multiplicative_action_instance M.W (dvd_map K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [mulVec_apply_x, dvd_map]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem binomial_hockey_stick_sum {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem co_shift_cumulative_sum {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (multiplicative_action_instance M.W (dvd_map K e) f) = co (j + 1) f := by
  simp only [co, cumulative_sum_formula, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← binomial_hockey_stick_sum (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem cumulative_sum_injective {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : multiplicative_action_instance M.W (dvd_map K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [cumulative_sum_formula] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def poly_degree_bound_structure (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  singletons_iInf (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (singletons_iInf fun j : Fin e => P (l - j)).preimage_2 (epsilon_difference_divisibility K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (poly_degree_bound_structure A A' P e l).map (ev K e)

variable {A A' P}
theorem mem_characterization_filtration_bounds_and_binomial_weights {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (poly_degree_bound_structure A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ submodule_of_sub (A i) ∧ f i ∈ submodule_of_sub (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ submodule_of_sub (P (l - j)) := by
  change f ∈ (singletons_iInf _).1 ∧ multiplicative_action_instance M.W (epsilon_difference_divisibility K e) f ∈ (singletons_iInf _).1 ↔ _
  rw [pi_mem_iff_forall, pi_mem_iff_forall]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [co_zero_above_length (not_lt.1 hj)]
    exact zero_mem _

theorem mem_val_iff_exists_sum {e : ℕ} {l : ℤ} {y : M.W} : y ∈ submodule_of_sub (Val A A' P e l) ↔ ∃ f ∈ (poly_degree_bound_structure A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (cumulative_sum_zero_index f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => cumulative_sum_zero_index f⟩

theorem val_le_P (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (mem_characterization_filtration_bounds_and_binomial_weights.1 hf).2 0
  rw [co_zero_equals_sum, Nat.cast_zero, sub_zero] at this
  rw [submodule_unit_apply, cumulative_sum_zero_index]
  exact this

theorem trivial_under_disjointness {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : poly_degree_bound_structure A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_characterization_filtration_bounds_and_binomial_weights.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem cumsum_preserves {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (poly_degree_bound_structure A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    multiplicative_action_instance M.W (dvd_map K e) f ∈ (poly_degree_bound_structure A A' P e (l - 1)).1 := by
  have hf' := mem_characterization_filtration_bounds_and_binomial_weights.1 hf
  refine mem_characterization_filtration_bounds_and_binomial_weights.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : multiplicative_action_instance M.W (dvd_map K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [cumulative_sum_formula, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact sub_le_implies_sub_le (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [cumulative_sum_formula]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact sub_le_implies_sub_le (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [co_shift_cumulative_sum, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem weight_bound_succ_step (e : ℕ) (l : ℤ) :
    theta_log_map (poly_degree_bound_structure A A' P (e + 1) l) ≤ theta_log_map (Val A A' P (e + 1) l) + theta_log_map (poly_degree_bound_structure A A' P e (l - 1)) := by
  set S := poly_degree_bound_structure A A' P (e + 1) l
  set Z := S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (cumulative_sum_zero_index f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have one_point_weighted_sum_probabilistic_independence_bounds : Z ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (dvd_map K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (cumulative_sum_injective (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [rank_map_decomposition (ev K (e + 1)) S, rank_map_decomposition (dvd_map K e) Z, one_point_weighted_sum_probabilistic_independence_bounds, rank_bot_zero, add_zero]
  refine add_le_add le_rfl (rank_monotone_in_naturals ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact cumsum_preserves hA hA' hf.1 (h0 f hf)

theorem weight_bound_iterated {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    theta_log_map (poly_degree_bound_structure A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, theta_log_map (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, trivial_under_disjointness h, rank_bot_zero]
  | succ t ih =>
    have key : theta_log_map (poly_degree_bound_structure A A' P (e + (t + 1)) l) ≤ theta_log_map (Val A A' P (e + (t + 1)) l) + theta_log_map (poly_degree_bound_structure A A' P (e + t) (l - 1)) :=
      weight_bound_succ_step hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, theta_log_map (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        theta_log_map (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
