import Proofs.recursive_bound_estimates
import Proofs.submodule_power_bounds_2
import Proofs.witt_vector_valuation_rename

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open scoped NNReal BigOperators
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (computable_with_exp_bound K dep)}
theorem weight_bounded_monotone (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem weight_submultiplicative_recursive_bound_estimates : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_valuation_set_graded_ideal_witt_constructions_2 h h'

theorem weight_power_bound_recursive_bound_estimates (h : S ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (b : ℕ) : S ^ b ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans weight_submultiplicative_recursive_bound_estimates

theorem weight_power_bound_variant (h : S ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (b : ℕ) : S ^ b ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_3 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_valuation_set_graded_ideal_witt_constructions_3 h h')

theorem weight_combined_power_bound (e f : ℕ) : (S * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) ^ e * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ^ f ≤
    S ^ e * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (weight_power_bound_recursive_bound_estimates le_rfl e) (weight_power_bound_recursive_bound_estimates le_rfl f)).trans weight_submultiplicative_recursive_bound_estimates)

theorem weight_triple_bound {E b c : ℕ} (h : S ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) (h' : S' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y)
    (h'' : S'' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y)
    (z₁ : S ^ E * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (computable_with_exp_bound K dep)}, T ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y →
      T * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans weight_submultiplicative_recursive_bound_estimates
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (join_pow_bound (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((weight_combined_power_bound _ _).trans z₃))
  refine (mul_le_mul' (join_pow_bound (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((weight_combined_power_bound _ _).trans z₁) ((weight_combined_power_bound _ _).trans z₂)

end Degree
section section_start_3
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n}
theorem null_succ_decomposition_recursive_bound_estimates (j : ℕ) :
    bounded_height_framework.null p _ n k r τ γ U (j + 1) = bounded_height_framework.null p _ n k r τ γ U j ⊔
    submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U j :=
  rfl

theorem upper_bound_recursive_bound_estimates (j : ℕ) : submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U j ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem null_upper_bound_recursive_bound_estimates (j : ℕ) : bounded_height_framework.null p _ n k r τ γ U j ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (null_succ_decomposition_recursive_bound_estimates j).le.trans (sup_le ih (upper_bound_recursive_bound_estimates j))

theorem inductive_submodule_bound_recursive_bound_estimates (m : ℕ → ℕ)
    {Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U j ^ m j *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    bounded_height_framework.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ_decomposition_recursive_bound_estimates]
    refine (mul_le_mul' (join_pow_bound (null_upper_bound_recursive_bound_estimates i) (upper_bound_recursive_bound_estimates i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ^ e *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 z ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (weight_power_bound_recursive_bound_estimates le_rfl e) le_rfl).trans weight_submultiplicative_recursive_bound_estimates
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (weight_bounded_monotone (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (weight_bounded_monotone ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end section_start_3
section evaluation_continuity_factorization
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def mapped_submodule_recursive_bound_estimates (w : boolean_formula (bounded_height_framework.move_type L V)) : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) :=
  (bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y w).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype

variable {p dep N y}
theorem mapped_submodule_membership {w : boolean_formula (bounded_height_framework.move_type L V)} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep} : Q ∈
    mapped_submodule_recursive_bound_estimates p dep N y w ↔
    ∃ h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N, (⟨Q, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈
        bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem mapped_submodule_inf_sup_recursive_bound_estimates (w w' : boolean_formula (bounded_height_framework.move_type L V)) : mapped_submodule_recursive_bound_estimates p dep N y (w ⊓ w') =
    mapped_submodule_recursive_bound_estimates p dep N y w ⊔ mapped_submodule_recursive_bound_estimates p dep N y w' :=
  Submodule.map_sup _ _ _

theorem mapped_submodule_list_join {w : boolean_formula (bounded_height_framework.move_type L V)} {l : List (boolean_formula (bounded_height_framework.move_type L V))}
    {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep}
    (h : Q ∈ mapped_submodule_recursive_bound_estimates p dep N y w) (hl : ∀ x ∈ l, Q ∈ mapped_submodule_recursive_bound_estimates p dep N y x) : Q ∈
        mapped_submodule_recursive_bound_estimates p dep N y (.supList w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := mapped_submodule_membership.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := mapped_submodule_membership.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mapped_submodule_membership.2 ⟨h₁, h₂, h₃⟩

end evaluation_continuity_factorization
end multivariate_polynomial_homogeneous.tower_double_exp_bound
