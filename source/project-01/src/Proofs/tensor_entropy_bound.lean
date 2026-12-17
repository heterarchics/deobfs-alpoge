module

public import Proofs.exponentiation_tensor_bounds
public import Proofs.delta_encoding_pushforward

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
open Flat (eval_subst_valuation)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem ex_quantity_exponential_bound (a : flat_instance_indexed_norm_entropy_fiber) : a.ex F G ≤ Real.exp (a.flat_energy F / G) := by
  unfold flat_instance_indexed_norm_entropy_fiber.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem exponential_bound_via_variance {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → grid_pair)
    (hG : 0 < G) {v : ℝ} (ratio_le_sum_cross : eval_subst_valuation y ≤ v) : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (ex_quantity_exponential_bound F _).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem ex_invariant_under_shift_delta_kernel_encoding (a : flat_instance_indexed_norm_entropy_fiber) (c : grid_pair) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [flat_instance_indexed_norm_entropy_fiber.shift_entropy_invariance F a h])).trans (ite_eq_right h).symm

theorem tensor_product_T_decomposition_delta_kernel_encoding (t u : weighted_family A) (z : ∀ v, (computable_pair_computable_function_closure_5_2 s t u).X v) :
    (computable_pair_computable_function_closure_5_2 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [computable_pair_computable_function_closure_5_2, flat_instance_indexed_norm_entropy_fiber.up, growth_estimate, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem tensor_product_weighted_entropy {t u : weighted_family A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (computable_pair_computable_function_closure_5_2 s t u).X v) :
    (computable_pair_computable_function_closure_5_2 s t u).step_integral z = t.kronecker_delta_index + u.kronecker_delta_index - s * Real.log (Fintype.card A) := by
  have : ∑ v, (computable_pair_computable_function_closure_5_2 s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [flat_instance_indexed_norm_entropy_fiber.step_integral, this, zero_add]
  rfl

open Classical in
def germ_weighted_count (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : weighted_family M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  kronecker_delta_index := c

theorem delta_kernel_satisfies_property (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    delta_function_structure (germ_weighted_count M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem tensor_of_delta_kernels_upper_bound {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (computable_pair_computable_function_closure_5_2 s (germ_weighted_count M q c) (germ_weighted_count M q' c')).structure_dominance_transitive_closure
      ((flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M (computable_pair_computable_function_closure_5_2 s (germ_weighted_count M q c) (germ_weighted_count M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, tensor_product_T_decomposition_delta_kernel_encoding]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((delta_kernel_satisfies_property M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (computable_pair_computable_function_closure_5_2 s (germ_weighted_count M q c) (germ_weighted_count M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((delta_kernel_satisfies_property M q c).zero _ _) ((delta_kernel_satisfies_property M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [tensor_product_weighted_entropy (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero, germ_weighted_count])

private theorem pair_in_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : grid_pair) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem exponential_bound_delta_kernel_tensor {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (computable_pair_computable_function_closure_5_2 s (germ_weighted_count M q (-(γ / 2 * Real.log (Fintype.card M)))) (germ_weighted_count M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (tensor_of_delta_kernels_upper_bound q q' _ _) hG).trans ?_
  set P : Fin 4 → grid_pair := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : grid_pair) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (pair_in_segment ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : grid_pair) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (pair_in_segment ha 0)
  have hV : eval_subst_valuation P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, length_trapezoid_tour hα hγ hs.le]
    have h₁ := (sqrt_bound_approximation (x := 0 - 0) hs).2
    have h₂ := (sqrt_bound_approximation (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up]
  refine (mul_le_mul_of_nonneg_left (exponential_bound_via_variance F M _ hG ((convex_hull_monotone_indexed_norm_entropy_fiber_2 _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [computable_pair_computable_function_closure_5_2, growth_estimate, flat_instance_indexed_norm_entropy_fiber.up, germ_weighted_count]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [computable_pair_computable_function_closure_5_2, growth_estimate, flat_instance_indexed_norm_entropy_fiber.up, germ_weighted_count]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def constant_kernel_construction (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → grid_pair) (c : ℝ) : weighted_family Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  kronecker_delta_index := c

private theorem variance_bound_pi_times_radius {V : Type} [Fintype V] (y : V → grid_pair) (c : grid_pair) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    eval_subst_valuation (fun v => y v + c) ≤ Real.pi * R := by
  have := length_perturbation_bound y (fun _ => 0) hR fun v => by simpa using h v
  rwa [length_constant_map_zero, zero_add, ← length_translation_invariant y c] at this

theorem constant_kernel_d_norm_bound {M Q : Type} [Fintype M] [Fintype Q] {q : Q → grid_pair} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(constant_kernel_construction M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem exponential_bound_constant_kernel_tensor {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → grid_pair} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (computable_pair_computable_function_closure_5_2 s (constant_kernel_construction M q c) (constant_kernel_construction M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (computable_pair_computable_function_closure_5_2 s (constant_kernel_construction M q c) (constant_kernel_construction M q c)).structure_dominance_transitive_closure
      (((flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M fun l => (constant_kernel_construction M q c).d l + !₂[0, s]).mul
        (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M fun l => (constant_kernel_construction M q c).d l + 0)).up (2 * c)) := by
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, tensor_product_T_decomposition_delta_kernel_encoding, Fintype.sum_unique]
      rfl
    · rw [tensor_product_weighted_entropy (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [flat_instance_indexed_norm_entropy_fiber.step_integral, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero, flat_instance_indexed_norm_entropy_fiber.mul, constant_kernel_construction, two_mul]
  refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F h hG).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy]
  have h₁ := fun c' => exponential_bound_via_variance F M _ hG (variance_bound_pi_times_radius _ c' hR (constant_kernel_d_norm_bound (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem ex_invariant_under_equiv (e : B ≃ A) (t u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 s (t.reindex_T e) (u.reindex_T e)).ex F G = (computable_pair_computable_function_closure_5_2 s t u).ex F G := by
  rw [← unit_reduces_to, ← unit_reduces_to, invariant_under_relabeling F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem telescope_product_cons_mul {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, weighted_family (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, delta_function_structure (e i) (ψ i)) :
    (weighted_family.Sub_prod e).structure_dominance_transitive_closure (((e 0).mul (weighted_family.Sub_prod fun i : Fin q => e i.succ)).reindex_T (Fin.consEquiv M).symm) := by
  refine delta_dominates (delta_function_structure.Sub_prod h) (((h 0).mul (delta_function_structure.Sub_prod fun i : Fin q => h i.succ)).reindex_T _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).kronecker_delta_index).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem ext_measure_product_inequality (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, weighted_family (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, delta_function_structure (t i) (ψ i)) (hu : ∀ i, delta_function_structure (u i) (ψ' i)) :
    (computable_pair_computable_function_closure_5_2 s (weighted_family.Sub_prod t) (weighted_family.Sub_prod u)).ex F G ≤ ∏ i, (computable_pair_computable_function_closure_5_2 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, weighted_family (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, delta_function_structure (e i) (ψ i)) →
        (weighted_family.Sub_prod e).structure_dominance_transitive_closure (weighted_family.delta_family _) := fun h =>
      delta_dominates (delta_function_structure.Sub_prod h) (delta_function_structure.delta_family _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [weighted_family.Sub_prod, weighted_family.delta_family])
    refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [ex_of_scaled_pair_eq_one F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 (telescope_product_cons_mul ht) (telescope_product_cons_mul hu)) hG).trans ?_
    rw [ex_invariant_under_equiv, ex_multiplicative_in_product, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
