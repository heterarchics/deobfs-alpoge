module

public import Proofs.tensor_complexity_fisher_info
public import Proofs.submodular_entropy_bound

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_bundle_entropy_inequality
open Flat (eval_subst_valuation)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem weighted_sum_constant_fiber (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    fiber_marginal_sum T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [fiber_marginal_sum, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def lifted_weighted_sum (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := fiber_marginal_sum T A fun p => x (h p) p.1

theorem lifted_weighted_sum_nonzero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : lifted_weighted_sum h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [lifted_weighted_sum, weighted_sum_constant_fiber T (Classical.arbitrary A)] using hx

theorem valuation_inequality_lifted {Q : Type} (F : valuation_class_entropy_decomposition_determinant_2 Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) (y ∘ h)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (lifted_weighted_sum h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.project_x (approximation_data_structure_inner_product_convergence.sub_2 (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (fiber_marginal_sum T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, weighted_sum_constant_fiber T a₀]
    refine ite_eq_right fun cubic_diophantine_bound_for_helper_fn => hz fun p v a ha => ?_
    have h1 := cubic_diophantine_bound_for_helper_fn v a
    have h2 := cubic_diophantine_bound_for_helper_fn v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem measure_sum_over_finite_family {K : B → Set euclidean_plane} (hK : ∀ b, (K b).Finite) (kernel_nonzero_3 : ∀ b, (K b).Nonempty) (s : Finset B) :
    mean_width (∑ b ∈ s, K b) = ∑ b ∈ s, mean_width (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, kernel_nonzero_3 b⟩
  induction s using Finset.induction_on with
  | empty => exact diameter_singleton_zero 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, diameter_minkowski_sum (hK b).isBounded (hsum s).1.isBounded (kernel_nonzero_3 b) (hsum s).2, ih]

abbrev fiber_bundle (node : A → B) : Type := ∀ b, {a // node a = b}

theorem fiber_bundle_nonempty_of_surjective {node : A → B} (hn : Function.Surjective node) : Nonempty (fiber_bundle node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem surjective_node_sum_swap [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → euclidean_plane) : eval_subst_valuation (fun a : fiber_bundle node => ∑ b, pos (a b)) = ∑ b, mean_width (node_preimage_positions node pos b) := by
  rw [schmidt_bound_equals_mean_width_of_range, ← measure_sum_over_finite_family (K := node_preimage_positions node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg mean_width (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem flat_val_fiber_log_card (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → euclidean_plane)
    (pos : A → euclidean_plane) (b : B) :
    G.val (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      mean_width (node_preimage_positions node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.val_subset_eq_g_times_log_card, G.f_g_eq, schmidt_bound_equals_mean_width_of_range]
  congr 2
  ext p
  simp [node_preimage_positions]

theorem flat_val_jensen_inequality (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → euclidean_plane)
    (o : ι → euclidean_plane) (monomial_product_foundations : V → euclidean_plane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • monomial_product_foundations v) :
    Fintype.card ι * G.val (mk_valuation_data_entropy_decomposition_determinant T monomial_product_foundations) ≤ ∑ i, G.val (mk_valuation_data_entropy_decomposition_determinant T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.flat_convex_on_from_linear_map T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have h_sieve_weight : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = monomial_product_foundations := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have pred_trace : ∀ i, G.val (mk_valuation_data_entropy_decomposition_determinant T fun v => y i v + -o i) = G.val (mk_valuation_data_entropy_decomposition_determinant T (y i)) := fun i =>
    G.flat_val_invariant_under_constant_shift (mk_valuation_data_entropy_decomposition_determinant T (y i)) _
  simp only [h_sieve_weight, pred_trace, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_bundle_entropy_inequality
