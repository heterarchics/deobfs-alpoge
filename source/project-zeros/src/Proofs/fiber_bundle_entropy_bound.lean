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
theorem constant_slice_evaluation (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    fiber_marginal_sum T A z =
      if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [fiber_marginal_sum, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr ⟨fun h v a => h (v, a), fun h p => h p.1 p.2⟩ rfl rfl
  · exact fun x _ hx => if_neg fun h => hx (funext fun v => (h (v, a₀)).symm)
  · simp

def composed_evaluation (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ :=
  fiber_marginal_sum T A fun p => x (h p) p.1

theorem composed_evaluation_nonzero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    composed_evaluation h T ≠ 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x₀, ?_⟩
  simpa [composed_evaluation, constant_slice_evaluation T a₀] using hx

theorem entropy_inequality_composition_bound {Q : Type} (F : valuation_class_entropy_decomposition_determinant_3 Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (mk_problem_instance (fiber_marginal_sum T A) (y ∘ h)) ≤ F.val (mk_problem_instance (composed_evaluation h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let σ : P → V → A := fun p v => Classical.epsilon fun a => h (v, a) = p
  have hσ : ∀ v a, h (v, σ (h (v, a)) v) = h (v, a) := fun v a =>
    Classical.epsilon_spec (p := fun a' => h (v, a') = h (v, a)) ⟨a, rfl⟩
  rw [← F.push']
  refine F.lift_to_power (approximation_data_structure_inner_product_convergence.comp_2 (fun p w => if ∀ q, h q = p → w q = w (q.1, σ p q.1) then 1 else 0)
    (fun p w v => w (v, σ p v)) fun z => ?_) y
  simp only [entropy_decomposition_determinant.push, composed_evaluation, Fintype.prod_boole]
  by_cases hA : ∀ p q, h q = p → z p q = z p (q.1, σ p q.1)
  · rw [if_pos hA, one_mul]
    congr 1
    funext q
    exact hA _ q rfl
  · rw [if_neg hA, zero_mul, constant_slice_evaluation T a₀]
    push_neg at hA
    obtain ⟨p, ⟨v, a⟩, rfl, hq⟩ := hA
    refine if_neg fun hc => hq ?_
    have h1 := (hc v a).trans (hc v (σ (h (v, a)) v)).symm
    simp only [hσ] at h1
    exact h1

open Pointwise in
theorem measure_finite_union_additivity {K : B → Set euclidean_plane} (hK : ∀ b, (K b).Finite) (kernel_nonzero_2 : ∀ b, (K b).Nonempty)
    (s : Finset B) :
    mean_width (∑ b ∈ s, K b) = ∑ b ∈ s, mean_width (K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← Set.singleton_zero, singleton_zero_2]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, diameter_add_add (hK b).isBounded
      (sum_induction K (·.Finite) (fun _ _ => Set.Finite.add) Set.finite_zero
        fun b _ => hK b).isBounded (kernel_nonzero_2 b)
      (sum_induction K (·.Nonempty) (fun _ _ => Set.Nonempty.add) Set.zero_nonempty
        fun b _ => kernel_nonzero_2 b), ih]

abbrev fiber_bundle (node : A → B) : Type := ∀ b, {a // node a = b}

theorem surjective_implies_nonempty_fiber_bundle {node : A → B} (hn : Function.Surjective node) :
    Nonempty (fiber_bundle node) :=
  ⟨fun b => ⟨_, (hn b).choose_spec⟩⟩

open Pointwise in
theorem fiber_sum_decomposition_fiber_bundle_entropy_inequality [Fintype A] [Fintype B] [DecidableEq B] {node : A → B}
    (hn : Function.Surjective node)
    (pos : A → euclidean_plane) : eval_subst_valuation (fun a : fiber_bundle node => ∑ b, pos (a b)) = ∑ b, mean_width (node_preimage_positions node pos b) := by
  rw [eq_range, ← measure_finite_union_additivity (K := node_preimage_positions node pos) (fun b => (Set.toFinite _).image pos)
    (fun b => (hn b).elim fun a ha => ⟨pos a, a, ha, rfl⟩) univ]
  congr 1
  ext p
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose f hf hfg using hg
    exact ⟨fun b => ⟨f b, hf b⟩, sum_congr rfl fun b _ => hfg b⟩

theorem flat_entropy_fiber_formula (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A]
    [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node)
    (y : P → euclidean_plane)
    (pos : A → euclidean_plane) (b : B) :
    G.val (mk_problem_instance (of_finset_x (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      mean_width (node_preimage_positions node pos b) * Real.log (Fintype.card M) := by
  obtain ⟨a₀, ha₀⟩ := hn b
  haveI : Nonempty ((({a | node a = b} : Finset A).map .inr : Finset (P ⊕ A))) :=
    ⟨⟨.inr a₀, by simp [ha₀]⟩⟩
  rw [G.subset_uniform_entropy, G.flat_mean_sup_projection_equals_g, eq_range]
  congr 2
  ext p
  simp [node_preimage_positions]

theorem jensen_inequality_entropy (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ)
    (y : ι → V → euclidean_plane)
    (o : ι → euclidean_plane) (monomial_product_foundations : V → euclidean_plane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • monomial_product_foundations v) :
    Fintype.card ι * G.val (mk_problem_instance T monomial_product_foundations) ≤ ∑ i, G.val (mk_problem_instance T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have integrality_result : monomial_product_foundations = ∑ i, (Fintype.card ι : ℝ)⁻¹ • fun v => y i v - o i := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, hm, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul]
  have ht : ∀ i, G.val (mk_problem_instance T fun v => y i v - o i) = G.val (mk_problem_instance T (y i)) := fun i => by
    simpa [sub_eq_add_neg] using G.flat_val_translation_invariant (mk_problem_instance T (y i)) (-o i)
  have h := (G.flat_convex_on_val T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v - o i) (fun _ _ => inv_nonneg.2 hN.le)
    (by simp [hN.ne'])
    fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  rw [← integrality_result] at h
  simp only [ht, ← mul_sum] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' hN] at h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_bundle_entropy_inequality
