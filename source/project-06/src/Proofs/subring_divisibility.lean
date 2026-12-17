module

public import Proofs.dependent_sum_choice

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
  {R : Subring ℚ}

def exists_kernel_representing_S (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = tensor_contraction A T

theorem integral_iff_top_divisible {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : approximation_data_structure_inner_product_convergence S T ↔ exists_kernel_representing_S ⊤ S T :=
  ⟨fun ⟨A, hA⟩ => ⟨A, fun _ _ _ => Subring.mem_top _, funext hA⟩, fun ⟨A, _, hA⟩ => ⟨A, congrFun hA⟩⟩

theorem zero_iff_bot_divisible {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : integer_representable S T ↔ exists_kernel_representing_S ⊥ S T := by
  refine ⟨fun ⟨A, hA⟩ => ⟨_, fun _ _ _ => intCast_mem _ _, funext hA⟩, fun ⟨A, morphism_evaluation_at_points, hA⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (morphism_evaluation_at_points v x y)
  exact ⟨B, fun x => by simp only [hB, hA]⟩

theorem integral_iff_bot_values {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) := by
  simp only [Integral, Subring.mem_bot, eq_comm]

theorem ite_mem_subring_entropy_decomposition_determinant_2 {p : Prop} [Decidable p] {a b : ℚ} (ha : a ∈ R) (hb : b ∈ R) : (if p then a else b) ∈ R := by
  split_ifs <;> assumption

namespace exists_kernel_representing_S

variable [∀ v, Fintype (X v)]

protected theorem trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : exists_kernel_representing_S R S T)
    (h' : exists_kernel_representing_S R T U) : exists_kernel_representing_S R S U := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z), contraction_composition A B U⟩

protected theorem sub_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (ha : ∀ v x, a v x ∈ R)
    (g : ∀ v, X v → Y v) (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : exists_kernel_representing_S R S T := by
  classical
  exact ⟨_, fun v x y => ite_mem_subring_entropy_decomposition_determinant_2 (ha v x) (zero_mem R), funext fun x => (h x).trans (contraction_delta_kernel a g T x).symm⟩

theorem sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : exists_kernel_representing_S R S T :=
  exists_kernel_representing_S.sub_2 (fun _ _ => 1) (fun _ _ => one_mem R) g fun x => by rw [h, prod_const_one, one_mul]

theorem e_inv_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : exists_kernel_representing_S R S T := by
  obtain ⟨A, hA, hS⟩ : exists_kernel_representing_S R S S := sub' (fun _ x => x) fun _ => rfl
  refine ⟨fun v x y => A v x (e v y), fun v x y => hA v x _, ?_⟩
  rw [← funext h, ← contraction_embedding A e he h0, ← hS]

protected theorem add_params {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : exists_kernel_representing_S R S T) (h' : exists_kernel_representing_S R S' T') :
    exists_kernel_representing_S R (add_params S S') (add_params T T') := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2), contraction_tensor_product A B T T'⟩

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, exists_kernel_representing_S R (S i) (T i)) :
    exists_kernel_representing_S R (indexed_mul S) (indexed_mul T) := by
  choose A hA hS using h
  refine ⟨fun v x y => ∏ i, A i v (x i) (y i), fun v x y => prod_mem fun i _ => hA i v (x i) (y i), ?_⟩
  rw [← contraction_product_decomposition, ← funext hS]

protected theorem push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : exists_kernel_representing_S R S T)
    (f : V → V') : exists_kernel_representing_S R (push f S) (push f T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := h
  by_cases hT : T = 0
  · subst hT
    refine ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, ?_⟩
    rw [contraction_zero]
    exact (contraction_zero (X := fun _ : V' => ∀ v, X v) (Y := fun _ : V' => ∀ v, Y v) _).symm
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hT
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => ite_mem_subring_entropy_decomposition_determinant_2 (hA _ _ _) (ite_mem_subring_entropy_decomposition_determinant_2 (one_mem R) (zero_mem R)),
    funext fun x => ?_⟩
  rw [contraction_sparse_support _ _ x (fun (y : ∀ v, Y v) v' v => if f v = v' then y v else y₀ v)]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    congr 1
    · refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [hv'.symm]]
      simp
    · simp [push]
  · intro y y' hy
    funext v
    simpa using congrFun (congrFun hy (f v)) v
  · intro z hz _
    refine ⟨fun v => z (f v) v, funext fun v' => funext fun v => ?_⟩
    have boolean_component_weight := prod_ne_zero_iff.1 (hz v') v (mem_univ v)
    by_cases hf : f v = v'
    · simp [hf]
    · simp only [hf, ite_false, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at boolean_component_weight ⊢
      exact boolean_component_weight.symm

theorem mem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : exists_kernel_representing_S R S T) (hT : ∀ y, T y ∈ R) (x) : S x ∈ R := by
  obtain ⟨A, hA, rfl⟩ := h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA v _ _) (hT y)

theorem divisible_sum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, exists_kernel_representing_S R (S i) (T i)) :
    exists_kernel_representing_S R (∑ i, S i) (singletons_iInf T) := by
  choose A hA hS using h
  refine ⟨fun v x z => A z.1 v x z.2, fun v x z => hA _ _ _ _, ?_⟩
  rw [dependent_choice_sum_decomposition]
  exact sum_congr rfl fun i _ => hS i

theorem const_sub_pow_eq [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] (T : (∀ v, Y v) → ℚ) :
    exists_kernel_representing_S R (singletons_iInf (X := fun _ : ι => Y) fun _ => T) (entropy_decomposition_determinant.add_params (constant_on_finset_indicator (A := ι) univ) T) := by
  refine sub' (fun _ z => (z.1, z.2)) fun z => ?_
  by_cases hz : ∀ u v, (z u).1 = (z v).1
  · obtain ⟨o⟩ := ‹Nonempty V›
    have : z = fun v => ⟨(z o).1, (z v).2⟩ := funext fun v => by rw [hz o v]
    rw [this, dependent_choice_constant_section_eval]
    simp [add_params, constant_on_finset_indicator]
  · have h0 : singletons_iInf (X := fun _ : ι => Y) (fun _ => T) z = 0 := by
      by_contra kernel_nonzero
      obtain ⟨i, x, rfl⟩ := dependent_choice_nonzero_implies_constant_section kernel_nonzero
      exact hz fun _ _ => rfl
    simp [h0, add_params, constant_on_finset_indicator, hz]

protected theorem eval_finset_sum_valuation_height_bounds_5 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, exists_kernel_representing_S R (S i) T) : exists_kernel_representing_S R (∑ i, S i) (entropy_decomposition_determinant.add_params (constant_on_finset_indicator (A := ι) univ) T) :=
  (divisible_sum (W := fun _ : ι => Y) h).trans (const_sub_pow_eq T)

theorem weighted_sum_eq {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R) (G : A → (∀ v, X v) → ℚ) :
    exists_kernel_representing_S R (fun z => ∑ t, a (z u) t * G t z) (eval_at_o u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun z => hA.elim (z u).2⟩
    exact ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, funext fun x => by simp [tensor_contraction]⟩
  refine ⟨fun v x y => if y.1 = x then (if h : v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0) else 0,
    fun v x y => ite_mem_subring_entropy_decomposition_determinant_2 ?_ (zero_mem R), funext fun x => ?_⟩
  · split_ifs
    exacts [ha _ _, one_mem R, zero_mem R]
  rw [contraction_sparse_support _ _ x (fun (t : A) v => (x v, if v = u then t else t₀))]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v boolean_component_weight => by simp [boolean_component_weight]]
    simp [eval_at_o]
  · intro t t' h
    simpa using congrFun h u
  · intro y hy _
    refine ⟨(y u).2, funext fun v => ?_⟩
    have boolean_component_weight := hy v
    by_cases hu : v = u
    · subst hu
      ext <;> simp_all
    · ext <;> simp_all

end exists_kernel_representing_S

end entropy_decomposition_determinant
