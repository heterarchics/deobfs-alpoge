module

public import Proofs.submodular_entropy_bound
import Proofs.flat_valuation_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section fiber_marginal_sum
variable {A : Type} [Fintype A]

open Classical in
private theorem weighted_sum_constant_fiber (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    fiber_marginal_sum T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [fiber_marginal_sum, sum_eq_single fun v => z (v, a₀)]
  · exact setoid_quotient_action.ite_congr_of_iff_setoid_quotient_action Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem nonzero_average_preserved [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : fiber_marginal_sum T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [weighted_sum_constant_fiber T (Classical.arbitrary A)] using hx

private theorem average_multiplicative [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    fiber_marginal_sum (add_params S T) A = add_params (fiber_marginal_sum S A) (fiber_marginal_sum T A) := by
  funext z
  simp only [add_params, weighted_sum_constant_fiber _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact setoid_quotient_action.ite_congr_of_iff_setoid_quotient_action ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem average_commutes_with_power [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : fiber_marginal_sum (power_2 n T) A = power_2 n (fiber_marginal_sum T A) := by
  funext z
  simp only [power_2, weighted_sum_constant_fiber _ (Classical.arbitrary A), prod_ite_zero]
  exact setoid_quotient_action.ite_congr_of_iff_setoid_quotient_action ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end fiber_marginal_sum

private theorem product_of_indicators_iff {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (setoid_quotient_action.ite_congr_of_iff_setoid_quotient_action h)

theorem flat_submodular_inequality.add_params {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → euclidean_plane} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : flat_submodular_inequality G S y c) (h' : flat_submodular_inequality G T y c') : flat_submodular_inequality G (add_params S T) y (c + c') := by
  intro A _ _ _ k
  rw [average_multiplicative, G.mul _ _ _ hS hT, G.mul _ _ _ (nonzero_average_preserved hS) (nonzero_average_preserved hT)]
  linarith [h A k, h' A k]

theorem flat_submodular_inequality.power_2 {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → euclidean_plane} {c : ℝ} (hT : T ≠ 0) (h : flat_submodular_inequality G T y c)
    (n : ℕ) : flat_submodular_inequality G (power_2 n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [average_commutes_with_power, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem flat_weight_complement_bound (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → euclidean_plane) :
    flat_submodular_inequality G (constant_on_finset_indicator (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if boolean_component_weight : v ∈ S then none else some ⟨v, mem_compl.2 boolean_component_weight⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases boolean_component_weight : v ∈ S <;> simp [D, idx, boolean_component_weight, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ boolean_component_weight)
  have block : ∀ i, G.val (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (setoid_quotient_action.atom_2 y (D i) + eval_subst_valuation k) * Real.log (Fintype.card M) := fun i => by
    rw [G.val_subset_eq_g_times_log_card, setoid_quotient_action.product_over_subtype_eq G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      setoid_quotient_action.separable_sum_product_decomposition y k (hD i) univ_nonempty, schmidt_bound_equals_mean_width_of_range, ← Set.image_univ, ← coe_univ]
    rfl
  have res : approximation_data_structure_inner_product_convergence (indexed_mul (X := fun _ _ => M) fun i => constant_on_finset_indicator (A := M) (D i ×ˢ (univ : Finset A)))
      (fiber_marginal_sum (constant_on_finset_indicator (A := M) S) A) := approximation_data_structure_inner_product_convergence.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [indexed_mul, weighted_sum_constant_fiber _ a₀, constant_on_finset_indicator, ← ite_and]
    refine product_of_indicators_iff ⟨fun h => ⟨fun v a => ?_, fun u hu v boolean_component_weight => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 boolean_component_weight]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.project_x res _)
  have h_point_eq : ∀ v, setoid_quotient_action.atom_2 y {v} = 0 := fun v => by rw [setoid_quotient_action.atom_2, coe_singleton, Set.image_singleton, diameter_singleton_zero]
  rw [G.indexed_mul _ fun i => basis_element_nonzero_entropy_decomposition_determinant _, G.val_subset_eq_g_times_log_card, setoid_quotient_action.product_over_subtype_eq G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, h_point_eq, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem flat_submodular_inequality.embedding_difference_extension {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → euclidean_plane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : flat_submodular_inequality G S y c ↔ flat_submodular_inequality G T y c := by
  classical
  have base := G.congr ⟨integer_representable.embedding_difference_extension e he h h0, integer_representable.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, fiber_marginal_sum S A (fun p => e p.1 (z p)) = fiber_marginal_sum T A z := fun z => by
    simp only [weighted_sum_constant_fiber _ a₀, h]
    exact setoid_quotient_action.ite_congr_of_iff_setoid_quotient_action (forall₂_congr fun v _ => (he v).eq_iff)
  have k_nonneg : ∀ z, fiber_marginal_sum S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [weighted_sum_constant_fiber _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have perturbed_point : equiv_relation_entropy_decomposition_determinant (fiber_marginal_sum S A) (fiber_marginal_sum T A) := ⟨integer_representable.embedding_difference_extension (fun p : V × A => e p.1) (fun p => he p.1) h' k_nonneg,
    integer_representable.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr perturbed_point]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem symmetric_function_structure.flat_val_upper_bound_indexed_norm_entropy_fiber (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mk_valuation_data_entropy_decomposition_determinant T (encode_index_to_vector ξ L)) ≤ (L - 1) * log_fiber_cardinality T (.inl true) + log_fiber_cardinality T (.inl false) + integrated_entropy_bound T ξ +
      log_fiber_cardinality T (.inl false) * Y ^ 2 / 4 := setoid_quotient_action.flat_val_scaled_upper_bound h G hL

theorem symmetric_function_structure.perturbed_point (h : symmetric_function_structure T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (fiber_card_bound_2 : log_fiber_cardinality T (.inl false) ≤ log_fiber_cardinality T (.inl true) + δ) (hQ : ∀ s, log_fiber_cardinality T (.inl s) * Y ^ 2 ≤ Q) :
    section_data T (encode_index_to_vector ξ L) (L * log_fiber_cardinality T (.inl true) + integrated_entropy_bound T ξ - D)
      (log_fiber_cardinality T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => setoid_quotient_action.flat_val_quadratic_bound_conclusion h G hL fiber_card_bound_2 hQ hf hD hδ
end chain

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
