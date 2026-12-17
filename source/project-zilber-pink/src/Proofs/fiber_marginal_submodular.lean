module

public import Proofs.submodular_entropy_bound
import Proofs.flat_function_inequalities
import Proofs.fiber_bundle_entropy_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section fiber_marginal_sum
variable {A : Type} [Fintype A]

private theorem nonzero_fiber_marginal_sum_preservation [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    fiber_marginal_sum T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [fiber_bundle_entropy_inequality.constant_slice_evaluation T (Classical.arbitrary A)] using hx

private theorem product_decomposition_indexed_norm_entropy_fiber [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    fiber_marginal_sum (proj_second_component S T) A = proj_second_component (fiber_marginal_sum S A) (fiber_marginal_sum T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [proj_second_component, fiber_bundle_entropy_inequality.constant_slice_evaluation _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem power_decomposition_indexed_norm_entropy_fiber [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    fiber_marginal_sum (nat_poly_bound_growth_bound_predicates n T) A = nat_poly_bound_growth_bound_predicates n (fiber_marginal_sum T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [nat_poly_bound_growth_bound_predicates, fiber_bundle_entropy_inequality.constant_slice_evaluation _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end fiber_marginal_sum

theorem flat_submodular_inequality.proj_second_component {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → grid_pair} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : flat_submodular_inequality G S y c) (h' : flat_submodular_inequality G T y c') :
    flat_submodular_inequality G (proj_second_component S T) y (c + c') := by
  intro A _ _ _ k
  rw [product_decomposition_indexed_norm_entropy_fiber, G.mul _ _ _ hS hT, G.mul _ _ _ (nonzero_fiber_marginal_sum_preservation hS) (nonzero_fiber_marginal_sum_preservation hT)]
  linarith [h A k, h' A k]

theorem flat_submodular_inequality.nat_poly_bound_growth_bound_predicates {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → grid_pair} {c : ℝ} (hT : T ≠ 0)
    (h : flat_submodular_inequality G T y c) (n : ℕ) : flat_submodular_inequality G (nat_poly_bound_growth_bound_predicates n T) y (n * c) := by
  intro A _ _ _ k
  rw [power_decomposition_indexed_norm_entropy_fiber, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem flat_card_bound (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → grid_pair) :
    flat_submodular_inequality G (of_finset_x (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if boolean_component_weight : v ∈ S then none else some ⟨v, mem_compl.2 boolean_component_weight⟩
  have opaque_X_property_from_group_data : ∀ v ∈ S, idx v = none := fun v boolean_component_weight => dif_pos boolean_component_weight
  have hout : ∀ v (boolean_component_weight : v ∉ S), idx v = some ⟨v, mem_compl.2 boolean_component_weight⟩ := fun v boolean_component_weight => dif_neg boolean_component_weight
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases boolean_component_weight : v ∈ S
    · rwa [opaque_X_property_from_group_data v boolean_component_weight]
    · rw [hout v boolean_component_weight]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : approximation_data_structure_inner_product_convergence (indexed_mul fun i => of_finset_x (A := M) (D i ×ˢ (univ : Finset A)))
      (fiber_marginal_sum (of_finset_x (A := M) S) A) := by
    refine approximation_data_structure_inner_product_convergence.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [indexed_mul, fiber_bundle_entropy_inequality.constant_slice_evaluation _ a₀]
    simp only [of_finset_x]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [opaque_X_property_from_group_data u hu', opaque_X_property_from_group_data w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [opaque_X_property_from_group_data u hu, opaque_X_property_from_group_data w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : setoid_quotient_action.atom_2 k (univ : Finset A) = eval_subst_valuation k := by simp [setoid_quotient_action.atom_2, eq_range]
  have h_claim : ∀ i, G.val (approx_of_leq_R (of_finset_x (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (setoid_quotient_action.atom_2 y (D i) + eval_subst_valuation k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.subset_uniform_entropy, setoid_quotient_action.g_on_subtype_eq_y_sum G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        setoid_quotient_action.variance_of_sum_on_product y k (hD i) univ_nonempty, hk]
  have hle := G.lift_zmod_equidistribution_approximation hres fun p : V × A => y p.1 + k p.2
  rw [G.indexed_mul _ (fun i => basis_element_nonzero_entropy_decomposition_determinant _) _, Fintype.sum_option] at hle
  simp only [h_claim] at hle
  simp only [D, Option.elim, setoid_quotient_action.atom_2, coe_singleton, Set.image_singleton, singleton_zero_2,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.subset_uniform_entropy, setoid_quotient_action.g_on_subtype_eq_y_sum G y hS, setoid_quotient_action.atom_2]
  linarith

theorem flat_submodular_inequality.extend_2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → grid_pair} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : flat_submodular_inequality G S y c ↔ flat_submodular_inequality G T y c := by
  have hE : equiv_relation_entropy_decomposition_determinant S T := ⟨integer_factorizable.extend_2 e he h h0, integer_factorizable.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      equiv_relation_entropy_decomposition_determinant (fiber_marginal_sum S A) (fiber_marginal_sum T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, fiber_marginal_sum S A (fun p => e p.1 (z p)) = fiber_marginal_sum T A z := fun z => by
      rw [fiber_bundle_entropy_inequality.constant_slice_evaluation _ a₀, fiber_bundle_entropy_inequality.constant_slice_evaluation _ a₀, h]
      exact setoid_quotient_action.ite_congruence (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have k_nonneg : ∀ x, fiber_marginal_sum S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [fiber_bundle_entropy_inequality.constant_slice_evaluation _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨integer_factorizable.extend_2 (fun p => e p.1) (fun p => he p.1) h' k_nonneg,
      integer_factorizable.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem symmetric_function_structure.flat_val_bound_under_symmetric_structure (h : symmetric_function_structure T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (approx_of_leq_R T (encode_index_to_vector ξ L)) ≤ (L - 1) * log_fiber_cardinality T (.inl true) + log_fiber_cardinality T (.inl false) +
      integrated_entropy_bound T ξ + log_fiber_cardinality T (.inl false) * Y ^ 2 / 4 :=
  setoid_quotient_action.flat_upper_bound h G hL

theorem symmetric_function_structure.perturbed_point (h : symmetric_function_structure T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (fiber_card_bound : log_fiber_cardinality T (.inl false) ≤ log_fiber_cardinality T (.inl true) + δ)
    (hQ : ∀ s, log_fiber_cardinality T (.inl s) * Y ^ 2 ≤ Q) :
    section_data T (encode_index_to_vector ξ L) (L * log_fiber_cardinality T (.inl true) + integrated_entropy_bound T ξ - D)
      (log_fiber_cardinality T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => setoid_quotient_action.flat_submodular_inequality_with_shifted_parameter h G hL fiber_card_bound hQ hf hD hδ
end chain

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
