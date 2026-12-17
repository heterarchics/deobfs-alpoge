module

public import Proofs.valuation_sub_level_sets
public import Proofs.gaussian_tail_bound

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant

variable {N : Type} [class_with_size_at_least_two N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}
  {ρ κ ρ' κ' : Type}

namespace zeta_function_structure
def shift_join [DecidableEq ρ] (s : zeta_function_structure N ρ κ) (φ : ℝ) : zeta_function_structure N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => path_x.zero_2, Sum.elim s.β fun _ => -φ⟩
def computable_binary_composition_computable_function_closure_5 (x : path_x N) (β : ℝ) (x' : path_x N) (β' : ℝ) : zeta_function_structure N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem solution_satisfies_property [DecidableEq ρ] {s : zeta_function_structure N ρ κ} (hz : Q path_x.zero_2) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.shift_join φ).valid_basis_conditions Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [shift_join, one_apply]⟩⟩
theorem pair_preserves_property_Q_basis_system_property_preservation {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (computable_binary_composition_computable_function_closure_5 x β x' β').valid_basis_conditions Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem satisfies_of_family [DecidableEq ρ] {x : ρ → path_x N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (const_map_witt_vector_valuation_filtration_2 x β).valid_basis_conditions Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [const_map_witt_vector_valuation_filtration_2, one_apply]⟩⟩
theorem valid_basis_conditions.finsum_x [DecidableEq ρ] [DecidableEq ρ'] {s : zeta_function_structure N ρ κ} {s' : zeta_function_structure N ρ' κ'} (h : s.valid_basis_conditions Q)
    (h' : s'.valid_basis_conditions Q) : (s.finsum_x s').valid_basis_conditions Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [zeta_function_structure.finsum_x, transport_object, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [zeta_function_structure.finsum_x, transport_object, hi]⟩
theorem valid_basis_conditions.transport_object [DecidableEq ρ] [DecidableEq ρ'] {s : zeta_function_structure N ρ κ} {s' : zeta_function_structure N ρ' κ'} (h : s.valid_basis_conditions Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.transport_object u s').valid_basis_conditions Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [zeta_function_structure.transport_object, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [zeta_function_structure.transport_object, hi, hi']⟩
end zeta_function_structure

namespace entropy_admissibility
variable (h : entropy_admissibility Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem reindexing_inequality_f {s : zeta_function_structure N ρ κ} {s' : zeta_function_structure N ρ' κ'} (hs : s.valid_basis_conditions Q) (hs' : s'.valid_basis_conditions Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (boolean_component_weight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (if_then_pick ℤ e) (if_then_pick ℤ e.symm) (if_then_pick ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [reindex_mul_reindex, e.symm_comp_self, reindex_id_eq_one]
  · rw [reindex_mul_reindex, e.self_comp_symm, reindex_id_eq_one]
  · classical
    ext j i
    simp [mul_apply, if_then_pick, boolean_component_weight]
  · obtain rfl : i = c i' := by simpa [if_then_pick] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem reindexing_equality_f {s : zeta_function_structure N ρ κ} {s' : zeta_function_structure N ρ' κ'} (hs : s.valid_basis_conditions Q) (hs' : s'.valid_basis_conditions Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (boolean_component_weight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.reindexing_inequality_f hs hs' e c boolean_component_weight hx fun i => (hβ i).le)
    (h.reindexing_inequality_f hs' hs e.symm c.symm (by simp [boolean_component_weight]) (by simp [hx]) (by simp [hβ]))

theorem pair_function_decomposition_shift {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 x β x' β') = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' (β' - β)) + β := by
  have e := h.raise (zeta_function_structure.computable_binary_composition_computable_function_closure_5 x 0 x' (β' - β)) β (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [zeta_function_structure.computable_binary_composition_computable_function_closure_5, zeta_function_structure.replace_coefficients_basis_system_property_preservation]
  congr 2
  funext b
  cases b <;> simp

theorem pair_function_symmetry {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 x β x' β') = f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 x' β' x β) :=
  h.reindexing_equality_f (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx' hx _ _) (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem f_of_pairing_eq_beta_pair_function_properties_2 {x : path_x N} (hx : Q x) (β : ℝ) : f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := zeta_function_structure.satisfies_of_family (fun _ : Unit => hx) fun _ => β
  have ht := zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.reindexing_inequality_f hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.reindexing_inequality_f ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem single_update_subadditivity {s : zeta_function_structure N ρ κ} (hs : s.valid_basis_conditions Q) [DecidableEq κ] (i : κ) {x' : path_x N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 (s.x i) (s.β i) x' β') := by
  let a : zeta_function_structure N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.valid_basis_conditions Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : zeta_function_structure N Unit Unit := zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun _ => s.x i) fun _ => s.β i
  have hd : d.valid_basis_conditions Q := zeta_function_structure.satisfies_of_family (fun _ => hs.1 i) _
  have ht := zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation (hs.1 i) hx' (s.β i) β'
  have hb : (d.transport_object (fromCols 0 1) a).valid_basis_conditions Q :=
    hd.transport_object hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.reindexing_inequality_f ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.triangular_map d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.transport_object (fromCols 0 1) a) ≤ f ((zeta_function_structure.computable_binary_composition_computable_function_closure_5 (s.x i) (s.β i) x' β').finsum_x s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.finsum_x hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [zeta_function_structure.transport_object, zeta_function_structure.finsum_x, zeta_function_structure.computable_binary_composition_computable_function_closure_5, d, a, zeta_function_structure.const_map_witt_vector_valuation_filtration_2, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [zeta_function_structure.transport_object, zeta_function_structure.finsum_x, zeta_function_structure.computable_binary_composition_computable_function_closure_5, d, a, zeta_function_structure.const_map_witt_vector_valuation_filtration_2, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem multi_update_subadditivity {s : zeta_function_structure N ρ κ} (hs : s.valid_basis_conditions Q) {x' : κ → path_x N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : zeta_function_structure N ρ κ).valid_basis_conditions Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.single_update_subadditivity hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem f_monotone_in_scaling {s : zeta_function_structure N ρ κ} (hz : Q path_x.zero_2) (hs : s.valid_basis_conditions Q) (φ : ℝ) : f s ≤ f (s.shift_join φ) :=
  h.reindexing_inequality_f (zeta_function_structure.solution_satisfies_property hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end entropy_admissibility

section Model
variable [DecidableEq N] (hQ : closed_property Q)
include hQ

theorem closed_property.pairing_bound_from_hypothesis (hp : ∀ I x x' ϑ, Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
      f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) ≤ ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ) {x : path_x N} (hx : Q x) (ϑ : ℝ) :
    f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x path_x.zero_2 ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ ∧
      f (zeta_function_structure.computable_pair_computable_function_closure_5_2 path_x.zero_2 x ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : path_x.distance_x I path_x.zero_2 x = path_x.distance_x I x path_x.zero_2 := by simp only [path_x.distance_x, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.relation_to_default_element
  have h₂ := hp I _ x ϑ hQ.zero hx hI.relation_to_default_element.symm
  rw [e] at h₂
  rw [hI.norm_eq_of_orthogonal_basis] at h₁ h₂
  constructor <;> linarith

variable (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f)
include h hf
omit hQ in
theorem is_upper_bound_valuation.shifted_pair_snd_bound (I : Finset N) (x x' : path_x N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) ≤ ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ :=
  (hf.le _ (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem is_upper_bound_valuation.pairing_bound_from_hypothesis {x : path_x N} (hx : Q x) (ϑ : ℝ) :
    f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x path_x.zero_2 ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ ∧
      f (zeta_function_structure.computable_pair_computable_function_closure_5_2 path_x.zero_2 x ϑ) - ϑ ≤ gaussian_truncated_expectation x.norm ϑ := hQ.pairing_bound_from_hypothesis (hf.shifted_pair_snd_bound h) hx ϑ

theorem is_upper_bound_valuation.f_scaling_tendsto [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure N ρ κ} (hs : s.valid_basis_conditions Q) :
    Tendsto (fun φ => f (s.shift_join φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.valid_basis_conditions Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : zeta_function_structure N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.valid_basis_conditions Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.f_is_additive.reindexing_inequality_f hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.shift_join φ) ≤ f s + ∑ j, gaussian_truncated_expectation (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.f_is_additive.multi_update_subadditivity hd (zeta_function_structure.solution_satisfies_property hQ.zero hs.1 φ).1 (s.shift_join φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, zeta_function_structure.shift_join, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.f_is_additive.f_of_pairing_eq_beta_pair_function_properties_2 (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.pairing_bound_from_hypothesis hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.f_is_additive.pair_function_symmetry (hs.1 _) hQ.zero, hf.f_is_additive.pair_function_decomposition_shift hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.f_is_additive.f_monotone_in_scaling hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tail_bound_tends_to_zero (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end entropy_decomposition_determinant
