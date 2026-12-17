module

public import Proofs.submodule_rel_tendsto

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace submodule_emetric_space
variable {R : Type} [CommRing R] {M : strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem triangle_inequality_relation (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.rel_triangle_inequality_modular_lattice_metric_3 A B C) (M.rel_triangle_inequality_modular_lattice_metric_3 C B A)

theorem eq_of_rel_sum_zero {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance emetricSpace_sub : EMetricSpace (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.rel_self_zero_submodule_relation_properties, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := triangle_inequality_relation
  eq_of_edist_eq_zero := eq_of_rel_sum_zero

theorem edist_eq_rel_add_rel (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist_submodule_emetric_space_2 (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist_symm (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2 {α : Type*} {l : Filter α} {A : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edist_eq_rel_add_rel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem continuous_rel : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle_inequality_modular_lattice_metric_3 _ q.1 _).trans (add_le_add le_rfl (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((rel_le_edist_submodule_emetric_space_2 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((rel_le_edist_symm _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_of_rel_lipschitz {f : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_of_rel_lipschitz_two_var {μ : Type} [Fintype μ] {f : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem continuous_submodule_map (t : Matrix κ ι R) : Continuous (matroid_structure_entropy_decomposition_determinant_2.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_2) t) :=
  continuous_of_rel_lipschitz (M.rel_le_of_monotone_val_preserving t)
theorem continuous_submodule_vmap (t : Matrix κ ι R) : Continuous (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) t) :=
  continuous_of_rel_lipschitz (M.rel_comap_le_ultrafilter_limit_completeness_2 t)
theorem continuous_inf_x : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι => p.1 ⊓ p.2 :=
  continuous_of_rel_lipschitz_two_var M.rel_inf_inf_le
theorem continuous_sup_x : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι => p.1 ⊔ p.2 :=
  continuous_of_rel_lipschitz_two_var M.rel_sup_sup_le
theorem submodule_pair_operation_continuity : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ => p.1.Sub_sum p.2 :=
  continuous_of_rel_lipschitz_two_var fun A A' B B' => (M.rel_prod_add A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {S S' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {B : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}
  {T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}
theorem tendsto_rel_of_tendsto_submodule_emetric_space_2 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_map_of_tendsto (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_submodule_map t).tendsto S).comp h
theorem tendsto_matrix_column (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).reindex_T t) l (𝓝 (T.reindex_T t)) := ((continuous_submodule_vmap t).tendsto T).comp h
theorem tendsto_inf_of_pair (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (continuous_inf_x.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_binary_op_submodule_emetric_space (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).Sub_sum (B x)) l (𝓝 (S.Sub_sum T)) := by
  simpa only [Function.comp_def] using (submodule_pair_operation_continuity.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem closed_le_relation : IsClosed {p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.rel_eq_zero_of_le_modular_lattice_metric, M.strict⟩
  rw [h]
  exact isClosed_eq continuous_rel continuous_const

private def partial_sup_chain (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (n : ℕ) : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι
  | 0 => u n
  | k + 1 => partial_sup_chain u n k ⊔ u (k + 1 + n)

private theorem partial_sup_chain_upper_bound (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (n k : ℕ) : u (k + n) ≤ partial_sup_chain u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem partial_sup_chain_monotone (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (n : ℕ) : Monotone (partial_sup_chain u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem partial_sup_chain_shift (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (n k : ℕ) : partial_sup_chain u (n + 1) k ≤ partial_sup_chain u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [partial_sup_chain, add_comm])).trans (partial_sup_chain_upper_bound u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem partial_sup_chain_rel_bound (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (n k : ℕ) :
    M.rel (partial_sup_chain u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.rel_self_zero_submodule_relation_properties _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.rel_triangle_inequality_modular_lattice_metric_3 _ (partial_sup_chain u n k) _).trans (add_le_add ?_ ih)
    rw [partial_sup_chain, M.rel_join_left, Nat.add_right_comm]
    exact M.rel_antimono_right _ (partial_sup_chain_upper_bound u n k)

private theorem controlled_sequence_dominating_bound (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (partial_sup_chain u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (partial_sup_chain_rel_bound u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (partial_sup_chain u n) (partial_sup_chain_monotone u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (partial_sup_chain u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (partial_sup_chain u n k) + c) ?_ fun k =>
      (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.rel_mono_left_modular_lattice_metric_2 (partial_sup_chain_shift u n k) _).trans (hD n (k + 1)).le

theorem summable_rel_implies_convergent (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => rel_le_edist_symm _ _)
  obtain ⟨D, hanti, hD⟩ := controlled_sequence_dominating_bound u h'
  have h_dual_deriv_2 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.rel_triangle_inequality_modular_lattice_metric_3 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.rel_antimono_right _ (hD n).1).trans ((rel_le_edist_submodule_emetric_space_2 _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le homogeneous_poly_eval_bound_galois_valuation_analytic_structure))
  refine ⟨E, tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h_dual_deriv_2) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.rel_mono_left_modular_lattice_metric_2 (hD n).1 _) (M.rel_mono_left_modular_lattice_metric_2 (M.strict (hE n)) _)

scoped instance complete_space_instance_iterative_join_energy : CompleteSpace (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => summable_rel_implies_convergent u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end submodule_emetric_space

end entropy_decomposition_determinant
