module

public import Proofs.submodule_relation_laws

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u

variable {R : Type} [CommRing R] {M : distance_structure_entropy_decomposition_determinant.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem triangle_inequality_relation (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (rel_triangle_inequality_modular_lattice_metric_3 M A B C) (rel_triangle_inequality_modular_lattice_metric_3 M C B A)

scoped instance emetricSpace_sub : PseudoEMetricSpace (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [rel_self_zero_submodule_relation_properties, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := triangle_inequality_relation

theorem edist_eq_rel_add_rel (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist_submodule_emetric_space_2 (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist_symm (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2 {α : Type*} {l : Filter α} {A : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edist_eq_rel_add_rel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem cauchy_seq_iff_rel_epsilon {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  refine ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => (rel_le_edist_submodule_emetric_space_2 _ _).trans (hk m hm n hn).le,
    fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  obtain ⟨k, hk⟩ := h (δ / 2) (ENNReal.half_pos h₀.ne')
  refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ h₁⟩
  rw [← ENNReal.add_halves δ]
  exact add_le_add (hk m hm n hn) (hk n hn m hm)

theorem tendsto_submodule_unique_limit {N : strict_complete_distance.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    {B C : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h : edist B C = 0 := (tendsto_nhds_unique_inseparable hB hC).edist_eq_zero
  exact le_antisymm (N.strict (add_eq_zero.1 h).1) (N.strict (add_eq_zero.1 h).2)

theorem continuous_rel : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (rel_triangle_inequality_modular_lattice_metric_3 M _ q.1 _).trans (add_le_add le_rfl (rel_triangle_inequality_modular_lattice_metric_3 M _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((rel_le_edist_submodule_emetric_space_2 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((rel_le_edist_symm _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_of_rel_lipschitz {f : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_of_rel_lipschitz_two_var {f : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {S S' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {B : α → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}
  {T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}
theorem tendsto_rel_of_tendsto_submodule_emetric_space_2 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_map_of_tendsto (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_rel_lipschitz (rel_le_of_monotone_val_preserving M t)).tendsto S).comp h
theorem tendsto_matrix_column (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).reindex_T t) l (𝓝 (T.reindex_T t)) :=
  ((continuous_of_rel_lipschitz (rel_comap_le_ultrafilter_limit_completeness_2 M t)).tendsto T).comp h
theorem tendsto_inf_of_pair (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using
    ((continuous_of_rel_lipschitz_two_var (rel_inf_inf_le M)).tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_sup_submodule (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  simpa only [Function.comp_def] using
    ((continuous_of_rel_lipschitz_two_var (rel_sup_sup_le M)).tendsto (S, S')).comp (h.prodMk_nhds h')
end Tendsto

private theorem controlled_sequence_dominating_bound (hM : M.distance_completeness) (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι, ∀ n, (∀ k, M.rel (u (k + n)) (D n) = 0) ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have run : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤
      ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := fun n k => by
    induction k with
    | zero => simpa using rel_self_zero_submodule_relation_properties M _
    | succ k ih =>
      rw [Finset.sum_range_succ_comm]
      refine (rel_triangle_inequality_modular_lattice_metric_3 M _ (partialSups (fun j => u (j + n)) k) _).trans (add_le_add ?_ ih)
      rw [partialSups_add_one, sup_comm, rel_sup_right, Nat.add_right_comm]
      exact rel_antimono_right M _ (le_partialSups (fun j => u (j + n)) k)
  have hb : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) :=
    fun n k => (run n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => hM.up (partialSups fun j => u (j + n)) (partialSups _).monotone
    (ne_top_of_le_ne_top (hfin n) (iSup_le fun k => by simpa using hb n k))
  refine ⟨D, fun n => ⟨fun k => le_zero_iff.1 ?_, ?_⟩⟩
  · exact (rel_mono_left_modular_lattice_metric_2 M (le_partialSups (fun j => u (j + n)) k) _).trans (hD n k).le
  · refine ge_of_tendsto' (by simpa using (hlim n).add_const _) fun k =>
      (rel_triangle_inequality_modular_lattice_metric_3 M _ _ _).trans (add_le_add le_rfl (hb n k))

private theorem summable_rel_implies_convergent (hM : M.distance_completeness) (u : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => rel_le_edist_symm _ _)
  obtain ⟨D, hD⟩ := controlled_sequence_dominating_bound hM u h'
  have h_dual_deriv_2 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  let E : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι := fun n => (Finset.range (n + 1)).inf D
  have hE : Antitone E := fun m n hmn => Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have h_one_le_pow_5 : ∀ n, E n ≤ D n := fun n => Finset.inf_le (Finset.self_mem_range_succ n)
  have u_exists_x : ∀ n, M.rel (u n) (E n) = 0 := fun n => by
    refine Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.rel_eq_zero_of_le_modular_lattice_metric le_top) (fun X hX Y hY => ?_)
      fun k hk => ?_
    · simpa [hX, hY] using rel_inf_inf_le M (u n) X (u n) Y
    · simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] using (hD k).1 (n - k)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ n, M.rel (E 0) (E n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (rel_triangle_inequality_modular_lattice_metric_3 M _ (u 0) _).trans (add_le_add ((rel_mono_left_modular_lattice_metric_2 M (h_one_le_pow_5 0) _).trans (hD 0).2) ?_)
    refine (rel_triangle_inequality_modular_lattice_metric_3 M _ (u n) _).trans ?_
    rw [u_exists_x, add_zero]
    exact (rel_le_edist_submodule_emetric_space_2 _ _).trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _))
  obtain ⟨F, hF, hlim⟩ := hM.down E hE (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le homogeneous_poly_eval_bound_galois_valuation_analytic_structure))
  refine ⟨F, tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h_dual_deriv_2) (fun _ => zero_le) fun n => add_le_add ?_ ?_)⟩
  · simpa [u_exists_x] using rel_triangle_inequality_modular_lattice_metric_3 M (u n) (E n) F
  · simpa [hF] using (rel_triangle_inequality_modular_lattice_metric_3 M F (E n) (u n)).trans (add_le_add le_rfl (rel_mono_left_modular_lattice_metric_2 M (h_one_le_pow_5 n) _))

theorem complete_space_instance_iterative_join_energy (hM : M.distance_completeness) : CompleteSpace (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => summable_rel_implies_convergent hM u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]

theorem full_limit_construction (hM : M.distance_completeness) {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : CauchySeq A) : ∃ B, Tendsto A atTop (𝓝 B) :=
  have := complete_space_instance_iterative_join_energy (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem sup_not_infinity_tail_bound {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  obtain ⟨k, hk⟩ : ∃ k, ⨆ n, a n < a k + ε := by
    by_contra! hcon
    have := iSup_le hcon
    rw [← ENNReal.iSup_add] at this
    exact (ENNReal.lt_add_right h hε.ne').not_ge this
  exact ⟨k, fun m => (le_iSup a m).trans (hk.le.trans_eq (add_comm _ _))⟩

theorem monotone_bounded_is_cauchy_ultrafilter_limit_completeness_2 {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : Monotone A) (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) :
    CauchySeq A := by
  refine cauchy_seq_iff_rel_epsilon.2 fun ε hε => (sup_not_infinity_tail_bound h hε).imp fun k hk m hm n hn => ?_
  refine (rel_antimono_right M _ (hA hn)).trans ?_
  have fin : M.rel (A k) (A 0) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  rw [← ENNReal.add_le_add_iff_right fin, ← M.rel_add (hA k.zero_le) (hA hm)]
  exact hk m

theorem antitone_seq_is_cauchy {A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : Antitone A) (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) :
    CauchySeq A := by
  refine cauchy_seq_iff_rel_epsilon.2 fun ε hε => (sup_not_infinity_tail_bound h hε).imp fun k hk m hm n hn => ?_
  refine (rel_mono_left_modular_lattice_metric_2 M (hA hm) _).trans ?_
  have fin : M.rel (A 0) (A k) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  rw [← ENNReal.add_le_add_iff_left fin, ← M.rel_add (hA hn) (hA k.zero_le), add_comm]
  exact hk n

theorem cauchy_implies_convergent (h : ∀ ι [Fintype ι] (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.distance_completeness where
  up A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (monotone_bounded_is_cauchy_ultrafilter_limit_completeness_2 hA hb)
    refine ⟨B, fun n => ?_, by simpa [rel_self_zero_submodule_relation_properties] using tendsto_rel_of_tendsto_submodule_emetric_space_2 (tendsto_const_nhds (x := B)) hB⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_rel_of_tendsto_submodule_emetric_space_2 (tendsto_const_nhds (x := A n)) hB) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.rel_eq_zero_of_le_modular_lattice_metric (hA hm)
  down A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (antitone_seq_is_cauchy hA hb)
    refine ⟨B, fun n => ?_, by simpa [rel_self_zero_submodule_relation_properties] using tendsto_rel_of_tendsto_submodule_emetric_space_2 hB (tendsto_const_nhds (x := B))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_rel_of_tendsto_submodule_emetric_space_2 hB (tendsto_const_nhds (x := A n))) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.rel_eq_zero_of_le_modular_lattice_metric (hA hm)

end entropy_decomposition_determinant.ultrafilter_limit_completeness
