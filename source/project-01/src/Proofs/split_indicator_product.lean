module

public import Proofs.symmetric_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction

variable (F : Flat) {A B ι : Type}

open Classical in
theorem loc_property_via_option_elimination [Fintype ι] (E : weighted_family B) :
    (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun _ : ι => E).Loc (E.approximation_step_frobenius_approximation_convergence Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.approximation_step_frobenius_approximation_convergence (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.approximation_step_frobenius_approximation_convergence (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = weighted_family.pair_shift (fun _ => E) i y := (weighted_family.sigma_map_eq_iff _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine weighted_family.Loc.matrix_property_by_entrywise_induction (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (conjunctive_kernel_mem (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, weighted_family.pi_T_expand_sigma]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prop_indicator_and_mul _ _).symm.trans (congrArg chi_extended (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (prop_indicator_ne_zero_iff.1 h).trans (hφ _ _)
    exact ((weighted_family.sigma_map_val_preserved (a := fun _ => E) y).trans (weighted_family.extension_projection_eq E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem mul_split_eq_product_at_index {n : ℕ} (e : Fin (n + 1) → weighted_family A) (i : Fin (n + 1)) :
    (weighted_family.Sub_prod e).structure_dominance_transitive_closure (((e i).mul (weighted_family.Sub_prod fun p => e (i.succAbove p))).reindex_T (split i)) := by
  refine (weighted_family.Loc.Loc_criterion_via_factorization (e := weighted_family.Sub_prod e) (e' := ((e i).mul (weighted_family.Sub_prod fun p => e (i.succAbove p))).reindex_T (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (constant_mem_kernel_submonoid 1)
    (fun ω z => ?_) fun _ z _ => ?_).mapped_sub ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((weighted_family.mul_expectation (e i) (weighted_family.Sub_prod fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (weighted_family.pi_expectation ..)).trans ((weighted_family.pi_expectation e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : weighted_family A) (n : ℕ) (l : ℝ)

open Classical in
abbrev mod_index (i : Fin (n + 1)) : weighted_family (Fin (n + 1) → A) := weighted_family.Sub_prod fun p => if p = i then weighted_family.delta_family A else c

abbrev pair_indicator_product : weighted_family (A × (Fin n → A)) := (weighted_family.delta_family A).mul (weighted_family.Sub_prod fun _ : Fin n => c)

theorem indicator_split_eq_pair_indicator (i : Fin (n + 1)) : (mod_index c n i).structure_dominance_transitive_closure ((pair_indicator_product c n).reindex_T (split i)) := by
  classical
  have h := mul_split_eq_product_at_index (fun p => if p = i then weighted_family.delta_family A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem paired_nodes_differ [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (mod_index c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then weighted_family.delta_family A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact unit_T_nonzero.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action l (fun _ : Unit => weighted_family.Sub_prod fun _ : Fin (n + 1) => weighted_family.delta_family A) (mod_index c n) fun _ _ => 1

theorem row_nonzero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (computable_pair_computable_function_closure_5_2 l (weighted_family.delta_family _) (mod_index c n 0)).T ≠ 0 := tensor_unit_T_nonzero l (paired_nodes_differ c n hc 0)
  have h₂ := ((entailment_congruence_indexed_norm_entropy_fiber_2 (weighted_family.dependent_product_well_behaved fun _ : Fin (n + 1) => A).2 (weighted_family.structure_dominance_transitive_closure.Le_refl _)).trans
    (pair_leq_single_matrix (fun _ : Unit => weighted_family.Sub_prod fun _ : Fin (n + 1) => weighted_family.delta_family A) (mod_index c n) () 0)).ne_zero_of_equiv h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((T_decomposition_inl_inr _ _ _ _ z).symm.trans_ne hz)⟩

abbrev split_map_composed : weighted_family (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((pair_indicator_product c n).approximation_step_frobenius_approximation_convergence Prod.snd Prod.fst fun o : Option (pair_indicator_product c n).L => o.elim 0 (pair_indicator_product c n).d).reindex_T
    fun ω => (ω.1, split ω.1 ω.2)

abbrev matrix_from_split : flat_instance_indexed_norm_entropy_fiber := growth_estimate l (weighted_family.delta_family _) (split_map_composed c n) fun β α => chi_extended (β = α.2)

open Classical in
theorem matrix_reindex_eq [Fintype ι] [Fintype B] (t : weighted_family B) (U : weighted_family (ι × B)) :
    (growth_estimate l (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).structure_dominance_transitive_closure
      (growth_estimate l t U fun β α => chi_extended (β = α.2)) := by
  rw [← invariant_under_pullback l (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => chi_extended (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (preserved_under_loc (weighted_family.pi_loc_at_inclusion (fun _ : Unit => t) ()) (weighted_family.Loc.Le_refl U) _).mapped_sub

theorem row_upper_bound_symmetric_structure_construction_2 : (row c n l).structure_dominance_transitive_closure
    ((matrix_from_split c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun i : Fin (n + 1) => (pair_indicator_product c n).reindex_T (split i)).Loc (split_map_composed c n) :=
    (loc_property_via_option_elimination (pair_indicator_product c n)).reindex_T fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => (weighted_family.dependent_product_well_behaved fun _ : Fin (n + 1) => A).1) (indicator_split_eq_pair_indicator c n) _).trans
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up ((preserved_under_loc (weighted_family.Loc.Le_refl _) h _).mapped_sub.trans (matrix_reindex_eq l _ _)) _)

abbrev sym_reindex : flat_instance_indexed_norm_entropy_fiber := (sym c (weighted_family.delta_family A) n l 0).flat_glue_vertex (M := Fin (n + 1)) (bottom_vertex c (weighted_family.delta_family A) n l 0)
  (fun i => i) (pair_indicator_product c n).d

theorem matrix_le_sym : (matrix_from_split c n l).structure_dominance_transitive_closure (sym_reindex c n l) := by
  let ψ (z : ∀ v, (matrix_from_split c n l).X v) : ∀ v, (sym c (weighted_family.delta_family A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine witness_criterion (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (pair_indicator_product c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (split_map_composed c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, chi_extended (β = α.2) * chi_extended (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (unit_T_is_indicator ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, sum_indicator_eq_at_indexed_norm_entropy_fiber, sum_indicator_eq_at_symm_indexed_norm_entropy_fiber]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (prop_indicator_false fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((prop_indicator_mul_c _).trans (congrArg₂ (· * ·) (congrArg chi_extended (propext ?_)) (sym_transpose_eq_self _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((sum_selection_value ..).trans ((congrArg₂ (· + ·) (unit_is_zero _) (weighted_family.extension_projection_eq ..)).trans ((zero_add _).trans
      ((weighted_family.mul_expectation ..).trans ((congrArg _ (weighted_family.pi_expectation ..)).trans (Eq.symm ?_)))))).le
    exact (flat_instance_indexed_norm_entropy_fiber.extend_eval ..).trans (sym_decomposition_symmetric_structure_construction_2 _)

variable {c} in
theorem row_entropy_bound [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) :
    (row c n l).flat_energy F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (weighted_family.delta_family A) n l 0).flat_energy F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.norm_nonneg_tensor_product_filtration.trans hR
  have h₁ := ((row_upper_bound_symmetric_structure_construction_2 c n l).trans ((matrix_le_sym c n l).up _)).counting_at_N_bound F (row_nonzero c n l hc)
  have h₂ := quantifier_insertion_bound F (M := Fin (n + 1)) (sym c (weighted_family.delta_family A) n l 0) (sym_T_nonzero_symmetric_structure_construction_2 n l 0 hc unit_T_nonzero)
    (bottom_vertex c (weighted_family.delta_family A) n l 0) (fun i => i) (pair_indicator_product c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.component_norm_le_norm v).trans hR)])
  rw [flat_instance_indexed_norm_entropy_fiber.weight_shift_by_up, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
