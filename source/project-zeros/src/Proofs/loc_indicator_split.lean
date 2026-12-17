module

public import Proofs.symmetric_structure_construction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction

variable (F : Flat) {A B ι : Type}

open Classical in
theorem loc_of_constant_family [Fintype ι] (E : weighted_family B) :
    (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun _ : ι => E).Loc (E.approximation_step_frobenius_approximation_convergence Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.approximation_step_frobenius_approximation_convergence (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.approximation_step_frobenius_approximation_convergence (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p =>
      if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = weighted_family.pair_shift (fun _ => E) i y :=
    (weighted_family.section_characterization _).2 ⟨rfl, fun _ _ hj => ite_eq_right hj.symm, fun _ => ite_eq_left rfl⟩
  refine weighted_family.Loc.loc_criterion_via_finite_decomposition (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x' => ?_)
    (kernel_contains_indicator_of_intersection (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, weighted_family.fiber_sum_decomposition_tensor_product_filtration]) fun ω x y _ h => ?_
  · show Z_F_family _ * E.T ω.2 (fun l => x' (.inl l)) = _
    rw [← sum_indicator_singleton_right (fun l => x' (.inl l)) (E.T ω.2), mul_sum]
    refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
    refine (indicator_conjunction_multiplicative _ _).symm.trans (congrArg Z_F_family (propext ⟨?_, ?_⟩))
    · rintro ⟨h, rfl⟩
      funext v
      cases v with
      | inl v => rfl
      | inr v => exact h v
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · suffices φ x o = φ x' o by simp only [this, h o rfl]
    cases o with
    | none => exact h' (.inr none) rfl
    | some p =>
      show ite _ _ _ = ite _ _ _
      rw [h' (.inr (some p.2)) rfl, h' (.inl p.2) rfl]
  · rw [(indicator_nonzero_iff.1 h).trans (hφ _ _), weighted_family.section_projection_matches_fiber (a := fun _ => E), weighted_family.of_indexed_norm_entropy_fiber_2]

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) :=
  (ω i, fun p => ω (i.succAbove p))

theorem loc_of_mul_split {n : ℕ} (e : Fin (n + 1) → weighted_family A) (i : Fin (n + 1)) :
    (weighted_family.iInf_mem_x e).structure_dominance_transitive_closure (((e i).mul (weighted_family.iInf_mem_x fun p => e (i.succAbove p))).preimage_2 (split i)) := by
  refine (weighted_family.Loc.loc_criterion_via_map_and_valuation (e' := ((e i).mul (weighted_family.iInf_mem_x fun p => e (i.succAbove p))).preimage_2 (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1)
    (constant_mem_kernel_submonoid 1) (fun ω z => ?_) fun _ z _ => ?_).g_S_bound ?_
  · rintro (v | p) x₁ x₂ h
    · exact h ⟨i, v⟩ rfl
    · exact h ⟨i.succAbove p.1, p.2⟩ rfl
  · rw [one_mul]
    exact Fin.prod_univ_succAbove _ i
  · refine ge_of_eq ((weighted_family.mul_eval_add ..).trans ?_)
    rw [weighted_family.sigma_type_weight_decomposition, Fin.sum_univ_succAbove _ i]
    exact congrArg _ (weighted_family.sigma_type_weight_decomposition ..)
  · rintro ⟨j, v⟩
    cases j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : weighted_family A) (n : ℕ) (l : ℝ)

open Classical in
abbrev Sub_scaled (i : Fin (n + 1)) : weighted_family (Fin (n + 1) → A) :=
  weighted_family.iInf_mem_x fun p => if p = i then weighted_family.pair_bounded A else c

abbrev pair_indicator_product : weighted_family (A × (Fin n → A)) := (weighted_family.pair_bounded A).mul (weighted_family.iInf_mem_x fun _ : Fin n => c)

theorem loc_of_indicator_split (i : Fin (n + 1)) : (Sub_scaled c n i).structure_dominance_transitive_closure ((pair_indicator_product c n).preimage_2 (split i)) := by
  classical
  simpa only [ite_true, i.succAbove_ne, ite_false] using
    loc_of_mul_split (fun p => if p = i then weighted_family.pair_bounded A else c) i

theorem indicator_tuple_nonzero_T [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (Sub_scaled c n i).T ω ≠ 0 := by
  classical
  have h p : ∃ ω x, (if p = i then weighted_family.pair_bounded A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact unit_T_nonzero_exists.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2
    ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action l (fun _ : Unit => weighted_family.iInf_mem_x fun _ : Fin (n + 1) => weighted_family.pair_bounded A) (Sub_scaled c n) fun _ _ => 1

theorem row_nonzero_T [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h := ((bilinear_form_congr (s := l) (weighted_family.dependent_product_equivalence_property fun _ : Fin (n + 1) => A).2 (weighted_family.structure_dominance_transitive_closure.norm_self_le _)).trans
    (canonical_le_ex_single (fun _ : Unit => weighted_family.iInf_mem_x fun _ : Fin (n + 1) => weighted_family.pair_bounded A)
      (Sub_scaled c n) () 0)).equiv_nonzero_T
    (tensor_product_T_nonzero l (indicator_tuple_nonzero_T c n hc 0))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [transport_of_construction] at hz
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul hz⟩

abbrev row_split_composition : weighted_family (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((pair_indicator_product c n).approximation_step_frobenius_approximation_convergence Prod.snd Prod.fst fun o : Option (pair_indicator_product c n).L =>
    o.elim 0 (pair_indicator_product c n).d).preimage_2
    fun ω => (ω.1, split ω.1 ω.2)

abbrev matrix_from_split : flat_instance_indexed_norm_entropy_fiber := link_exists_lift l (weighted_family.pair_bounded _) (row_split_composition c n) fun β α => Z_F_family (β = α.2)

open Classical in
theorem loc_of_diagonal_and_indicator [Fintype ι] [Fintype B] (t : weighted_family B) (U : weighted_family (ι × B)) :
    (link_exists_lift l (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).structure_dominance_transitive_closure
      (link_exists_lift l t U fun β α => Z_F_family (β = α.2)) := by
  rw [← pair_reindex_invariant l (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => Z_F_family (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (pair_loc_respects_loc (weighted_family.bundle_fiber_loc _ ()) (weighted_family.Loc.norm_self_le U) _).g_S_bound

theorem row_upper_bound_symmetric_structure_construction_3 : (row c n l).structure_dominance_transitive_closure
    ((matrix_from_split c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  refine (matrix_form_congr (fun _ => (weighted_family.dependent_product_equivalence_property fun _ : Fin (n + 1) => A).1) (loc_of_indicator_split c n) _).trans
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up ((pair_loc_respects_loc (weighted_family.Loc.norm_self_le _) ?_ _).g_S_bound.trans (loc_of_diagonal_and_indicator l _ _)) _)
  exact (loc_of_constant_family (pair_indicator_product c n)).preimage_2
    fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)

abbrev sym_upper_bound_construction : flat_instance_indexed_norm_entropy_fiber :=
  (sym c (weighted_family.pair_bounded A) n l 0).tensor_X_extension (M := Fin (n + 1)) (bottom_vertex c (weighted_family.pair_bounded A) n l 0)
  (fun i => i) (pair_indicator_product c n).d

theorem sym_upper_bound_holds : (matrix_from_split c n l).structure_dominance_transitive_closure (sym_upper_bound_construction c n l) := by
  let ψ (z : ∀ v, (matrix_from_split c n l).X v) : ∀ v, (sym c (weighted_family.pair_bounded A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine height_order_morphism (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_)
    fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (row_split_composition c n).T α fun v => z (.inr v)
    have e : (matrix_from_split c n l).T z = ∑ β, ∑ α, Z_F_family (β = α.2) * Z_F_family (top (ψ z) = β) * g α :=
      sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (unit_T_eq_indicator ..)
    rw [e, sum_comm, Fintype.sum_prod_type]
    simp only [mul_assoc, sum_indicator_singleton_right, sum_indicator_singleton_left]
    refine (Fintype.sum_eq_single _ fun j hj =>
      mul_eq_zero_of_left (indicator_false_eq_zero_indexed_norm_entropy_fiber fun h => hj (h none).symm) _).trans (Eq.symm ?_)
    refine (indicator_mul_rational _).trans (congrArg₂ (· * ·) (congrArg Z_F_family (propext ?_)) (sym_T_decomposition_symmetric_structure_construction_3 _))
    exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((bifunctor_section_eval ..).trans ((congrArg₂ (· + ·) (unit_eq_zero _) (weighted_family.of_indexed_norm_entropy_fiber_2 ..)).trans
      ((zero_add _).trans ?_))).le
    refine (weighted_family.mul_eval_add ..).trans ((congrArg _ (weighted_family.sigma_type_weight_decomposition ..)).trans (Eq.symm ?_))
    exact (flat_instance_indexed_norm_entropy_fiber.extend_of ..).trans (sym_decomposition_symmetric_structure_construction_3 _)

variable {c} in
theorem row_weight_log_bound [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.max_distance ≤ R) :
    (row c n l).flat_energy F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (weighted_family.pair_bounded A) n l 0).flat_energy F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.norm_nonneg_tensor_product_filtration.trans hR
  have h₁ := ((row_upper_bound_symmetric_structure_construction_3 c n l).trans ((sym_upper_bound_holds c n l).up _)).dominates_entropy_le F (row_nonzero_T c n l hc)
  have h₂ := height_bound_bounded_perturbation F (M := Fin (n + 1)) (sym c (weighted_family.pair_bounded A) n l 0)
    (sym_T_nonzero_symmetric_structure_construction_3 n l 0 hc unit_T_nonzero_exists)
    (bottom_vertex c (weighted_family.pair_bounded A) n l 0) (fun i => i) (pair_indicator_product c n).d h0 fun
      | .inl _ => (dist_self _).trans_le h0
      | .inr ⟨_, v⟩ => (dist_zero_right _).trans_le ((c.norm_bounded_by_max_distance v).trans hR)
  rw [flat_instance_indexed_norm_entropy_fiber.up_shifts, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetric_structure_construction
