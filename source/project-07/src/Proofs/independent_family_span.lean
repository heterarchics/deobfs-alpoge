module

public import Proofs.approximate_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
namespace conditional_lift_independence

section Flat
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def independent_family_independent_family_triangular_decomposition (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, convex_hull_like_set 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem finsum_empty_is_zero (u : σ → X) : box_finset_sum ∅ u = 0 := by simp [box_finset_sum]
theorem independent_family_singleton (a : σ) (u : σ → X) : box_finset_sum {a} u = u a := by simp [box_finset_sum]
theorem finsum_congr_probabilistic_independence_bounds (h : ∀ i ∈ s, u i = v i) : box_finset_sum s u = box_finset_sum s v := by
  rw [box_finset_sum, box_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem independent_family_independent_family_triangular_decomposition.mono (h : independent_family_independent_family_triangular_decomposition s u) (ht : t ⊆ s) : independent_family_independent_family_triangular_decomposition t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem independent_family_independent_family_triangular_decomposition.good_set_insert [DecidableEq σ] {a : σ} (h : independent_family_independent_family_triangular_decomposition (insert a s) u) (ha : a ∉ s) :
    box_finset_sum (insert a s) u = u a ⊞₂ box_finset_sum s u := h.elim fun _ h => finset_barycenter_insert h.1 ha h.2
theorem independent_family_independent_family_triangular_decomposition.erase [DecidableEq σ] {a : σ} (h : independent_family_independent_family_triangular_decomposition s u) (ha : a ∈ s) :
    box_finset_sum s u = u a ⊞₂ box_finset_sum (s.erase a) u := by
  rw [← independent_family_independent_family_triangular_decomposition.good_set_insert (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem independent_family_independent_family_triangular_decomposition.independent_family_erase_two [DecidableEq σ] {a b : σ} (h : independent_family_independent_family_triangular_decomposition s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    box_finset_sum s u = (u a ⊞₂ u b) ⊞₂ box_finset_sum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.shift_assoc (mem a ha) (mem b hb) (cone_structure_probabilistic_independence_bounds.box_finset_sum ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem independent_family_independent_family_triangular_decomposition.map {s : Finset τ} (e : τ ↪ σ) (h : independent_family_independent_family_triangular_decomposition (s.map e) u) : box_finset_sum (s.map e) u = box_finset_sum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, finsum_empty_is_zero, finsum_empty_is_zero]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [finset_barycenter_insert flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      finset_barycenter_insert (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem independent_family_independent_family_triangular_decomposition.coe (h : independent_family_independent_family_triangular_decomposition s u) : box_finset_sum s u = box_finset_sum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact independent_family_independent_family_triangular_decomposition.map _ (e.symm ▸ h)
theorem finsum_single_eq [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : box_finset_sum s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), midpoint_zero_left,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | kernel_nonzero
      · rw [List.map_cons, List.foldr_cons, zero l hb, infop_zero_right, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right kernel_nonzero, midpoint_zero_left, ih hl (by simpa [kernel_nonzero.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {σ Γ : Type} {Z : σ → product_finite_type → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem zero_is_nonzero_element : is_nonpositive_on_special_set (0 : W.M.F) := fun p _ => (inner_zero_right_normed_cone_structure_2 p).le
structure conjugate_pair (E : product_finite_type → Γ) (x x' : W.M.F) : Prop where
  phi_satisfies_property : is_nonpositive_on_special_set x
  nonpos_on_special : is_nonpositive_on_special_set x'
  box : is_nonpositive_on_special_set (x ⊞₂ x')
  fix : stabilizer_of_fixed_point E x
  fix' : stabilizer_of_fixed_point E x'
theorem conjugate_pair.symm {E : product_finite_type → Γ} {x x' : W.M.F} (h : conjugate_pair E x x') : conjugate_pair E x' x :=
  ⟨h.nonpos_on_special, h.phi_satisfies_property, add2_comm x x' ▸ h.box, h.fix', h.fix⟩
theorem conjugate_pair_zero {E : product_finite_type → Γ} {x : W.M.F} (h : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point E x) : conjugate_pair E x 0 :=
  ⟨h, zero_is_nonzero_element, by rwa [infop_zero_right], hx, (config_range_nonempty_closed E).1.zero⟩
theorem conjugate_pair_refl {E : product_finite_type → Γ} {x : W.M.F} (h : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point E x) : conjugate_pair E x x :=
  ⟨h, h, by simpa [← midpoint_smul_add] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem pi_conjugate_pair_of_members (morphism_evaluation_at_points : mutually_independent fun i : s => Z i) (hx : ∀ i ∈ s, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_fixed_point (Z i) (x i)) : independent_family_independent_family_triangular_decomposition s x :=
  let ⟨𝒦, flat, mem, _⟩ := exists_convex_set_containing_family morphism_evaluation_at_points (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem pi_conjugate_pair_sum_properties (morphism_evaluation_at_points : mutually_independent fun i : s => Z i) (hx : ∀ i ∈ s, conjugate_pair (Z i) (x i) (x' i)) :
    is_nonpositive_on_special_set (box_finset_sum s x) ∧ inner_product_form (box_finset_sum s x) (box_finset_sum s x') = ∑ i ∈ s, inner_product_form (x i) (x' i) ∧
      box_finset_sum s x ⊞₂ box_finset_sum s x' = box_finset_sum s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.Sub_prod morphism_evaluation_at_points.1
  obtain ⟨E, -, ind⟩ := exists_independent_surjective Unit loc
  have flat := fun i : s => cone_span_is_submonoid (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, is_nonpositive_on_special_set y ∧ stabilizer_of_fixed_point (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨preserved_under_nonneg_combination n n' n'' (fun p hp => ⟨n.inner_prod_null_atom (f.fixes_implies_periodic (morphism_evaluation_at_points.1 i)) hp, n'.inner_prod_null_atom (f'.fixes_implies_periodic (morphism_evaluation_at_points.1 i)) hp⟩) a b,
      (config_range_nonempty_closed _).1.box _ ((config_range_nonempty_closed _).1.smul a _ f) _ ((config_range_nonempty_closed _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := independent_sum_with_external_distance morphism_evaluation_at_points ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (config_range_nonempty_closed E).1.zero (config_range_nonempty_closed E).1.zero
  rw [(pi_conjugate_pair_of_members morphism_evaluation_at_points fun i hi => ⟨(hx i hi).phi_satisfies_property, (hx i hi).fix⟩).coe,
    (pi_conjugate_pair_of_members morphism_evaluation_at_points fun i hi => ⟨(hx i hi).nonpos_on_special, (hx i hi).fix'⟩).coe,
    (pi_conjugate_pair_of_members morphism_evaluation_at_points (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (config_range_nonempty_closed _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem pi_conjugate_pair_update_bilinear [DecidableEq σ] (morphism_evaluation_at_points : mutually_independent fun i : s => Z i) (hx : ∀ i ∈ s, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_fixed_point (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : conjugate_pair (Z a) (x a) y) : inner_product_form (box_finset_sum s x) y = inner_product_form (x a) y ∧
      box_finset_sum s x ⊞₂ y = box_finset_sum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := pi_conjugate_pair_sum_properties morphism_evaluation_at_points (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, conjugate_pair_zero (hx i hi).1 (hx i hi).2]
  rw [finsum_single_eq ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (finsum_congr_probabilistic_independence_bounds fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, inner_zero_left_normed_cone_structure_2], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], infop_zero_right _]

end conditional_lift_independence
end entropy_decomposition_determinant.probabilistic_independence_bounds
