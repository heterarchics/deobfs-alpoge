module

public import Proofs.chain_submodule_construction
public import Proofs.valuation_approximation_decomposition

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem stable_iff_mem_forall {S : M.Sub Unit} {u : Module.End K M.W} :
    S.filter_structure_shift_lift_convexity u ↔ ∀ w ∈ submodule_of_sub S, u w ∈ submodule_of_sub S :=
  ⟨fun h w hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem stable_iff_map_le {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} :
    S.filter_structure_shift_lift_convexity u.1 ↔ S.sub_map_by_endomorphism u ≤ S := by
  refine ⟨fun h y hy => ?_, fun h x hx => h (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hy
  exact h x hx
theorem compl_proj_kernel_char {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ submodule_of_sub P ↔ q w = w)
    (hq : ∀ w, q w ∈ submodule_of_sub P) (h : IsCompl P N) (hN : N.filter_structure_shift_lift_convexity q) (w : M.W) :
    w ∈ submodule_of_sub N ↔ q w = 0 := by
  have hN' := stable_iff_mem_forall.1 hN
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have := mem_inf_sub_unit_to_submodule_iff.2 ⟨hq w, hN' w hw⟩
    rw [h.inf_eq_bot] at this
    exact carrier_bot_iff_eq_zero.1 this
  · obtain ⟨a, ha, b, hb, rfl⟩ := carrier_sup_iff_sum_decomposition.1 (h.sup_eq_top ▸ carrier_top_is_universal w)
    rw [map_add, (hP a).1 ha] at hw
    rw [eq_neg_of_add_eq_zero_left hw]
    exact (submodule_of_sub N).add_mem ((submodule_of_sub N).neg_mem (hN' b hb)) hb
theorem commute_of_stable_compl {P N : M.Sub Unit} {q u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hq : q * q = q)
    (hP : ∀ w, w ∈ submodule_of_sub P ↔ q.1 w = w) (hN : ∀ w, w ∈ submodule_of_sub N ↔ q.1 w = 0) (h : P.filter_structure_shift_lift_convexity u.1)
    (h' : N.filter_structure_shift_lift_convexity u.1) :
    Commute u q := by
  have qq : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : q.1 (u.1 (q.1 w)) = u.1 (q.1 w) := (hP _).1 (stable_iff_mem_forall.1 h _ ((hP _).2 (qq w)))
  have h2 : q.1 (u.1 (w - q.1 w)) = 0 :=
    (hN _).1 (stable_iff_mem_forall.1 h' _ ((hN _).2 (by rw [map_sub, qq, sub_self])))
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm
private theorem stable_mul {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.filter_structure_shift_lift_convexity f)
    (hg : S.filter_structure_shift_lift_convexity g) : S.filter_structure_shift_lift_convexity (f * g) := fun x hx => hf _ (hg x hx)
private theorem stable_sub {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.filter_structure_shift_lift_convexity f)
    (hg : S.filter_structure_shift_lift_convexity g) : S.filter_structure_shift_lift_convexity (f - g) := fun x hx => S.1.sub_mem (hf x hx) (hg x hx)
private theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.filtration_singleton_eq_pr (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (k : I) : F.P {k} = F.pr k := by
  classical
  exact (Finset.sum_eq_single k (fun l _ hl => if_neg hl)
    (fun h => absurd (Finset.mem_univ k) h)).trans (if_pos (Set.mem_singleton k))
private theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.compl_complement_kernel (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (A : Set I) (w : M.W) :
    w ∈ submodule_of_sub (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw => orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.projection_zero_on_disjoint hw fun k hk hk' => hk hk', fun h0 =>
    orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.projection_zero_membership (A := Set.univ) (F.E_univ_eq_top ▸ carrier_top_is_universal w) h0 fun k _ hk => hk⟩
private theorem range_eq_of_fixed_point {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hu : u * u = u) {S : M.Sub Unit}
    (h : ∀ w, w ∈ submodule_of_sub S ↔ u.1 w = w) : matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism u ⊤ = S :=
  le_antisymm (injective_order fun w hw => (h w).2 ((carrier_idempotent_mul_top_iff hu).1 hw))
    (injective_order fun w hw => (carrier_idempotent_mul_top_iff hu).2 ((h w).1 hw))
private theorem exists_filtration_for_chain (c : matrix_step_filtration_foundations.pair_with_step_bound M) : ∃ F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Finset.Icc (-c.R : ℤ) c.R),
    (∀ m : ℤ, c.z.step m = F.E {k | m ≤ (k : ℤ)}) ∧
    (∀ m : ℤ, c.z'.step (-m) = F.E {k | (k : ℤ) ≤ m}) ∧ (∀ k, F.E {k} = span_power c k) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S → ∀ k, S.filter_structure_shift_lift_convexity (F.pr k).1 := by
  obtain ⟨π, idem, multidim_character_sum, sum, g_S_bound, hz, hz', transitive_via⟩ := c.idempotent_step_decomposition
  have zero : ∀ m ∉ Finset.Icc (-c.R : ℤ) c.R, π m = 0 := fun m hm => by
    rw [← mul_one (π m), ← sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => multidim_character_sum m i fun e => hm (e ▸ hi)
  let F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Finset.Icc (-c.R : ℤ) c.R) :=
    ⟨fun k => π k, fun k => idem k, fun k l h => multidim_character_sum k l fun e => h (Subtype.ext e),
      (Finset.sum_coe_sort (Finset.Icc _ _) π).trans sum⟩
  have one : ∀ k, F.E {k} = matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π k) ⊤ := fun k =>
    congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism · ⊤) (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.filtration_singleton_eq_pr F k)
  have sup : ∀ r : ℤ → Prop, ⨆ i, ⨆ (_ : r i), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π i) ⊤ = F.E {k | r k} := by
    refine fun r => le_antisymm (iSup₂_le fun i hi => ?_) (F.E_le_ack6 fun k hk => ?_)
    · by_cases hm : i ∈ Finset.Icc (-c.R : ℤ) c.R
      · rw [← one ⟨i, hm⟩]
        exact orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E_monotone fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi
      · rw [zero i hm]
        refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hx
        exact (F.E _).1.zero_mem
    · rw [one k]
      exact le_iSup₂_of_le (k : ℤ) hk le_rfl
  exact ⟨F, fun m => (hz m).trans (sup fun i => m ≤ i), fun m => (hz' m).trans (sup fun i => i ≤ m),
    fun k => (one k).trans (g_S_bound k), fun S hS k => stable_iff_map_le.2 ((transitive_via S).1 hS k)⟩
theorem step_compl (c : matrix_step_filtration_foundations.pair_with_step_bound M) (n : ℤ) :
    IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  obtain ⟨F, hz, hz', -, -⟩ := exists_filtration_for_chain c
  rw [hz, Int.cast_neg, hz']
  have : {k : Finset.Icc (-c.R : ℤ) c.R | (k : ℤ) ≤ n} =
      {k : Finset.Icc (-c.R : ℤ) c.R | n + 1 ≤ (k : ℤ)}ᶜ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
  rw [this]
  exact F.closure_compl_is_complement _
namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
private theorem compl_unique_central_idempotent_projection (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {B : Set I} {S : M.Sub Unit} (h : IsCompl (F.E B) S)
    (hS : ∀ A, S.filter_structure_shift_lift_convexity (F.p A)) : S = F.E Bᶜ := by
  refine le_antisymm (injective_order fun w hw => (compl_complement_kernel F B w).2 ?_) (injective_order fun w hw => ?_)
  · have := mem_inf_sub_unit_to_submodule_iff.2 ⟨F.p_mem_E B w, stable_iff_mem_forall.1 (hS B) w hw⟩
    rw [h.inf_eq_bot] at this
    exact carrier_bot_iff_eq_zero.1 this
  · obtain ⟨b, hb, s, hs, rfl⟩ := carrier_sup_iff_sum_decomposition.1 (h.sup_eq_top ▸ carrier_top_is_universal w)
    rw [← F.mem_E_iff_fixed_point.1 hw, map_add, projection_zero_on_disjoint (B := Bᶜ) hb fun k hk hk' => hk' hk, zero_add]
    exact stable_iff_mem_forall.1 (hS _) s hs
theorem filtration_of_chain_data (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {c : matrix_step_filtration_foundations.pair_with_step_bound M} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).filter_structure_shift_lift_convexity (F.p A)) : F.structure_lt_m c f := by
  intro a
  refine ⟨by rw [c.int.1 a, hz]; congr 1; ext k; simp only [Set.mem_setOf_eq, Int.ceil_le], ?_⟩
  have hc := step_compl c (-⌈a⌉)
  rw [neg_neg, hz] at hc
  rw [c.pair_snd_has_int_bound.1 a, compl_unique_central_idempotent_projection F hc (hz' _)]
  congr 1
  ext k
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, ← Int.cast_neg, ← Int.ceil_le]
  omega
theorem eq_union_by_fiber (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.common_eigenspace_of_embedding m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := fun w => F.p_finite_partition_sum m Set.univ w
  simp only [Set.univ_inter, central_proj_univ] at e
  refine le_antisymm (injective_order fun w hw => ?_) (injective_order fun w hw => ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn => ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  · have h1 := mem_inf_sub_unit_to_submodule_iff.2 ⟨hS (m k) w hw, F.p_mem_E _ w⟩
    rw [h k, ← E_inter_eq_inf] at h1
    exact sub_le_implies_sub_le (E_monotone fun l hl => by
      rw [Set.mem_setOf_eq, (show m l = m k from hl.2)]; exact hl.1) h1
  · have h1 := projection_range_preservation (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
      fun l hl hl' => ⟨(show m l = m k from hl') ▸ hl, hl'⟩
    rw [E_inter_eq_inf, ← h k] at h1
    exact (mem_inf_sub_unit_to_submodule_iff.1 h1).1
theorem stable_of_pr_stable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {S : M.Sub Unit} (h : ∀ k, S.filter_structure_shift_lift_convexity (F.pr k).1) (A : Set I) :
    S.filter_structure_shift_lift_convexity (F.p A) := by
  show S.filter_structure_shift_lift_convexity (F.P A).1
  refine Finset.sum_induction _ (fun u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra => S.filter_structure_shift_lift_convexity u.1)
    (fun u v hu boolean_component_weight x hx => S.1.add_mem (hu x hx) (boolean_component_weight x hx)) (fun x _ => S.1.zero_mem) fun k _ => ?_
  split_ifs
  exacts [h k, fun x _ => S.1.zero_mem]
theorem P_singleton_eq_pr_central_idempotent_projection_3 (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (k : I) : F.P {k} = F.pr k := filtration_singleton_eq_pr F k
def height_prod_le (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  multidim_character_sum q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.multidim_character_sum _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.multidim_character_sum _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem product_family_P_first_component (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h) (A : Set I) :
    (F.height_prod_le G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.P, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.height_prod_le, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact (Finset.sum_congr rfl fun l _ => if_pos hk).trans
      (by rw [← Finset.mul_sum, G.sum, mul_one])
  · exact Finset.sum_eq_zero fun l _ => if_neg hk
theorem product_family_P_second_component (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h) (B : Set J) :
    (F.height_prod_le G h).P {q | q.2 ∈ B} = G.P B := by
  classical
  simp only [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.P, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.height_prod_le, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact (Finset.sum_congr rfl fun k _ => if_pos hl).trans
      (by rw [← Finset.sum_mul, F.sum, one_mul])
  · exact Finset.sum_eq_zero fun k _ => if_neg hl
private theorem product_family_E_first_component (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h) (A : Set I) :
    (F.height_prod_le G h).E {q | q.1 ∈ A} = F.E A :=
  congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism · ⊤) (F.product_family_P_first_component G h A)
private theorem product_family_E_second_component (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h) (B : Set J) :
    (F.height_prod_le G h).E {q | q.2 ∈ B} = G.E B :=
  congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism · ⊤) (F.product_family_P_second_component G h B)
def telescoping_idempotent_family (Q : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  multidim_character_sum i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem telescoping_family_P_upper_set (Q : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (telescoping_idempotent_family Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  calc (telescoping_idempotent_family Q n h₀ hn mul).P {i | k ≤ i}
      = ∑ i : Fin n, (Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))) :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · have hi' : (k : ℕ) ≤ i := hi
            rw [max_eq_right hi', max_eq_right (by omega)]
            rfl
          · have hi' : ¬(k : ℕ) ≤ i := hi
            rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
    _ = Q k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))),
          Finset.sum_range_sub', max_eq_left (Nat.zero_le _), max_eq_right k.2.le, hn, sub_zero]
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition

theorem exists_approximation_with_small_disagreement (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (t : ℝ) :
    ∃ (q : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (y : M.F), q * q = q ∧ (∀ w, w ∈ submodule_of_sub (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ submodule_of_sub (y.step 0) ↔ q.1 w = 0) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate α α' y ∧
      (∀ u u', step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u' → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' α → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' α' → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y) ∧
      ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate α α' x → ∀ b, (x.step b).filter_structure_shift_lift_convexity q.1 := by
  obtain ⟨F, hz, hz', -, hS⟩ := exists_filtration_for_chain (choose_valuation_data p h 0 (-t) 1)
  refine ⟨F.P {k | 0 ≤ (k : ℤ)}, (choose_valuation_data p h 0 (-t) 1).z'.translate_step (-1),
    by rw [F.P_mul_eq_P_inter, Set.inter_self], fun w => ?_, fun w => ?_,
    fun a => (z_components_satisfy_approximation h 0 (-t) 1).2 _,
    fun u u' hu h₁ h₂ a => (both_components_related h 0 (-t) 1 hu h₁ h₂).2 _,
    fun x hx b => orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.stable_of_pr_stable F (hS _ (relation_preserved_under_construction_probabilistic_independence_bounds h 0 (-t) 1 hx b)) _⟩
  · rw [show α.step t = (choose_valuation_data p h 0 (-t) 1).z.step ((0 : ℤ) : ℝ) by rw [z_component_projection]; norm_num [trunc_id_of_bounded,
      step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.scale_one], hz]
    exact F.mem_E_iff_fixed_point
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, show (0 : ℝ) - -1 = -((-1 : ℤ) : ℝ) by norm_num, hz']
    refine (Iff.of_eq (congrArg (w ∈ submodule_of_sub ·) (congrArg F.E (Set.ext fun k => ?_)))).trans
      (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.compl_complement_kernel F _ w)
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
structure refined_local_solution_data (e : matrix_step_filtration_foundations.pair_with_step_bound M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I where
  m : I → ℤ
  a : I → ℝ
  m_leq_D_n : ∀ k, |m k| ≤ e.R
  action_closes_on_set : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  graded_piece_eq_inf_map : ∀ k, toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E {l | m l = m k} = span_power e (m k)
  transitive_via : ∀ n S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.sub_map_by_endomorphism (toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.P {l | m l = n}) ≤ S
  le : ∀ s, toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E {k | s ≤ a k} ≤ (α.is_rat_trunc ϱ).step s
  good : ∀ t ∈ Γ, toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E {k | t ≤ a k} = (α.is_rat_trunc ϱ).step t
  u_range_countable : ∀ x : M.F, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate α α' x → ∀ t A,
    (x.step t).filter_structure_shift_lift_convexity (toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p A)

theorem singleton_decomposition_exists (e : matrix_step_filtration_foundations.pair_with_step_bound M) : ∃ F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = span_power e k) ∧ ∀ k S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.filter_structure_shift_lift_convexity (F.pr k).1 := by
  obtain ⟨F, -, -, h, hS⟩ := exists_filtration_for_chain e
  exact ⟨F, h, fun k S hk => hS S hk k⟩
theorem approximation_finite_set (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ t, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (q t) ⊤ = (α.is_rat_trunc ϱ).step t) ∧
      (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧
      (∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate α α' x → ∀ t b, (x.step b).filter_structure_shift_lift_convexity (q t).1) ∧
      ∀ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α' →
        (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.filter_structure_shift_lift_convexity u.1) → ∀ t, Commute u (q t) := by
  choose Q y h_transpose_mul_inv hP hN hy h_eval_pair hQx using fun t => exists_approximation_with_small_disagreement p h t
  have mapped_G_satisfies_condition : ∀ s t, Commute (Q s) (Q t) := fun s t =>
    commute_of_stable_compl (h_transpose_mul_inv t) (hP t) (hN t) (hQx s α h.mirror_point_n t) (hQx s _ (hy t) 0)
  have L : ∀ s t, s ≤ t → Q s * Q t = Q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (hP s _).1 (sub_le_implies_sub_le (α.anti hst) ((hP t _).2
      (LinearMap.congr_fun (congrArg Subtype.val (h_transpose_mul_inv t)) w))))
  refine ⟨fun t => if t ≤ -(ϱ : ℝ) then 1 else if t ≤ ϱ then Q t else 0, fun t => ?_,
    fun t ht => if_pos ht,
    fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩ <;> dsimp only
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast]
    split_ifs
    · exact range_eq_of_fixed_point (mul_one 1) fun w => ⟨fun _ => rfl, fun _ => carrier_top_is_universal w⟩
    · exact range_eq_of_fixed_point (h_transpose_mul_inv t) (hP t)
    · refine range_eq_of_fixed_point (mul_zero 0) fun w => ?_
      rw [carrier_bot_iff_eq_zero]
      exact ⟨fun e => by subst e; exact map_zero _, fun e => e.symm⟩
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst]
      split_ifs <;> first | exact one_mul _ | exact mul_zero _ | exact L s t hst | skip
      all_goals (exfalso; linarith)
    · rw [max_eq_left hst]
      split_ifs <;> first | exact mul_one _ | exact zero_mul _ | skip
      all_goals first | exact (mapped_G_satisfies_condition s t).eq.trans (L t s hst) | skip
      all_goals (exfalso; linarith)
  · split_ifs
    exacts [fun z hz => hz, hQx t x hx b, fun z _ => (x.step b).1.zero_mem]
  · split_ifs
    exacts [Commute.one_right u, commute_of_stable_compl (h_transpose_mul_inv t) (hP t) (hN t) (hu _ (h₁ t))
      (hu _ (h_eval_pair t e.z e.z' e.weight_inverse_exists h₁ h₂ 0)), Commute.zero_right u]
theorem finite_discretization_of_multiplicative_family {q : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  have mem : ∀ s, s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ := by simp [hT]
  let f := T.orderEmbOfFin rfl
  obtain ⟨i₀, hi₀⟩ := (Finset.range_orderEmbOfFin T rfl).ge ((mem _).2 (.inl rfl))
  let Q : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := fun k => if hk : k < T.card then q (f ⟨k, hk⟩) else 0
  have quotient_submodule_mul_map : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij]
      by_cases hj : j < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hj), dif_pos hj, mul,
          max_eq_right (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hj, mul_zero]
    · rw [max_eq_left hij]
      by_cases hi : i < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hi), dif_pos hi, mul,
          max_eq_left (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hi, zero_mul]
  refine ⟨T.card, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescoping_idempotent_family Q T.card ?_ (by simp [Q]) quotient_submodule_mul_map, f, fun i => ?_,
    fun s hs => (Finset.range_orderEmbOfFin T rfl).ge ((mem s).2 (.inr hs)), fun i => ?_,
    fun i => ?_⟩
  · simp only [Q, dif_pos i₀.pos]
    exact one _ (by rw [← hi₀]; exact f.monotone (Nat.zero_le _))
  · rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact h.2
  · rw [show {j | f i ≤ f j} = {j | i ≤ j} from Set.ext fun j => f.le_iff_le, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescoping_family_P_upper_set]
    simp [Q]
  · by_cases hi : (i : ℕ) + 1 < T.card
    exacts [⟨f i, f ⟨i + 1, hi⟩, .inl (by simp [Q, hi, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescoping_idempotent_family])⟩,
      ⟨f i, f i, .inr (by simp [Q, hi, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescoping_idempotent_family])⟩]
theorem euclidean_realization_existence (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ : ℕ) (e : matrix_step_filtration_foundations.pair_with_step_bound M)
    (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α') {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (refined_local_solution_data e α α' ϱ Γ I) := by
  obtain ⟨F, hF, formally_smooth_2⟩ := singleton_decomposition_exists e
  obtain ⟨q, hq, one, mul, lift_matrix_invariance, comm⟩ := approximation_finite_set p h ϱ
  obtain ⟨N, G, t, h_n_exists_4, h_eval_zero_iff, eval_zero_iff, h_condition_2⟩ :=
    finite_discretization_of_multiplicative_family (ϱ := (ϱ : ℝ)) (Nat.cast_nonneg _) one mul hΓ
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l => by
    have hu := comm e _ h₁ h₂ (formally_smooth_2 k)
    obtain ⟨s, s', hl | hl⟩ := h_condition_2 l <;> rw [hl]
    exacts [(hu s).sub_right (hu s'), hu s]
  have hG : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate α α' x → ∀ s l, (x.step s).filter_structure_shift_lift_convexity (G.pr l).1 := fun x hx s l => by
    obtain ⟨r, r', hl | hl⟩ := h_condition_2 l <;> rw [hl]
    exacts [stable_sub (lift_matrix_invariance x hx r s) (lift_matrix_invariance x hx r' s), lift_matrix_invariance x hx r s]
  have hle : ∀ s, (F.height_prod_le G hc).E {k | s ≤ t k.2} ≤ (α.is_rat_trunc ϱ).step s := fun s =>
    (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.product_family_E_second_component F G hc {i | s ≤ t i}).trans_le (G.E_le_ack6 fun i hi =>
      ((orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E_monotone (F := G) (B := {j | t i ≤ t j}) fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact le_refl (t i)).trans_eq
        ((congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism · ⊤) (eval_zero_iff i)).trans (hq _))).trans ((α.is_rat_trunc ϱ).anti hi))
  refine ⟨Finset.Icc (-e.R : ℤ) e.R × Fin N, inferInstance, ⟨{
    toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition := F.height_prod_le G hc
    m := fun k => k.1
    a := fun k => t k.2
    m_leq_D_n := fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2)
    action_closes_on_set := fun k => h_n_exists_4 k.2
    graded_piece_eq_inf_map := fun k => (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.product_family_E_first_component F G hc {x | (x : ℤ) = k.1}).trans
      ((congrArg F.E (Set.ext fun x => Subtype.ext_iff.symm)).trans (hF k.1))
    transitive_via := fun n S hS =>
      (congrArg (S.sub_map_by_endomorphism · ≤ S) (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.product_family_P_first_component F G hc {x | (x : ℤ) = n})).mpr
      (stable_iff_map_le.1 (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.stable_of_pr_stable F (formally_smooth_2 · S hS) _))
    le := hle
    good := fun s hs => (hle s).antisymm (by
      show _ ≤ (F.height_prod_le G hc).E {q | q.2 ∈ {i | s ≤ t i}}
      rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.product_family_E_second_component, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast]
      split_ifs with h₃ h₄
      · exact (G.closure_full_set_is_top (A := {i | s ≤ t i}) fun i => h₃.trans (h_n_exists_4 i).1).ge
      · obtain ⟨i, rfl⟩ := h_eval_zero_iff s ⟨hs, (not_le.1 h₃).le, h₄⟩
        rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E, eval_zero_iff, hq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, if_neg h₃, if_pos h₄]
      · exact bot_le)
    u_range_countable := fun x hx hx' s A =>
      orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.stable_of_pr_stable _ (fun k => stable_mul (formally_smooth_2 k.1 _ (hx s)) (hG x hx' s k.2)) A }⟩⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
