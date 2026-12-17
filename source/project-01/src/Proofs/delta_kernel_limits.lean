module

public import Proofs.entropy_partition_encoding
public import Proofs.energy_measure_bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I I' J : Finset Nat_index_type} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset Nat_index_type) (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (onepoint_action 1 (fun k => (canonical_energy_state I j (b k).c).up (-(b k).h)) (fun i => (canonical_energy_state I j (a i).c).up (a i).h) m).ex F 1

theorem filter_le_atTop_delta_kernel_encoding : (preserved_under_map_commutation_under_algebra_map : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem scalar_mul_commutes_with_lift {A B : Type} (e : weighted_family A) (f : weighted_family B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [weighted_family.mul, weighted_family.up]
  congr 1
  ring

private theorem limit_inequality_delta_kernel_encoding {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendsto_kronecker_extension (I' : Finset Nat_index_type) {b : κ → Tag (path_2 Nat_index_type)} {a : ι → Tag (path_2 Nat_index_type)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) preserved_under_map_commutation_under_algebra_map (𝓝 v)) :
    Tendsto (fun j => (onepoint_action 1 (fun k : κ × Unit => ((canonical_energy_state I j (b k.1).c).mul (canonical_energy_state I' j .zero_2)).up (-(b k.1).h))
      (fun i : ι × Unit => ((canonical_energy_state I j (a i.1).c).mul (canonical_energy_state I' j .zero_2)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) preserved_under_map_commutation_under_algebra_map (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (canonical_energy_state I j (b k).c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz + ∑ i, (canonical_energy_state I j (a i).c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => opaque_theorem_17 I (b k).c).add
      (tendsto_finsetSum univ fun i _ => opaque_theorem_17 I (a i).c)
  have homogeneous_poly_norm_bound_variety_ideal_tools := h.mul ((((hR.mono_left filter_le_atTop_delta_kernel_encoding).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at homogeneous_poly_norm_bound_variety_ideal_tools
  have key : ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono filter_le_atTop_delta_kernel_encoding
  have both : ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ), _ := key.mono fun j hj => by
    have := evaluation_continuity_factorization.tower_morphism_exists (max_le_iff.1 hj).1
    have := evaluation_continuity_factorization.tower_morphism_exists (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (canonical_energy_state I j (b k).c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := sum_nonneg fun _ _ => weighted_family.norm_nonneg_tensor_product_filtration _
    have ha : 0 ≤ ∑ i, (canonical_energy_state I j (a i).c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := sum_nonneg fun _ _ => weighted_family.norm_nonneg_tensor_product_filtration _
    have hp : (weighted_family.delta_family (evaluation_continuity_factorization I' j)).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R j := (trivial_entropy_is_zero _).trans_le (add_nonneg hb ha)
    have H := tensor_product_exponent_bound F (s := 1) (R := R j) one_pos (fun k => (canonical_energy_state I j (b k).c).up (-(b k).h))
      (fun i => (canonical_energy_state I j (a i).c).up (a i).h) m (fun _ : Unit => weighted_family.delta_family (evaluation_continuity_factorization I' j))
      (fun _ : Unit => weighted_family.delta_family _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (canonical_energy_state I j (b k).c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) (fun _ _ => weighted_family.norm_nonneg_tensor_product_filtration _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (canonical_energy_state I j (a i).c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) (fun _ _ => weighted_family.norm_nonneg_tensor_product_filtration _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [unit_reduces_to, ex_of_scaled_pair_eq_one F zero_le_one, mul_one] at H
    exact H
  simp only [scalar_mul_commutes_with_lift]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h homogeneous_poly_norm_bound_variety_ideal_tools (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => (weighted_family.structure_dominance_transitive_closure.Le_refl _).mul zero_element_is_zero.2)
      (fun _ => (weighted_family.structure_dominance_transitive_closure.Le_refl _).mul zero_element_is_zero.2) _) one_pos
  · exact flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => (weighted_family.structure_dominance_transitive_closure.Le_refl _).mul zero_element_is_zero.1)
      (fun _ => (weighted_family.structure_dominance_transitive_closure.Le_refl _).mul zero_element_is_zero.1) _) one_pos

private theorem limit_unique_disjoint_union (hd : Disjoint I I') {b : κ → Tag (path_2 Nat_index_type)} {a : ι → Tag (path_2 Nat_index_type)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) preserved_under_map_commutation_under_algebra_map (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) preserved_under_map_commutation_under_algebra_map (𝓝 v')) : v' = v := by
  have hQ := tendsto_kronecker_extension I' h
  have cover := fun η (hη : 1 < η) => (opaque_theorem_6 F hd (fun k : κ × Unit => ⟨((b k.1).c, .zero_2), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zero_2), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, zero_step_function I'⟩) (fun i => ⟨ha i.1, zero_step_function I'⟩) hη).filter_mono filter_le_atTop_delta_kernel_encoding
  simp only [(add_zero_right _).1] at cover
  exact le_antisymm
    (limit_inequality_delta_kernel_encoding fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (limit_inequality_delta_kernel_encoding fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def restrict_or_default (I : Finset Nat_index_type) (x : path_2 Nat_index_type) : path_2 Nat_index_type := if is_valid_indexed_element I x then x else .zero_2

theorem restrict_or_default_satisfies_predicate (I : Finset Nat_index_type) (x : path_2 Nat_index_type) : is_valid_indexed_element I (restrict_or_default I x) := by
  unfold restrict_or_default
  split_ifs with h
  exacts [h, zero_step_function I]

theorem restrict_or_default_identity {x : path_2 Nat_index_type} (h : is_valid_indexed_element I x) : restrict_or_default I x = x := by classical exact ite_eq_left h

structure has_limit_on_finset (F : Flat) (I : Finset Nat_index_type) (r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (restrict_or_default I) ∘ b) (Tag.map (restrict_or_default I) ∘ a) m) preserved_under_map_commutation_under_algebra_map (𝓝 (r.N b a m))

theorem exists_limit_function_on_finset (F : Flat) (I : Finset Nat_index_type) : ∃ r, has_limit_on_finset F I r ∧ r.good_shift_structure := by
  have hs : vanishing_weight_condition (preserved_under_map_commutation_under_algebra_map : Filter ℕ) fun c j => canonical_energy_state I j (restrict_or_default I c) := fun c =>
    (opaque_theorem_17 I _).mono_left filter_le_atTop_delta_kernel_encoding
  obtain ⟨r, hr, hr'⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 F preserved_under_map_commutation_under_algebra_map one_pos _ _ hs hs fun c k =>
    (opaque_theorem_3 F (restrict_or_default_satisfies_predicate I c) (restrict_or_default_satisfies_predicate I k) one_pos).imp fun _ h => h.filter_mono filter_le_atTop_delta_kernel_encoding
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem tag_map_identity_on_members {a : ι → Tag (path_2 Nat_index_type)} (ha : ∀ i, is_valid_indexed_element I (a i).c) : Tag.map (restrict_or_default I) ∘ a = a :=
  funext fun i => Tag.ext (restrict_or_default_identity (ha i)) rfl

theorem has_limit_on_finset.density_is_limit {r} (h : has_limit_on_finset F I r) {b : κ → Tag (path_2 Nat_index_type)} {a : ι → Tag (path_2 Nat_index_type)}
    (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) preserved_under_map_commutation_under_algebra_map (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [tag_map_identity_on_members hb, tag_map_identity_on_members ha] at this

theorem has_limit_on_finset.has_limit_on_finset_subset {r} (h : has_limit_on_finset F J r) (left_kernel_of_one_minus_eps : I ⊆ J) {b : κ → Tag (path_2 Nat_index_type)}
    {a : ι → Tag (path_2 Nat_index_type)} (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) preserved_under_map_commutation_under_algebra_map (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exists_limit_function_on_finset F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset left_kernel_of_one_minus_eps⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.density_is_limit (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono left_kernel_of_one_minus_eps) (fun i => (ha i.1).mono left_kernel_of_one_minus_eps) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.sum_option_equiv b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', limit_unique_disjoint_union hd hb ha (hr'.density_is_limit hb ha m) H]
  exact hr'.density_is_limit hb ha m

private theorem exists_stable_restriction (x : path_2 Nat_index_type) : ∃ I x', is_valid_indexed_element I x' ∧ ∀ J, I ⊆ J → restrict_or_default J x = x' := by
  by_cases h : ∃ I, is_valid_indexed_element I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J left_kernel_of_one_minus_eps => restrict_or_default_identity (h.mono left_kernel_of_one_minus_eps)⟩
  · classical
    exact ⟨∅, .zero_2, zero_step_function _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem limit_eventually_constant {r : Finset Nat_index_type → finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (h : ∀ J, has_limit_on_finset F J (r J))
    (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose stable_restriction weighted_assignment_eval hb hb' using fun k => exists_stable_restriction (b k).c
  choose Ia xa ha ha' using fun i => exists_stable_restriction (a i).c
  let I := univ.biUnion stable_restriction ∪ univ.biUnion Ia
  have pointwise_subset_of_family_eq : ∀ k, stable_restriction k ⊆ I := fun k => (subset_biUnion_of_mem stable_restriction (mem_univ k)).trans subset_union_left
  have multi_index_sub_add_single : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (path_2 Nat_index_type) := fun k => ⟨weighted_assignment_eval k, (b k).h⟩
  let a' : ι → Tag (path_2 Nat_index_type) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, is_valid_indexed_element I (b' k).c := fun k => (hb k).mono (pointwise_subset_of_family_eq k)
  have pa : ∀ i, is_valid_indexed_element I (a' i).c := fun i => (ha i).mono (multi_index_sub_add_single i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J left_kernel_of_one_minus_eps => NNReal.coe_injective ?_⟩
  have b_prime_decomposition : Tag.map (restrict_or_default J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((pointwise_subset_of_family_eq k).trans left_kernel_of_one_minus_eps)) rfl
  have a_prime_decomposition : Tag.map (restrict_or_default J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((multi_index_sub_add_single i).trans left_kernel_of_one_minus_eps)) rfl
  have h₁ := (h J).lim b a m
  rw [b_prime_decomposition, a_prime_decomposition] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).density_is_limit (fun k => (pb k).mono left_kernel_of_one_minus_eps) (fun i => (pa i).mono left_kernel_of_one_minus_eps) m)).trans
    (tendsto_nhds_unique ((h J).has_limit_on_finset_subset left_kernel_of_one_minus_eps pb pa m) ((h I).density_is_limit pb pa m))

theorem opaque_theorem_12 (F : Flat) : ∃ r, flat_limit_convergence_indexed_norm_entropy_fiber_2 F r ∧ r.good_shift_structure := by
  choose r hr hs using exists_limit_function_on_finset F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset Nat_index_type))
  obtain ⟨r', hr'⟩ := norm_structure_indexed_norm_entropy_fiber.ultrafilter_limit_exists_rmk_norm_duality (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, ratio_le_sum_cross⟩ := limit_eventually_constant hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (ratio_le_sum_cross.filter_mono h𝒰).mono fun J left_kernel_of_one_minus_eps => (congrArg NNReal.toReal left_kernel_of_one_minus_eps).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, ratio_le_sum_cross⟩ := limit_eventually_constant hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((ratio_le_sum_cross.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact ratio_le_sum_cross.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).has_limit_on_finset_subset h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem limit_function_transfer {F F' : Flat} (hm : flat_equivalence F F') {r} (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r) : flat_limit_convergence_indexed_norm_entropy_fiber_2 F' r.swap_2 := by
  intro I ι κ _ _ b a m hb ha
  rw [norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  refine (h I (Tag.int_neg_primrec ∘ a) (Tag.int_neg_primrec ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [ex_duality_transpose hm]
  simp only [Function.comp, Tag.int_neg_primrec, neg_neg]
  exact le_antisymm
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => eqv_reflexive.2.up le_rfl) (fun _ => eqv_reflexive.2.up le_rfl) _) one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => eqv_reflexive.1.up le_rfl) (fun _ => eqv_reflexive.1.up le_rfl) _) one_pos)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
