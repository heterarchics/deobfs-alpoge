module

public import Proofs.entropy_exponential_moment_bound
public import Proofs.split_config_measure_bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I I' J : Finset Nat_index_type} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset Nat_index_type) (b : κ → Tag (path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (onepoint_action 1 (fun k => (canonical_energy_state I j (b k).c).up (-(b k).h)) (fun i => (canonical_energy_state I j (a i).c).up (a i).h)
    m).ex F 1

theorem filter_le_atTop_delta_kernel_encoding : (big_theorem : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem scalar_mul_commutes_with_lift {A B : Type} (e : weighted_family A) (f : weighted_family B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [weighted_family.mul, weighted_family.up]; congr 1; ring

private theorem limit_from_scaled_inequality {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem val_tendsto_kronecker_extension (I' : Finset Nat_index_type) {b : κ → Tag (path_x Nat_index_type)}
    {a : ι → Tag (path_x Nat_index_type)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) big_theorem (𝓝 v)) :
    Tendsto (fun j => (onepoint_action 1
      (fun k : κ × Unit => ((canonical_energy_state I j (b k.1).c).mul (canonical_energy_state I' j .integrable_zero_2)).up (-(b k.1).h))
      (fun i : ι × Unit => ((canonical_energy_state I j (a i.1).c).mul (canonical_energy_state I' j .integrable_zero_2)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) big_theorem (𝓝 v) := by
  have fin_n_vector : ∀ {A : Type} (e : weighted_family A), 0 ≤ e.max_distance := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (canonical_energy_state I j (b k).c).max_distance := fun j => sum_nonneg fun _ _ => fin_n_vector _
  have s1 : ∀ j, 0 ≤ ∑ i, (canonical_energy_state I j (a i).c).max_distance := fun j => sum_nonneg fun _ _ => fin_n_vector _
  have hR := ((tendsto_finsetSum univ fun k _ => tendsto_norm_to_zero I (b k).c).add
    (tendsto_finsetSum univ fun i _ => tendsto_norm_to_zero I (a i).c)).mono_left filter_le_atTop_delta_kernel_encoding
  have bound_monotone_exponent : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (canonical_energy_state I j (b k).c).max_distance +
      ∑ i, (canonical_energy_state I j (a i).c).max_distance) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) big_theorem (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [scalar_mul_commutes_with_lift]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h bound_monotone_exponent ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono filter_le_atTop_delta_kernel_encoding] with j hj
    have := evaluation_continuity_factorization.omega_S_nonempty (le_of_max_le_left hj)
    have := evaluation_continuity_factorization.omega_S_nonempty (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := comparison_of_expressions_under_norm_bounds F one_pos (fun k => (canonical_energy_state I j (b k).c).up (-(b k).h))
      (fun i => (canonical_energy_state I j (a i).c).up (a i).h) m (fun _ : Unit => weighted_family.pair_bounded (evaluation_continuity_factorization I' j))
      (fun _ => weighted_family.pair_bounded _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (canonical_energy_state I j (b k).c).max_distance) (fun k _ => fin_n_vector _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (canonical_energy_state I j (a i).c).max_distance) (fun i _ => fin_n_vector _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (of_A_is_zero _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (of_A_is_zero _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [matrix_form_unit_reduction, bilinear_form_trivial_expectation F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun k => (weighted_family.structure_dominance_transitive_closure.identity_2 _).mul property_holds_for_default.2)
        (fun i => (weighted_family.structure_dominance_transitive_closure.identity_2 _).mul property_holds_for_default.2) _) one_pos)
    | exact (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun k => (weighted_family.structure_dominance_transitive_closure.identity_2 _).mul property_holds_for_default.1)
        (fun i => (weighted_family.structure_dominance_transitive_closure.identity_2 _).mul property_holds_for_default.1) _) one_pos).trans h2

private theorem val_limit_unique_disjoint_union (hd : Disjoint I I') {b : κ → Tag (path_x Nat_index_type)} {a : ι → Tag (path_x Nat_index_type)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) big_theorem (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) big_theorem (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => opaque_theorem_5 F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .integrable_zero_2), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .integrable_zero_2), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, constant_is_step_function I'⟩) (fun i => ⟨ha i.1, constant_is_step_function I'⟩) hη
  simp only [(add_zero_eq _).1] at hc
  have hq := val_tendsto_kronecker_extension I' h
  refine le_antisymm (limit_from_scaled_inequality fun η hη => ?_) (limit_from_scaled_inequality fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono filter_le_atTop_delta_kernel_encoding).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono filter_le_atTop_delta_kernel_encoding).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def restrict_or_default (I : Finset Nat_index_type) (x : path_x Nat_index_type) : path_x Nat_index_type := if is_valid_indexed_element I x then x else .integrable_zero_2

theorem witness_satisfies_support (I : Finset Nat_index_type) (x : path_x Nat_index_type) : is_valid_indexed_element I (restrict_or_default I x) := by
  unfold restrict_or_default; split_ifs with h
  exacts [h, constant_is_step_function I]

theorem restriction_fixes_unsupported {x : path_x Nat_index_type} (h : is_valid_indexed_element I x) : restrict_or_default I x = x := by
  simp [restrict_or_default, h]

structure has_limit_structure (F : Flat) (I : Finset Nat_index_type) (r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (restrict_or_default I) ∘ b) (Tag.map (restrict_or_default I) ∘ a) m) big_theorem (𝓝 (r.N b a m))

theorem exists_limit_for_flat (F : Flat) (I : Finset Nat_index_type) : ∃ r, has_limit_structure F I r ∧ r.good_shift_structure := by
  obtain ⟨r, hr, hs⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 F (big_theorem : Ultrafilter ℕ) one_pos (fun c j => canonical_energy_state I j (restrict_or_default I c))
    (fun c j => canonical_energy_state I j (restrict_or_default I c)) (fun c => (tendsto_norm_to_zero I _).mono_left filter_le_atTop_delta_kernel_encoding)
    (fun c => (tendsto_norm_to_zero I _).mono_left filter_le_atTop_delta_kernel_encoding)
    fun c r => (opaque_theorem_2 F (witness_satisfies_support I c) (witness_satisfies_support I r) one_pos).imp fun B hB => filter_le_atTop_delta_kernel_encoding hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem tag_map_id_on_supported {a : ι → Tag (path_x Nat_index_type)} (ha : ∀ i, is_valid_indexed_element I (a i).c) :
    Tag.map (restrict_or_default I) ∘ a = a :=
  funext fun i => Tag.ext (restriction_fixes_unsupported (ha i)) rfl

theorem has_limit_structure.limit_converges_to_c {r} (h : has_limit_structure F I r) {b : κ → Tag (path_x Nat_index_type)} {a : ι → Tag (path_x Nat_index_type)}
    (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) big_theorem (𝓝 (r.N b a m)) := by
  simpa only [tag_map_id_on_supported hb, tag_map_id_on_supported ha] using h.lim b a m

theorem has_limit_structure.limit_structure_subset_convergence {r} (h : has_limit_structure F J r) (left_kernel_of_one_minus_eps : I ⊆ J) {b : κ → Tag (path_x Nat_index_type)}
    {a : ι → Tag (path_x Nat_index_type)} (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) big_theorem (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := exists_limit_for_flat F I
  have hu := h.limit_converges_to_c (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => is_valid_indexed_element.mono (hb k.1) left_kernel_of_one_minus_eps) (fun i => is_valid_indexed_element.mono (ha i.1) left_kernel_of_one_minus_eps)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset left_kernel_of_one_minus_eps] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact matrix_norm_structure_indexed_norm_entropy_fiber.indep_family_reindex r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, val_limit_unique_disjoint_union disjoint_sdiff hb ha (h'.limit_converges_to_c hb ha m) hu]
  exact h'.limit_converges_to_c hb ha m

private theorem exists_stabilized_restriction (x : path_x Nat_index_type) :
    ∃ I x', is_valid_indexed_element I x' ∧ ∀ J, I ⊆ J → restrict_or_default J x = x' := by
  by_cases h : ∃ I, is_valid_indexed_element I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J left_kernel_of_one_minus_eps => restriction_fixes_unsupported (is_valid_indexed_element.mono hI left_kernel_of_one_minus_eps)⟩
  · exact ⟨∅, .integrable_zero_2, constant_is_step_function ∅, fun J _ => by simp [restrict_or_default, show ¬is_valid_indexed_element J x from fun left_kernel_of_one_minus_eps => h ⟨J, left_kernel_of_one_minus_eps⟩]⟩

private theorem limit_values_eventually_constant {r : Finset Nat_index_type → finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)}
    (h : ∀ J, has_limit_structure F J (r J)) (b : κ → Tag (path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose stable_restriction weighted_assignment_eval hb prime_bound using fun k => exists_stabilized_restriction (b k).c
  choose Ia xa ha idempotent_commutes_with_a using fun i => exists_stabilized_restriction (a i).c
  let I₀ := univ.biUnion stable_restriction ∪ univ.biUnion Ia
  have block_extract_lower_right : ∀ k, stable_restriction k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem stable_restriction (mem_univ k)).trans subset_union_left
  have property_B_monotone_in_R : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (path_x Nat_index_type) := fun k => ⟨weighted_assignment_eval k, (b k).h⟩
  let a' : ι → Tag (path_x Nat_index_type) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, is_valid_indexed_element I₀ (b' k).c := fun k => is_valid_indexed_element.mono (hb k) (block_extract_lower_right k)
  have ha' : ∀ i, is_valid_indexed_element I₀ (a' i).c := fun i => is_valid_indexed_element.mono (ha i) (property_B_monotone_in_R i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J left_kernel_of_one_minus_eps => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (restrict_or_default J) ∘ b = b' from funext fun k => Tag.ext (prime_bound k J ((block_extract_lower_right k).trans left_kernel_of_one_minus_eps)) rfl,
    show Tag.map (restrict_or_default J) ∘ a = a' from
      funext fun i => Tag.ext (idempotent_commutes_with_a i J ((property_B_monotone_in_R i).trans left_kernel_of_one_minus_eps)) rfl] at l1
  have choice_q_H_pi_bound := (h J).limit_converges_to_c (fun k => is_valid_indexed_element.mono (hb' k) left_kernel_of_one_minus_eps)
    (fun i => is_valid_indexed_element.mono (ha' i) left_kernel_of_one_minus_eps) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 choice_q_H_pi_bound).trans
    (tendsto_nhds_unique ((h J).limit_structure_subset_convergence left_kernel_of_one_minus_eps hb' ha' m) ((h I₀).limit_converges_to_c hb' ha' m)))

theorem exists_global_limit (F : Flat) : ∃ r, flat_limit_convergence_indexed_norm_entropy_fiber_3 F r ∧ r.good_shift_structure := by
  choose r hr hs using exists_limit_for_flat F
  let U := Ultrafilter.of (atTop : Filter (Finset Nat_index_type))
  have hU : (U : Filter (Finset Nat_index_type)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := matrix_norm_structure_indexed_norm_entropy_fiber.ultrafilter_limit_of_bounded_family U r fun b a => by
    obtain ⟨v, boolean_component_weight⟩ := limit_values_eventually_constant hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (boolean_component_weight.filter_mono hU).mono fun J left_kernel_of_one_minus_eps => by simp [matrix_norm_structure_indexed_norm_entropy_fiber.one_2, left_kernel_of_one_minus_eps]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type))
      (a : ι → Tag (path_x Nat_index_type)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, boolean_component_weight⟩ := limit_values_eventually_constant hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((boolean_component_weight.filter_mono hU).mono fun J left_kernel_of_one_minus_eps => left_kernel_of_one_minus_eps.symm))
    exact (boolean_component_weight.filter_mono hU).mono fun J left_kernel_of_one_minus_eps => left_kernel_of_one_minus_eps.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, left_kernel_of_one_minus_eps, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).limit_structure_subset_convergence left_kernel_of_one_minus_eps hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem limit_preserved_under_morphism {F F' : Flat} (hm : flat_second_coordinate_negation_equivalence F F') {r} (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r) :
    flat_limit_convergence_indexed_norm_entropy_fiber_3 F' r.swap_parity_below_bound := by
  intro I ι κ _ _ b a m hb ha
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  refine (h I (Tag.neg_2 ∘ a) (Tag.neg_2 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [matrix_form_duality hm]
  have triple_y_one_one_y_inv : ∀ (e : weighted_family (evaluation_continuity_factorization I j)) c, (e.up c).swap_parity_below_bound = e.swap_parity_below_bound.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.neg_2, neg_neg, triple_y_one_one_y_inv]
  exact le_antisymm
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun i => opaque_theorem_10.2.up le_rfl) (fun k => opaque_theorem_10.2.up le_rfl) _)
      one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun i => opaque_theorem_10.1.up le_rfl) (fun k => opaque_theorem_10.1.up le_rfl) _)
      one_pos)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
