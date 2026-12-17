import Proofs.pigeonhole_near_neighbor
import Proofs.valuation_adjoin_degree_bound

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing IntermediateField Module
open scoped Classical

namespace valuation_adjoin_degree_bounds
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : tangent_data W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  lifted_polynomial Q := by simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  closed b _ := by simp [place_type_measure_minkowski_constructions.to_fin_conversion, lifted_valuation.red_one_eq_one]

variable [IsAlgClosed K] [transcendence_cone_data K L] [CharZero K] (h : has_join_property) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem core_extension_existence (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (tower_solution L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ relevant_valuations_set W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → Flat x T b.ring.toSubring → Flat x T (b.center_subring f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩ := exists_near_neighbor_subset (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => valuation_eventually_max x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (matrix_divisibility_implies_subspace_preservation c hc).2.symm
  have poly_size_bound : ∀ c ∈ C, Transcendental K (z c) := fun c hc => transcendental_preserved_by hx (ne c hc)
  obtain ⟨f, hf, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 poly_size_bound)
  have j : ∀ V, V ∈ relevant_valuations_set W f ↔ ∃ c ∈ C, row_op_closed_property K V.V (z c) := fun V => by
    rw [aeval_ring_hom_transcendence_composite_result]; simp [relevant_valuations_set]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using exists_finset_characterizing_nonflat h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact flat_transfer_along_morphism h hq hf b (matrix_divisibility_implies_subspace_preservation c hc).1 m (j_cusp_form_discriminant_decay _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with row_op_closed_property K V.V (z c),
      (finrank (ResidueField W)⟮V.subgroup_map (z c)⟯ V.residue_field_of_lift : ℤ) := fun c hc => by
    have s : relevant_valuations_set W (z c) = ↑(fin.toFinset.filter fun V => row_op_closed_property K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← adjoin_equals_adjoin_x (a := a c) (ne c hc), ← (h.frame K L W hq _ (poly_size_bound c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => row_op_closed_property K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := shifted_cl_index _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact slice_pair h hq V a _ (fun c hc => ⟨c1 (sub hc), (matrix_divisibility_implies_subspace_preservation c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => four_element_fin_vector c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end valuation_adjoin_degree_bounds
open valuation_adjoin_degree_bounds

theorem hypothesis_implies_conclusion_valuation_ring_axioms (h : has_join_property) : valuation_independence_main_theorems := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := transcendence_cone_data.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.valuation_conductor_inequality K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := main_approximation_refined hx T
  have integral_fixed_point_structure : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := core_extension_existence h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at main_theorem_chain_2_main_implication_chains
  have main_theorem_chain_3_main_implication_chains := h.base_degree_dominates_2 K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ relevant_valuations_set W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at main_theorem_chain_3_main_implication_chains
  have up : ∀ U, weighted_homogeneous_support_condition W U → ¬ Flat x T U.toSubring → ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.center_subring f = center_subring W f U →
      b ∈ S := fun U hU n b exponential_size_bound product_le_exponential =>
    (s1 b).2 ⟨exponential_size_bound, fun c => n (Flat.mono (h.valuation_subring_set K L W hq f hf U hU).2.2.1 (product_le_exponential ▸ s2 b exponential_size_bound c))⟩
  obtain ⟨-, -, -, sl2_triple_module_conversion, etale_lifting⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.center_subring f = center_subring W f (core_K_indexed W P) := fun P hP => by
    obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := (h.efficient_chart_covering K L W hq f hf _ (etale_lifting P).1 ((etale_lifting P).2 f).1).1
    exact ⟨b, up _ (etale_lifting P).1 (nonflat_from_ordering_or_evaluation h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b exponential_size_bound product_le_exponential, product_le_exponential⟩
  obtain ⟨inj, N, n1, shift_two_2, degree_triple, square_cubic_bound⟩ := scaled_j S A (fun b => b.center_subring f) (fun P => center_subring W f (core_K_indexed W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (flat_from_uniqueness_and_nonflat_complement h hq hx hf b
      (fun b' exponential_size_bound product_le_exponential => by_contra fun d => c (.inl ⟨b', up _ (sl2_triple_module_conversion b).1 n b' exponential_size_bound product_le_exponential, d, product_le_exponential⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 double_poly_map using fun j => a1 _ (integral_fixed_point_structure j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, degree_triple,
    fun j c => square_cubic_bound _ c _ (integral_fixed_point_structure j) (double_poly_map j).symm,
    fun j j' c => hQ (inj (integral_fixed_point_structure j) (integral_fixed_point_structure j') ((double_poly_map j).symm.trans (c ▸ double_poly_map j'))), double_poly_map, by omega⟩⟩⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
