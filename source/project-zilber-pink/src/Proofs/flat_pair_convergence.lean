module

public import Proofs.norm_pairing_relation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

variable {F F' : Flat} {I I' : Finset Nat_index_type} {r : finite_generation_bound (invariant_point_nearby I × invariant_point_nearby I') (invariant_point_nearby I × invariant_point_nearby I')}

abbrev flat_pair_convergence (F F' : Flat) (I I' : Finset Nat_index_type) (r : finite_generation_bound (invariant_point_nearby I × invariant_point_nearby I') (invariant_point_nearby I × invariant_point_nearby I')) :
    Prop :=
  asymptotic_convergence_condition F (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) 1 (fun c z => (flat_map_from_index F' I c.1 z).mul (flat_map_from_index F' I' c.2 z))
    (fun k z => (height_bind_le F I k.1 z).mul (height_bind_le F I' k.2 z)) r

theorem filter_product_mul {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, weighted_family (𝒜 σ)} {u' : C' → ∀ σ, weighted_family (ℬ σ)} (h : vanishing_weight_condition 𝒰 u) (h' : vanishing_weight_condition 𝒰 u') :
    vanishing_weight_condition 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [weighted_family.mul_weight_eq_max, max_self] using (h c.1).max (h' c.2)

theorem existence_of_relation (hm : flat_second_coordinate_negation_equivalence F F') (hF : F.diophantine_approximation_main_3) (hF' : F'.diophantine_approximation_main_3) (I I' : Finset Nat_index_type) :
    ∃ r, flat_pair_convergence F F' I I' r ∧ r.good_shift_structure :=
  ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 F iterated_ultrafilter_prod one_pos _ _ (filter_product_mul flat_map_from_index_satisfies_vanishing_weight flat_map_from_index_satisfies_vanishing_weight)
    (filter_product_mul filter_tendsto_left_case filter_tendsto_left_case) fun c k => by
      obtain ⟨B, hB⟩ := uniform_bound_along_filter hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := uniform_bound_along_filter hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [ex_mul_multiplicativity]
      exact mul_le_mul hz.1 hz.2 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..) ((flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..).trans hz.1)

theorem flat_pair_convergence.swap_parity_below_bound (hm : flat_second_coordinate_negation_equivalence F F') (h : flat_pair_convergence F F' I I' r) :
    flat_pair_convergence F' F I I' r.swap_parity_below_bound := by
  intro ι κ _ _ b a m
  have h' := asymptotic_convergence_condition.swap_parity_below_bound hm @h b a m
  simp only [involution_commutes_with_mul, first_component_eq_projection] at h'
  exact h'

theorem flat_pair_convergence.relation_eval_first_component (hF : F.diophantine_approximation_main_3) (h : flat_pair_convergence F F' I I' r) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x)
    (hσ : 0 < indexed_norm I x) (b : ℝ) (k : invariant_point_nearby I') :
    r.row_monotone_in_tag (embed_weighted_pair I x b, k) (extend_by_branch I path_x.integrable_zero_2, k) :=
  asymptotic_convergence_condition.relation_eval_first_component F one_pos @h filter_tendsto_left_case (.of_forall fun z => (zero_is_valid_truncated_gauge_approximation z).2)
    (by rw [extend_index_of_mem_right hx hσ]; exact eventually_ex_nonpos hF _) k

theorem flat_pair_convergence.relation_eval_second_component (hF : F.diophantine_approximation_main_3) (h : flat_pair_convergence F F' I I' r) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I' x)
    (hσ : 0 < indexed_norm I' x) (b : ℝ) (k : invariant_point_nearby I) :
    r.row_monotone_in_tag (k, embed_weighted_pair I' x b) (k, extend_by_branch I' path_x.integrable_zero_2) :=
  asymptotic_convergence_condition.relation_eval_second_component F one_pos @h filter_tendsto_left_case (.of_forall fun z => (zero_is_valid_truncated_gauge_approximation z).2)
    (by rw [extend_index_of_mem_right hx hσ]; exact eventually_ex_nonpos hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type)}
  {a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)}

def combined_sum_function (F : Flat) (I I' : Finset Nat_index_type) (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type))
    (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def product_sum_function (F : Flat) (I I' : Finset Nat_index_type) (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type))
    (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2)
  (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2)
include hb ha

theorem combined_sum_tendsto {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (h₀ : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r₀) :
    Tendsto (combined_sum_function F I I' b a m) big_theorem
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : path_x Nat_index_type × path_x Nat_index_type => p.1.add p.2) ∘ b)
    (Tag.map (fun p : path_x Nat_index_type × path_x Nat_index_type => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem flat_pair_convergence.product_sum_tendsto (h : flat_pair_convergence F F' I I' r) :
    Tendsto (fun z : ℕ × triple_nat => product_sum_function F I I' b a m z.2.2.2) iterated_ultrafilter_prod
      (𝓝 (r.N (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ b)
        (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => ex_respects_eqv_families one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, flat_map_eq_of_mem (hb k).1, flat_map_eq_of_mem (hb k).2]
    exact eqv_is_reflexive _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv_preserved_under_up (equivalence_product (flat_map_equiv_of_mem (ha i).1 z) (flat_map_equiv_of_mem (ha i).2 z)) _

theorem combined_vs_product_ratio_bound (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    combined_sum_function F I I' b a m j ≤ η * product_sum_function F I I' b a m j ∧
      product_sum_function F I I' b a m j ≤ η * combined_sum_function F I I' b a m j :=
  opaque_theorem_5 F hd b a m hb ha hη

theorem flat_pair_convergence.norm_equality_under_relation {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (h : flat_pair_convergence F F' I I' r)
    (h₀ : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ b) (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.product_sum_tendsto m hb ha
  have hY := (combined_sum_tendsto m hb ha h₀).comp tendsto_third_coord_prod
  have homogeneous_form_eval_diophantine_approximation_main_2 := fun {η : ℝ} (hη : 1 < η) =>
    tendsto_snd_snd_snd_atTop_prod.eventually (combined_vs_product_ratio_bound (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((homogeneous_form_eval_diophantine_approximation_main_2 hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((homogeneous_form_eval_diophantine_approximation_main_2 hη).mono fun _ h => h.1)

end cover

theorem mirror_pair_structure.flat_partition_nonempty {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (S : mirror_pair_structure F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (product_extension_data r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := existence_positive_radius S.mirror S.of_constant_weight S.diophantine_main I
  obtain ⟨r₂, h₂, s₂⟩ := existence_positive_radius S.mirror S.of_constant_weight S.diophantine_main I'
  obtain ⟨r, h, s⟩ := existence_of_relation S.mirror S.of_constant_weight S.diophantine_main I I'
  have kernel_nonzero : ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)),
      Nonempty (evaluation_continuity_factorization I z.2.2.2) ∧ Nonempty (evaluation_continuity_factorization I' z.2.2.2) :=
    ((eventually_card_le_third_coord I).and (eventually_card_le_third_coord I')).mono fun _ h =>
      ⟨evaluation_continuity_factorization.omega_S_nonempty h.1, evaluation_continuity_factorization.omega_S_nonempty h.2⟩
  exact ⟨{
    A := S.conditional_polynomial_piece h₁ s₁
    B := S.conditional_polynomial_piece h₂ s₂
    r := r
    integral_scaling_preserves_relation := s
    mul := asymptotic_convergence_condition.mul F one_pos @h₁ @h₂ @h flat_map_from_index_satisfies_vanishing_weight filter_tendsto_left_case flat_map_from_index_satisfies_vanishing_weight
      filter_tendsto_left_case kernel_nonzero
    agree := fun b a m hb ha => flat_pair_convergence.norm_equality_under_relation m hb ha @h S.flat_limit_conv hd
    pair_membership_transfer_submodule_rank_relation := fun x b u' hx hσ => matrix_norm_structure_indexed_norm_entropy_fiber.row_monotone_in_tag.convergence_implies_indexed_norm_entropy_fiber
      (flat_pair_convergence.relation_eval_first_component S.diophantine_main (flat_pair_convergence.swap_parity_below_bound S.mirror @h) hx hσ (-b) u')
    pair_with_fixed_second_component_in_relation := fun x b u hx hσ => matrix_norm_structure_indexed_norm_entropy_fiber.row_monotone_in_tag.convergence_implies_indexed_norm_entropy_fiber
      (flat_pair_convergence.relation_eval_second_component S.diophantine_main (flat_pair_convergence.swap_parity_below_bound S.mirror @h) hx hσ (-b) u)
    relation_eval_first_component := fun x b τ' hx hσ => flat_pair_convergence.relation_eval_first_component S.of_constant_weight @h hx hσ b τ'
    relation_eval_second_component := fun x b τ hx hσ => flat_pair_convergence.relation_eval_second_component S.of_constant_weight @h hx hσ b τ }⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
