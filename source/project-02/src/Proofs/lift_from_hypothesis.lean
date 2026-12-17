import Proofs.residue_valuation_evaluation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Module IsLocalRing residue_map_valuation_evaluation
open scoped Classical

theorem lift_on_of (h : exact_property_structure) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS main_implication_20 hd y hy
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, hV, -, -⟩ := h.basic K L W hW
  have choice_lower_bound : ∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, total_coeff_degree, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, h_deformation, hind, hmem⟩ := h.lattice K L W hW f ν.tr (bounded_element_submodule c.D) inferInstance
  have he : ∀ i, e i ∈ bounded_element_submodule c.D ∧ ∀ V ∈ relevant_valuations_set W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.consistency fun V => V.subgroup_map (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.1.subgroup_map (c.t (b.center_subring f)) ≠ 0 := fun b hb =>
    b.1.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.center_subring f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.center_subring f = O ∧ σ.center_subring f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (main_implication_20 _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ h_tau_exists_2 σ sigma_commutes_n h_pick_property h_ne_3 ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : relevant_valuations_set W f, bounded_element_submodule (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    gen_element_of_index_schanuel_main_existence (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : relevant_valuations_set W f => bounded_element_submodule (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (h_tau_exists_2 O) - val _ (sigma_commutes_n O)
  have ker : ∀ z (hz : c.consistency z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (h_tau_exists_2 O)) (ν.on _ (sigma_commutes_n O)) ((h_pick_property O).trans (h_ne_3 O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : tower_solution L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← h_pick_property, e, h_pick_property])
    have period_matrix_col0 : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have kronecker_delta_index : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : relevant_valuations_set W f, ∃ z ∈ bounded_element_submodule (c.E V.1), ∀ P ∈ fiber_of_p ν.N V.1,
        P.ev (z / V.1.subgroup_map (c.t (tower_solution.center_subring ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [kronecker_delta_index _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.valuation_residue_unique (by simp)
      · exact local_variable_finite_range h.construct_jacket_instance _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (primes_fiber_cardinality ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (h_tau_exists_2 O)⟩ (τ O).2 (fiber_preimage_membership.2 (h_tau_exists_2 O))
    have e2 := hw ⟨_, ν.on _ (sigma_commutes_n O)⟩ (σ O).2 (fiber_preimage_membership.2 (sigma_commutes_n O))
    have eval_one_neg_three_sum_twelve := kronecker_delta_index (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← h_pick_property, e, h_ne_3])])
    exact (congrArg₂ (· - ·) (e1.trans (period_matrix_col0 O)) (e2.trans eval_one_neg_three_sum_twelve)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.center_subring f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.center_subring f := ⟨b.center_subring f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (h_tau_exists_2 O)) (ν.on _ (sigma_commutes_n O)) ((h_pick_property O).trans (h_ne_3 O).symm) (ne O)).2 b (ν.on b hb) (h_pick_property O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : relevant_valuations_set W f, bounded_element_submodule (c.E V.1)) ≤
      finrank K (bounded_element_submodule c.D) + Fintype.card (ν.N.image fun b => b.center_subring f) := by
    have e1 := degree_plus_one_le_val_plus_bound c.D
    have e2 := total_coeff_degree c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have eval_one_neg_three_sum_twelve : ∑ V : relevant_valuations_set W f, (2 * (bounded_dimension (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : relevant_valuations_set W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.construct_jacket_instance _ V.1.residue_field_of_lift).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold lifted_valuation.g at this
          omega
        · have := hd _ V.2 s
          unfold lifted_valuation.g counting_bound_axioms.count_in_N at this
          omega)
      unfold lifted_valuation.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at eval_one_neg_three_sum_twelve
    rw [finrank_pi_fintype]
    unfold bounded_dimension at e1 eval_one_neg_three_sum_twelve
    omega
  have := span_from_surjective_functional δ surj (fun i V => ⟨V.1.subgroup_map (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : relevant_valuations_set W f => (bounded_element_submodule (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : relevant_valuations_set W f => bounded_element_submodule (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := red_sum_integral V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end bounded_height_framework.filter_structure_shift_lift_convexity
