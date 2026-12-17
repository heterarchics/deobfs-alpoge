import Proofs.residue_fiber_evaluation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
namespace residue_field_linear_algebra
open valuation_derivation_degree.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem finsum_eq_finset_sum_residue_field_linear_algebra {M : Type} [AddCommMonoid M] [Fintype ↥(relevant_valuations_set W f)] (g : lifted_valuation L W → M) :
    ∑ᶠ V ∈ relevant_valuations_set W f, g V = ∑ V : ↥(relevant_valuations_set W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem finrank_pi_eq_sum_finrank {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def linear_map_pi_construction (c : tangent_data W f) : fiber_type_abbrev c →ₗ[ResidueField W] ((V : ↥(relevant_valuations_set W f)) → V.1.residue_field_of_lift) :=
  LinearMap.pi fun V => (bounded_element_submodule (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift]

theorem linear_independent_bound_by_finrank (c : tangent_data W f) (N : Finset (tower_solution L W)) (hN : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f)
    [Fintype ↥(relevant_valuations_set W f)] {n : ℕ} (y : Fin n → ∀ V : lifted_valuation L W, V.residue_field_of_lift) (hy : ∀ i, c.consistency (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : relevant_valuations_set W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((height_function_structure_valuation_module_main_theorems f N).comap (pi_residue_eval_linear_map c N hN)) := by
  let z : Fin n → fiber_type_abbrev c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (height_function_structure_valuation_module_main_theorems f N).comap (pi_residue_eval_linear_map c N hN) := fun i b b' e => by
    rw [pi_residue_eval_apply, pi_residue_eval_apply]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (linear_map_pi_construction c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((height_function_structure_valuation_module_main_theorems f N).comap (pi_residue_eval_linear_map c N hN))) :=
    LinearIndependent.of_comp ((height_function_structure_valuation_module_main_theorems f N).comap (pi_residue_eval_linear_map c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem degree_rank_inequality (left_kernel_of_one_minus_eps : combinatorial_structure_probabilistic_independence_bounds_2) (c : tangent_data W f) (N : Finset (tower_solution L W)) (hN : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f)
    [Fintype ↥(relevant_valuations_set W f)] (hd : ∀ V ∈ relevant_valuations_set W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((height_function_structure_valuation_module_main_theorems f N).comap (pi_residue_eval_linear_map c N hN)) : ℤ) + ∑ V : ↥(relevant_valuations_set W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(relevant_valuations_set W f), (c.E V.1).degree + (N.image fun b => b.center_subring f).card := by
  have hr : LinearMap.range (pi_residue_eval_linear_map c N hN) ⊔ height_function_structure_valuation_module_main_theorems f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine ev_range_eq_image left_kernel_of_one_minus_eps c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := fiber_card (pi_residue_eval_linear_map c N hN) (height_function_structure_valuation_module_main_theorems f N) hr
  have h2 := residue_submodule_rank_bound f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (fiber_type_abbrev c) = ∑ V : ↥(relevant_valuations_set W f), bounded_dimension (c.E V.1) :=
    finrank_pi_eq_sum_finrank (fun V : ↥(relevant_valuations_set W f) => ↥(bounded_element_submodule (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(relevant_valuations_set W f), bounded_dimension (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(relevant_valuations_set W f), (V.1.g - 1) =
      ∑ V : ↥(relevant_valuations_set W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = genus_2 (ResidueField W) V.1.residue_field_of_lift := rfl
    have := (left_kernel_of_one_minus_eps (ResidueField W) V.1.residue_field_of_lift).1 (c.E V.1) (by omega)
    omega
  omega

end residue_field_linear_algebra
open residue_field_linear_algebra valuation_derivation_degree.V Module IsLocalRing IntermediateField
open scoped Classical

theorem sections_property_implies_valuation_bound_and_surjectivity (h : sections_property_structure) : valuation_bound_and_surjectivity := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : lifted_valuation L W => (hV V).1
  have : Fintype ↥(relevant_valuations_set W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, apply_endomorphism_to_poly_coefficients, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ relevant_valuations_set W f, Transcendental (ResidueField W) (V.subgroup_map f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ relevant_valuations_set W f, (p.E V).degree = finrank (ResidueField W)⟮V.subgroup_map f⟯ V.residue_field_of_lift := fun V hm => by
    rw [pE V hm, transcendental_negative_degree (tr V hm)]
  have p1 : ∀ V ∈ relevant_valuations_set W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := transcendental_finite_dimensional_valuation_derivation_degree (tr V hm)
    exact_mod_cast finrank_pos
  have substitution_hom : ∑ V : ↥(relevant_valuations_set W f), (p.E V.1).degree = p.D.degree := by
    rw [apply_endomorphism_to_poly_coefficients, transcendental_negative_degree hf, ← hF, finsum_eq_finset_sum_residue_field_linear_algebra, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ relevant_valuations_set W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(relevant_valuations_set W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, lifted_derivation, lifted_point_value⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [lifted_point_value, map_add, map_zsmul, smul_eq_mul]
  have one_then_delta : d.D.degree = c.D.degree + n * p.D.degree := by rw [lifted_derivation, map_add, map_zsmul, smul_eq_mul]
  have h1 := degree_rank_inequality h.construct_jacket_instance d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, block_index_injection, e_image_finset⟩ := h.lattice K L W hW f hf (bounded_element_submodule d.D) inferInstance
  have he : ∀ i, span_over_subring W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := linear_independent_bound_by_finrank d N hN (fun i V => V.subgroup_map (e i))
    (fun i => ((hS d).2 (e i) ((e_image_finset _).1 (he i)).1 ((e_image_finset _).1 (he i)).2).2) block_index_injection
  have h3 := degree_plus_one_le_val_plus_bound d.D
  have h4 : ∑ V : ↥(relevant_valuations_set W f), (d.E V.1).degree =
      ∑ V : ↥(relevant_valuations_set W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← substitution_hom, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (bounded_dimension d.D : ℤ) ≤ finrank (ResidueField W) ((height_function_structure_valuation_module_main_theorems f N).comap (pi_residue_eval_linear_map d N hN)) := by exact_mod_cast h2
  rw [finsum_eq_finset_sum_residue_field_linear_algebra, finsum_eq_finset_sum_residue_field_linear_algebra]
  linarith

end bounded_height_framework.filter_structure_shift_lift_convexity
