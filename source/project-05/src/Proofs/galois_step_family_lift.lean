module

public import Proofs.pairing_invariance_properties
public import Proofs.lattice_valuation_preservation
public import Proofs.submodule_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : finite_strict_complete_distance.{0} K}

theorem factorization_through_injective_morphism (j : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.hom_map_sup_hom_submodule_lattice_action_2, hf, hf, hf, φ.hom_map_sup_hom_submodule_lattice_action_2]
  · exact (hf ι _).trans (by rw [j.hom_map_inf_hom_submodule_lattice_action_2, φ.hom_map_inf_hom_submodule_lattice_action_2]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.hom_map_top_hom_submodule_lattice_action_2, φ.hom_map_top_hom_submodule_lattice_action_2])
  · exact (hf ι _).trans (by rw [j.hom_map_bot_hom_submodule_lattice_action_2, φ.hom_map_bot_hom_submodule_lattice_action_2])
  · exact (hf _ _).trans (by rw [j.graded_component_homomorphism_compat, φ.graded_component_homomorphism_compat]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.reindex_t_app, φ.reindex_t_app]; exact congrArg _ (hf _ A).symm)

theorem sub_object_factorization (a : group_action_on_matroid G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : group_action_on_matroid G (M.gen 𝒰)) (j : group_compatible_matroid_morphism a₀ a), j.hom = M.place_hom_to_valuation 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.place_hom_to_valuation 𝒰).app ι) :=
    fun ι _ => finite_strict_complete_distance.app_injective_matroid_filtration_valuation _ (M.compatible_with_gen 𝒰)
  choose ψ hψ using fun g => factorization_through_injective_morphism (M.place_hom_to_valuation 𝒰) inj ((a.hom g).comp (M.place_hom_to_valuation 𝒰)) fun ι _ A =>
    (M.mem_range_iff_mem 𝒰).2 (finite_strict_complete_distance.app_maps_closure_into_closure (a.log_cubed_bound g ι) (h g) ((M.mem_range_iff_mem 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.place_hom_to_valuation 𝒰, fun ι _ => M.compatible_with_gen 𝒰, hψ⟩, rfl⟩
  · rw [hψ, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, a.one]
  · rw [hψ, hψ, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, hψ, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, a.mul]
  · rw [← M.compatible_with_gen 𝒰, hψ, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, a.log_cubed_bound, M.compatible_with_gen]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data

theorem full_equivalence_data.ring_hom_factorization_derivation_valuation_restriction_tools_dup (j : group_compatible_matroid_morphism b a) (X : full_equivalence_data a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.to_module_map)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → X.H φ ∈ Set.range j.to_module_map) : ∃ Y : full_equivalence_data b, Eqv (Y.le_map_bounded_linear_combination_extremality_3 j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.to_module_map := (linear_map_is_isometry _ _).injective
  have lift_upper_half_plane : ∀ {v}, v ≠ 0 → j.to_module_map (Function.invFun j.to_module_map (X.F v)) = X.F v :=
    fun boolean_component_weight => Function.invFun_eq (hF _ boolean_component_weight)
  have d_n_times_sum_squared_plus_one : ∀ {φ}, is_nonzero_vanishing_eventually p φ → j.to_module_map (Function.invFun j.to_module_map (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.to_module_map (x ⊞₂ y) = j.to_module_map x ⊞₂ j.to_module_map y := isometry_preserves_addition_matroid_filtration_valuation _ _
  have inner_product_preserved : ∀ x y, inner_product_form x y = inner_product_form (j.to_module_map x) (j.to_module_map y) := fun x y => (preserves_distance_matroid_filtration_valuation _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
  have h_nonzero_vanishing_2 : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := by
    rw [← pairing_basis_elem, ← pairing_basis_elem, ← finsupp_to_linear_map_additive]
    exact nonzero_finsupp_maps_to_qualifying_linear_map e₀₁
  refine ⟨{ F v := Function.invFun j.to_module_map (X.F v)
            H φ := Function.invFun j.to_module_map (X.H φ)
            module_map_equiv g d hd := inj ?_
            module_map_eq g φ hφ := inj ?_
            F_nnreal_smul c d hc := by rw [X.F_nnreal_smul c d hc]
            H_nnreal_smul c φ hc := by rw [X.H_nnreal_smul c φ hc]
            mean := ?_
            H_dominates_image := (isometry_preserves_relation_iff j.hom (j.log_cubed_bound Unit)).1 ?_
            inner_product_zero := ?_
            inner_product_zero_2 := ?_
            orthogonality_eq := ?_
            f_add_d_shifts_under_independent_pair := inj ?_
            h_entropy_sum_eq := inj ?_ }, lift_upper_half_plane (basis_ne_zero_x 0), d_n_times_sum_squared_plus_one (dual_basis_finite_support 0)⟩
  · rw [j.iso_map_commutes_with_equiv, lift_upper_half_plane hd, lift_upper_half_plane (g.1.map_ne_zero_iff.2 hd), X.module_map_equiv g d hd]
  · rw [j.iso_map_commutes_with_equiv, d_n_times_sum_squared_plus_one hφ, d_n_times_sum_squared_plus_one (hφ.finite_support_shift g), X.module_map_eq g φ hφ]
  · exact (isometry_preserves_component j.hom (j.log_cubed_bound Unit) _).symm.trans ((congrArg step_function_structure_entropy_decomposition_determinant.step_mean (lift_upper_half_plane (basis_ne_zero_x 0))).trans X.mean)
  · exact (congrArg₂ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (lift_upper_half_plane (basis_ne_zero_x 0)) (d_n_times_sum_squared_plus_one (dual_basis_finite_support 0))).mpr X.H_dominates_image
  · rw [inner_product_preserved, lift_upper_half_plane (basis_ne_zero_x 0), lift_upper_half_plane (basis_ne_zero_x 1), X.inner_product_zero]
  · rw [inner_product_preserved, lift_upper_half_plane (basis_ne_zero_x 0), d_n_times_sum_squared_plus_one (dual_basis_finite_support 1), X.inner_product_zero_2]
  · rw [inner_product_preserved, d_n_times_sum_squared_plus_one (dual_basis_finite_support 0), d_n_times_sum_squared_plus_one (dual_basis_finite_support 1), X.orthogonality_eq]
  · rw [box, box, lift_upper_half_plane e₀₁, lift_upper_half_plane (basis_ne_zero_x 0), lift_upper_half_plane (basis_ne_zero_x 1), X.f_add_d_shifts_under_independent_pair]
  · rw [box, box, d_n_times_sum_squared_plus_one h_nonzero_vanishing_2, d_n_times_sum_squared_plus_one (dual_basis_finite_support 0), d_n_times_sum_squared_plus_one (dual_basis_finite_support 1), X.h_entropy_sum_eq]

variable {ι : Type}
def step_family (𝒢 : ι → full_equivalence_data a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, is_nonzero_vanishing_eventually p φ ∧ S = ((𝒢 i).H φ).step t}

theorem step_family_galois_invariant (𝒢 : ι → full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) : ∀ U ∈ step_family 𝒢, (a.hom g).app Unit U ∈ step_family 𝒢 := by
  rintro _ ⟨i, t, ⟨v, boolean_component_weight, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 boolean_component_weight, by rw [← (𝒢 i).module_map_equiv g v boolean_component_weight]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.finite_support_shift g, by rw [← (𝒢 i).module_map_eq g φ hφ]; rfl⟩⟩

theorem step_family_covering_existence (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (𝒢 : ι → full_equivalence_data O.a) :
    ∃ (h_valuation_subring_3 : equivariant_module K (eventually_basis_fixing_subgroup p)) (j : group_compatible_matroid_morphism h_valuation_subring_3.a O.a) (h_full_equiv : ι → full_equivalence_data h_valuation_subring_3.a), (∀ i, Eqv ((h_full_equiv i).le_map_bounded_linear_combination_extremality_3 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.approximable_set_matroid_filtration_valuation (step_family 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_valuation_subring_3.M.approximable_set_matroid_filtration_valuation {S | j.hom.app Unit S ∈ step_family 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := sub_object_factorization O.a (step_family 𝒢) (step_family_galois_invariant 𝒢)
  have mem : ∀ U ∈ step_family 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (finite_strict_complete_distance.mem_range_iff_mem _ _).2 (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 (.gen hU))
  choose h_full_equiv h_gen_iterate using fun i => (𝒢 i).ring_hom_factorization_derivation_valuation_restriction_tools_dup j
    (fun v boolean_component_weight => finite_strict_complete_distance.surjective_functor_on_range _ _ fun t => mem _ ⟨i, t, .inl ⟨v, boolean_component_weight, rfl⟩⟩)
    fun φ hφ => finite_strict_complete_distance.surjective_functor_on_range _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, h_full_equiv, h_gen_iterate, fun S => ?_, fun κ _ => finite_strict_complete_distance.gen_is_univ fun U hU => ?_⟩
  · rw [hj]
    exact (finite_strict_complete_distance.mem_range_iff_mem _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem filter_step_property_eventually {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 κ B) :
    ∀ᶠ n in l, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → full_equivalence_data a} {Y : full_equivalence_data a} (h : ∀ i, all_four_evals_vanish (𝒢 i) Y)
include h

theorem step_family_convergence : ∀ U ∈ step_family 𝒢, ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f n) (Y.h n) U := by
  have one : ∀ n, dual_eval_map p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, boolean_component_weight, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have tail_span : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact tail_span.mono fun n hn => (h i).equiv_f_v_orthogonality (dual_basis_finite_support n) (one n) boolean_component_weight (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).equiv_h_psi_orthogonality (dual_basis_finite_support n) (one n) hφ (.inl hn) t

theorem fixed_step_convergence {S : M.Sub Unit} (hS : S ∈ M.approximable_set_matroid_filtration_valuation (step_family 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.to_module_map g (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) = step_function_structure_entropy_decomposition_determinant.ite_one_zero S := fun g => (isometry_commutes_with_inclusion _ _ S).trans (by rw [fix])
  refine (congruence_set_is_closed _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (filter_step_property_eventually (𝒱 := fun n => {U | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f n) (Y.h n) U}) (step_family_convergence h) hB).exists
  have eval_with_bound : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f n) (Y.h n) B := finite_strict_complete_distance.equivalence_preserved_in_closure (Y.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support n) (by simp))
    (Y.f_d_valuation_zero (basis_ne_zero_x n)) (fun _ hU => hU) (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 hn)
  refine ⟨a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n)⁻¹ (step_function_structure_entropy_decomposition_determinant.ite_one_zero B), ?_, ?_⟩
  · have back : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n)⁻¹ (step_function_structure_entropy_decomposition_determinant.ite_one_zero B)) = step_function_structure_entropy_decomposition_determinant.ite_one_zero B := by
      rw [← group_action_on_matroid.action_map_mul, mul_inv_cancel, group_action_on_matroid.action_map_one]
    rwa [Set.mem_ofPred_eq, sieve_parameter_conditions, ← a.distance_invariant_under_action_scaled_grid_lattice (swap_as_eventually_basis_fixing_element p 0 n), ← a.distance_invariant_under_action_scaled_grid_lattice (swap_as_eventually_basis_fixing_element p 0 n) _ (Y.h 0), back, Y.swap_action_on_f,
      Y.swap_action_on_h]
  · rw [← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form] at hd
    rw [← fix' (swap_as_eventually_basis_fixing_element p 0 n)⁻¹]
    exact ((linear_map_is_isometry _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end entropy_decomposition_determinant.probabilistic_independence_bounds
