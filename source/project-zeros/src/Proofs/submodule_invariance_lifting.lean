module

public import Proofs.fixed_vector_inner_product_action
public import Proofs.submodule_lattice_preserve
public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : finite_strict_complete_distance.{0} K}

theorem factorization_through_injective_hom (j : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose s hs using h
  refine ⟨{ app := fun ι _ =>
              { toFun := s ι, map_sup' := fun A B => hj ι ?_, map_inf' := fun A B => hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            graded_component_homomorphism_compat := fun t A => hj _ ?_, reindex_t_app := fun t B => hj _ ?_ }, hs⟩
  iterate 4 simp only [hs, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3]
  · exact (hs _ _).trans (by rw [φ.graded_component_homomorphism_compat, j.graded_component_homomorphism_compat]; exact congrArg _ (hs _ A).symm)
  · exact (hs _ _).trans (by rw [φ.reindex_t_app, j.reindex_t_app]; exact congrArg _ (hs _ B).symm)

theorem invariant_submodule_lifting (a : group_action_on_matroid G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : group_action_on_matroid G (M.gen 𝒰)) (j : equivariant_morphism_structure a₀ a), j.hom = M.place_hom_to_valuation 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.place_hom_to_valuation 𝒰).app ι) :=
    fun ι _ => finite_strict_complete_distance.injective_from_compatible_nakayama _ (finite_strict_complete_distance.gen_nakayama_preserved M 𝒰)
  choose ψ e using fun g => factorization_through_injective_hom (M.place_hom_to_valuation 𝒰) inj ((a.hom g).comp (M.place_hom_to_valuation 𝒰))
    fun ι _ A => (finite_strict_complete_distance.range_char_membership M 𝒰).2
      (finite_strict_complete_distance.hom_maps_closure_to_closure (a.is_pow_of_succ g ι) (h g) ((finite_strict_complete_distance.range_char_membership M 𝒰).1 ⟨A, rfl⟩))
  simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3] at e
  refine ⟨{ hom := ψ, one := fun ι _ A => inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A => inj ι (by rw [e, a.mul, ← e g', ← e g])
            is_pow_of_succ := fun g ι _ S => by have := a.is_pow_of_succ g ι ((M.place_hom_to_valuation 𝒰).app ι S); rwa [← e] at this },
    ⟨M.place_hom_to_valuation 𝒰, fun ι _ S => finite_strict_complete_distance.gen_nakayama_preserved M 𝒰 S, fun g ι _ S => e g ι S⟩, rfl⟩

end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data

theorem full_equivalence_data.iterate_shift_by_k (j : equivariant_morphism_structure b a) (X : full_equivalence_data a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.to_module_map)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → X.H φ ∈ Set.range j.to_module_map) : ∃ Y : full_equivalence_data b, Eqv (Y.map_isometry_bounded_linear_combination_extremality_2 j) X := by
  have inj : Function.Injective j.to_module_map := (linear_map_is_isometry j.hom (j.is_pow_of_succ Unit)).injective
  have box : ∀ x y, j.to_module_map (x ⊞₂ y) = j.to_module_map x ⊞₂ j.to_module_map y := map_preserves_addition_matroid_filtration_valuation j.hom (j.is_pow_of_succ Unit)
  have inner_product_preserved : ∀ x y, inner_product_form (j.to_module_map x) (j.to_module_map y) = inner_product_form x y := preserves_inner_product j.hom (j.is_pow_of_succ Unit)
  have top_relation : ∀ {x y}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (j.to_module_map x) (j.to_module_map y) ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := map_preserves_relation_matroid_filtration_valuation j.hom (j.is_pow_of_succ Unit)
  have : Nonempty N.F := ⟨0⟩
  let F v := Function.invFun j.to_module_map (X.F v)
  let H φ := Function.invFun j.to_module_map (X.H φ)
  have local_system_index_fintype : ∀ v ≠ 0, j.to_module_map (F v) = X.F v := fun v boolean_component_weight => Function.invFun_eq (hF v boolean_component_weight)
  have scaled_k_pow8 : ∀ φ, is_nonzero_vanishing_eventually p φ → j.to_module_map (H φ) = X.H φ := fun φ hφ => Function.invFun_eq (hH φ hφ)
  have pair_zero_eq_encode_decode_state := local_system_index_fintype _ (basis_ne_zero_x 0)
  have f1 := local_system_index_fintype _ (basis_ne_zero_x 1)
  have h0 := scaled_k_pow8 _ (basis_vector_is_finite_support 0)
  have h1 := scaled_k_pow8 _ (basis_vector_is_finite_support 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
  have fin : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := ⟨fun h => by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn => by simp [show 0 ≠ n by omega, show 1 ≠ n by omega]⟩
  refine ⟨{ F := F, H := H, module_map_equiv := fun g d hd => inj ?_, module_map_eq := fun g φ hφ => inj ?_
            f_map_smul := fun c d hc => congrArg (Function.invFun j.to_module_map) (X.f_map_smul c d hc)
            h_map_smul := fun c φ hc => congrArg (Function.invFun j.to_module_map) (X.h_map_smul c φ hc)
            mean := ?_, top_relation := top_relation.1 (by rw [pair_zero_eq_encode_decode_state, h0]; exact X.top_relation)
            inner_product_zero := ?_, inner_product_zero_3 := ?_, orthogonality_eq := ?_, f_add_indep_swap := inj ?_, h_entropy_sum_eq := inj ?_ }, pair_zero_eq_encode_decode_state, h0⟩
  · rw [j.morphism_equivariance, local_system_index_fintype d hd, X.module_map_equiv g d hd, local_system_index_fintype _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  · rw [j.morphism_equivariance, scaled_k_pow8 φ hφ, X.module_map_eq g φ hφ]
    exact (scaled_k_pow8 _ (hφ.twist_by_subgroup_element g)).symm
  · have := X.mean
    rw [← pair_zero_eq_encode_decode_state] at this
    exact (preserves_valuation j.hom (j.is_pow_of_succ Unit) _).symm.trans this
  · rw [← inner_product_preserved, pair_zero_eq_encode_decode_state, f1]; exact X.inner_product_zero
  · rw [← inner_product_preserved, pair_zero_eq_encode_decode_state, h1]; exact X.inner_product_zero_3
  · rw [← inner_product_preserved, h0, h1]; exact X.orthogonality_eq
  · rw [box, box, local_system_index_fintype _ ne, pair_zero_eq_encode_decode_state, f1]; exact X.f_add_indep_swap
  · rw [box, box, scaled_k_pow8 _ fin, h0, h1]; exact X.h_entropy_sum_eq

variable {ι : Type}
def step_family (𝒢 : ι → full_equivalence_data a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, is_nonzero_vanishing_eventually p φ ∧ S = ((𝒢 i).H φ).step t}

theorem generated_submodule_invariance (𝒢 : ι → full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) :
    ∀ U ∈ step_family 𝒢, (a.hom g).app Unit U ∈ step_family 𝒢 := by
  rintro _ ⟨i, t, ⟨v, boolean_component_weight, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 boolean_component_weight,
      congrArg (fun x : M.F => x.step t) ((𝒢 i).module_map_equiv g v boolean_component_weight)⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.twist_by_subgroup_element g, congrArg (fun x : M.F => x.step t) ((𝒢 i).module_map_eq g φ hφ)⟩⟩

theorem refinement_of_generating_family (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (𝒢 : ι → full_equivalence_data O.a) :
    ∃ (h_valuation_subring_3 : equivariant_module K (eventually_basis_fixing_subgroup p)) (j : equivariant_morphism_structure h_valuation_subring_3.a O.a) (h_full_equiv : ι → full_equivalence_data h_valuation_subring_3.a),
      (∀ i, Eqv ((h_full_equiv i).map_isometry_bounded_linear_combination_extremality_2 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.sub_approximation_closure (step_family 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_valuation_subring_3.M.sub_approximation_closure {S | j.hom.app Unit S ∈ step_family 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := invariant_submodule_lifting O.a (step_family 𝒢) (generated_submodule_invariance 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.sub_approximation_closure (step_family 𝒢) Unit := by
    rw [hj]; exact finite_strict_complete_distance.cover_app_range_eq_cover_op
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ step_family 𝒢) → x ∈ Set.range j.to_module_map := fun x hx =>
    finite_strict_complete_distance.surjectivity_from_range_condition j.hom (j.is_pow_of_succ Unit) fun t => range ▸ finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_3 (.gen (hx t))
  choose h_full_equiv h_gen_iterate using fun i => full_equivalence_data.iterate_shift_by_k j (𝒢 i)
    (fun v boolean_component_weight => lift _ fun t => ⟨i, t, .inl ⟨v, boolean_component_weight, rfl⟩⟩)
    fun φ hφ => lift _ fun t => ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (step_family 𝒢), a₀, (isometry_preserves_probabilistic_independence_bounds_2 j.map_gen_x.tochain_transfer_class).symm.trans O.one⟩, j, h_full_equiv, h_gen_iterate,
    fun S => range ▸ ⟨S, rfl⟩, fun κ _ => ?_⟩
  rw [hj]
  exact finite_strict_complete_distance.gen_cover_at_unit_is_universal

theorem filter_eventually_generated_submodule {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 κ B) :
    ∀ᶠ n in l, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun n hn => .gen hn
  | bot => exact Eventually.of_forall fun n => .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn => hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn => hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn => hn.map t
  | comap t _ a => exact a.mono fun n hn => hn.comap t

variable {𝒢 : ι → full_equivalence_data a} {Y : full_equivalence_data a} (h : ∀ i, all_four_evals_vanish (𝒢 i) Y)
include h

theorem eventually_in_family_of_opens : ∀ U ∈ step_family 𝒢, ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, boolean_component_weight, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
    refine (h i).equiv_relation_F_H_pairing (basis_vector_is_finite_support n) (by simp) boolean_component_weight (.inl ?_) t
    by_contra hm
    exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  · filter_upwards [hφ.2] with n hn
    exact (h i).equiv_relation_H_H_pairing (basis_vector_is_finite_support n) (by simp) hφ (.inl hn) t

theorem fixed_point_satisfies_relation_at_zero {S : M.Sub Unit} (hS : S ∈ M.sub_approximation_closure (step_family 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f 0) (Y.h 0) S := by
  refine (relation_set_is_closed (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (filter_eventually_generated_submodule (𝒱 := fun n => {U | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (Y.f n) (Y.h n) U})
    (eventually_in_family_of_opens h) hB).exists
  have beta_r_times_V_b1_eq_M1_c_minus_a := finite_strict_complete_distance.relation_closed_under_generated_sub (Y.F_H_compatibility (basis_vector_is_finite_support n) (by simp)) (Y.F_d_vanishes (basis_ne_zero_x n))
    (fun U hU => hU) (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_3 hn)
  set g := swap_as_eventually_basis_fixing_element p 0 n
  have f : a.to_module_map g (Y.f n) = Y.f 0 := by rw [Y.module_map_equiv g _ (basis_ne_zero_x n)]; simp [g, swap_as_eventually_basis_fixing_element]
  have f' : a.to_module_map g (Y.h n) = Y.h 0 := by
    rw [Y.module_map_eq g _ (basis_vector_is_finite_support n)]; exact congrArg Y.H (by simp [g, swap_as_eventually_basis_fixing_element])
  have d := finite_strict_complete_distance.lattice_join_preservation (a.hom g) (a.is_pow_of_succ g Unit) S B
  rw [fix g] at d
  refine ⟨step_function_structure_entropy_decomposition_determinant.of_submodule ((a.hom g).app Unit B), ?_, ?_⟩
  · show inner_product_form _ (Y.f 0) + inner_product_form _ (Y.h 0) = 0
    rw [← f, ← f', ← isometry_commutes_with_inclusion (a.hom g) (a.is_pow_of_succ g Unit), group_action_on_matroid.to_module_map, preserves_inner_product, group_action_on_matroid.to_module_map, preserves_inner_product]
    exact beta_r_times_V_b1_eq_M1_c_minus_a
  · rw [← d, ← step_function_structure_entropy_decomposition_determinant.dist_sq_eq_inner] at hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

end entropy_decomposition_determinant.probabilistic_independence_bounds
