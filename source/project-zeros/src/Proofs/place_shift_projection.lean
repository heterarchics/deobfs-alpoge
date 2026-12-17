module

public import Proofs.le_act_box_mod_quotient
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.kernel_equivariance_local
public import Proofs.admissible_density_projection
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props
public import Proofs.transport_shift_bounds
public import Proofs.zmod_lift_independence
public import Proofs.entropy_sqrt_inequalities
public import Proofs.modular_lift_approximation

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operations

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

section separating_tuple
variable {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem symm_lo_eq_inl (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [root_continuity_and_factorization.lo]

theorem symm_up_eq_inl_zero (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [root_continuity_and_factorization.up]

theorem up_not_in_range (π : Pl) : ¬ e.is_lo (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [root_continuity_and_factorization.lo, root_continuity_and_factorization.up] at this

theorem lo_injective {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [root_continuity_and_factorization.lo] using this

variable {M : σ → ℕ}

theorem shift_at_lo (c : Pl → ℤ) (b : Box M) (π : Pl) :
    box_add_at_index e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [box_add_at_index, symm_lo_eq_inl]

theorem shift_trivial_outside_range (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.is_lo α) : box_add_at_index e 1 c b α = b α := by
  unfold box_add_at_index
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [root_continuity_and_factorization.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem shift_preserves_projection (c : Pl → ℤ) (b : Box M) : e.zero_at_special_indices (box_add_at_index e 1 c b) = e.zero_at_special_indices b := by
  funext α
  unfold root_continuity_and_factorization.zero_at_special_indices
  split_ifs with hα
  · rfl
  · exact shift_trivial_outside_range e c b hα

theorem box_shift_up (c : Pl → ℤ) (b : Box M) (π : Pl) : box_add_at_index e 1 c b (e.up π) = b (e.up π) :=
  shift_trivial_outside_range e c b (up_not_in_range e π)

theorem box_shift_zero (b : Box M) : box_add_at_index e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold box_add_at_index
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem box_shift_compose (c c' : Pl → ℤ) (b : Box M) :
    box_add_at_index e 1 c' (box_add_at_index e 1 c b) = box_add_at_index e 1 (c + c') b := by
  funext α
  unfold box_add_at_index
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end separating_tuple

section Step
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)
  {M m : σ → ℕ}

def shift_at_single_place (π : Pl) (infinite_place_coefficient_data : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  box_add_at_index e 1 (fun π' => if π' = π then infinite_place_coefficient_data (e.zero_at_special_indices b, e.zero_at_special_indices d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem box_shift_inverse_roundtrip (π : Pl) (infinite_place_coefficient_data : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    shift_at_single_place e π (fun c => -infinite_place_coefficient_data c) (shift_at_single_place e π infinite_place_coefficient_data b d) d = b := by
  unfold shift_at_single_place
  rw [shift_preserves_projection, box_shift_compose]
  convert box_shift_zero e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def box_shift_equiv (π : Pl) (infinite_place_coefficient_data : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (shift_at_single_place e π infinite_place_coefficient_data c.1 c.2, c.2)
  invFun c := (shift_at_single_place e π (fun c' => -infinite_place_coefficient_data c') c.1 c.2, c.2)
  left_inv c := by simp only [box_shift_inverse_roundtrip]
  right_inv c := by
    have := box_shift_inverse_roundtrip e π (fun c' => -infinite_place_coefficient_data c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem box_shift_preserves_independence [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : product_finite_type → Box M} {X : product_finite_type → Box m} (hBX : uniform_random_variable (shifted_pair B X)) (π : Pl)
    (infinite_place_coefficient_data : Box M × Box m → ℤ) : uniform_random_variable (shifted_pair (fun o => shift_at_single_place e π infinite_place_coefficient_data (B o) (X o)) X) :=
  uniform_random_variable.comp hBX (matrix_word_data.equiv_is_valid (box_shift_equiv e π infinite_place_coefficient_data))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem box_shift_at_lo_coordinate (π : Pl) (infinite_place_coefficient_data : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    shift_at_single_place e π infinite_place_coefficient_data b d (e.lo π) = b (e.lo π) + ((infinite_place_coefficient_data (e.zero_at_special_indices b, e.zero_at_special_indices d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [shift_at_single_place, shift_at_lo]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem box_shift_off_lo_coordinate (π : Pl) (infinite_place_coefficient_data : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    shift_at_single_place e π infinite_place_coefficient_data b d α = b α := by
  by_cases h : e.is_lo α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [shift_at_single_place, shift_at_lo, hπ]
  · exact shift_trivial_outside_range e _ b h

end Step

section binomial_reindexing_identity
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ₁ term_ptvhrw index_type : Type}

theorem filter_sum_rearrangement {Z₁ : product_finite_type → Γ₁} {combined_structural_conditions_analytic_coordinate_subalgebra : product_finite_type → term_ptvhrw} {global_reachable_set : product_finite_type → index_type} (hind : Indep Z₁ (shifted_pair combined_structural_conditions_analytic_coordinate_subalgebra global_reachable_set))
    (hbx : Indep combined_structural_conditions_analytic_coordinate_subalgebra global_reachable_set) {L C_valuation_submodule_constructions_2 pair_nb_condition y is_fourier_type : w.A.M.F} (place_ideal : is_nonpositive_on_special_set L) (fL : probabilistic_independence_bounds.stabilizer_of_coloring Z₁ L) (h_nonpos_2 : is_nonpositive_on_special_set C_valuation_submodule_constructions_2)
    (nonpos_on_special_12 : is_nonpositive_on_special_set pair_nb_condition) (h_nonpos_submodule : is_nonpositive_on_special_set (C_valuation_submodule_constructions_2 ⊞₂ pair_nb_condition)) (stabilizer_pair_nb : probabilistic_independence_bounds.stabilizer_of_coloring combined_structural_conditions_analytic_coordinate_subalgebra C_valuation_submodule_constructions_2) (stabilizer_pair_nb_2 : probabilistic_independence_bounds.stabilizer_of_coloring combined_structural_conditions_analytic_coordinate_subalgebra pair_nb_condition)
    (successor_x : probabilistic_independence_bounds.stabilizer_of_coloring global_reachable_set y) (h_stabilizer_34 : probabilistic_independence_bounds.stabilizer_of_coloring global_reachable_set is_fourier_type) :
    L ⊞₂ C_valuation_submodule_constructions_2 ⊞₂ pair_nb_condition ⊞₂ (y ⊞₂ is_fourier_type) = L ⊞₂ (pair_nb_condition ⊞₂ is_fourier_type) ⊞₂ (C_valuation_submodule_constructions_2 ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, probabilistic_independence_bounds.stabilizer_of_coloring combined_structural_conditions_analytic_coordinate_subalgebra v → probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair combined_structural_conditions_analytic_coordinate_subalgebra global_reachable_set) v := fun h =>
    stabilizer_of_coloring.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, probabilistic_independence_bounds.stabilizer_of_coloring global_reachable_set v → probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair combined_structural_conditions_analytic_coordinate_subalgebra global_reachable_set) v := fun h =>
    stabilizer_of_coloring.mono h fun _ _ hh => congrArg Prod.snd hh
  have tuple_x := (fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) (shifted_pair combined_structural_conditions_analytic_coordinate_subalgebra global_reachable_set)).1
  rw [← (dist_add_indep_eq hind place_ideal fL (fb stabilizer_pair_nb) (fb stabilizer_pair_nb_2)).2,
    ← (dist_add_indep_eq hind place_ideal fL (tuple_x.box _ (fb stabilizer_pair_nb) _ (fb stabilizer_pair_nb_2)) (tuple_x.box _ (fx successor_x) _ (fx h_stabilizer_34))).2,
    ← (pythagorean_indep_families hbx h_nonpos_2 nonpos_on_special_12 h_nonpos_submodule stabilizer_pair_nb stabilizer_pair_nb_2 successor_x h_stabilizer_34).2.2, op_commutativity (C_valuation_submodule_constructions_2 ⊞₂ y),
    (dist_add_indep_eq hind place_ideal fL (tuple_x.box _ (fb stabilizer_pair_nb_2) _ (fx h_stabilizer_34)) (tuple_x.box _ (fb stabilizer_pair_nb) _ (fx successor_x))).2]

end binomial_reindexing_identity

section section_3
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : root_continuity_and_factorization Pl h_pl_type σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem box_shift_distance_bound_box_shift_operations {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.field_sieve_data sc (M α) (st' α)) (y₀ : approximation_data_field_sieve_construction w (Box m))
    {B : product_finite_type → Box M} {X : product_finite_type → Box m} (hBX : uniform_random_variable (shifted_pair B X)) (π : Pl) (infinite_place_coefficient_data : Box M × Box m → ℤ)
    (hκ : ∀ c, |(infinite_place_coefficient_data c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (shifted_pair (fun o => e.zero_at_special_indices (B o)) (fun o => e.zero_at_special_indices (X o))) ≤ sc.G) :
    dist ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y B ⊞₂ (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X)
      ((perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_at_single_place e π infinite_place_coefficient_data (B o) (X o)) ⊞₂
        (perturbed_element_construction 1 e.zero_at_special_indices y₀).Y X) ≤
      50 * sc.e + 20 * entropy_growth_bound (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : product_finite_type → Box M := fun o => shift_at_single_place e π infinite_place_coefficient_data (B o) (X o) with hB'
  have hB'X : uniform_random_variable (shifted_pair B' X) := box_shift_preserves_independence e hBX π infinite_place_coefficient_data
  have hB : uniform_random_variable B := hBX.fst_2
  have hX : uniform_random_variable X := hBX.snd
  have hB' : uniform_random_variable B' := hB'X.fst_2
  let h_to_c_map : product_finite_type → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let zmod_assignment : product_finite_type → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have homogeneous_submodule_as_span : uniform_random_variable (shifted_pair (fun o => B o β) h_to_c_map) := uniform_random_variable.comp hBX (matrix_word_data.equiv_is_valid sp)
  have h_fun_eq_3 : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = h_to_c_map := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact box_shift_off_lo_coordinate e π infinite_place_coefficient_data (B o) (X o) γ.2
  have lin_indep_bound : uniform_random_variable (shifted_pair (fun o => B' o β) h_to_c_map) := by
    have := uniform_random_variable.comp hB'X (matrix_word_data.equiv_is_valid sp)
    rw [← h_fun_eq_3]
    exact this
  have hind : Indep (fun o => B o β) h_to_c_map := homogeneous_submodule_as_span.indep_2
  have aeval_injective : Indep (fun o => B' o β) h_to_c_map := lin_indep_bound.indep_2
  have h_nonneg_5 : uniform_random_variable (fun o => B o β) := homogeneous_submodule_as_span.fst_2
  have h_analytic_action_4 : uniform_random_variable (fun o => B' o β) := lin_indep_bound.fst_2
  have hBc := (indep_pi_iff (E := fun α o => B o α)).1 hB
  have h_coeff_val_bound := (indep_pi_iff (E := fun α o => B' o α)).1 hB'
  have hbx : Indep zmod_assignment X := Indep.mono hBX.indep_2 (fun ω ω' h => by simp only [zmod_assignment, h]) fun _ _ h => h
  have h_zero_at_special : measurable_wrt (fun o => e.zero_at_special_indices (B o)) zmod_assignment := by
    intro ω ω' h
    funext α
    unfold root_continuity_and_factorization.zero_at_special_indices
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have measurable_zero_2 : measurable_wrt (fun o => e.zero_at_special_indices (X o)) X := fun _ _ h => by simp only [h]
  have h_loc_composition : Loc (fun o => e.zero_at_special_indices (B o)) := hB.1.comp e.zero_at_special_indices
  have h_loc_2 : Loc (fun o => e.zero_at_special_indices (X o)) := hX.1.comp e.zero_at_special_indices
  have indep_composed : Indep (fun o => e.zero_at_special_indices (B o)) (fun o => e.zero_at_special_indices (X o)) :=
    Indep.mono hBX.indep_2 (fun _ _ h => by simp only [h]) measurable_zero_2
  have hW' : (fun o => e.zero_at_special_indices (B' o)) = fun o => e.zero_at_special_indices (B o) := funext fun o => shift_preserves_projection e _ _
  have noetherian_implies_local_constancy : measurable_wrt (shifted_pair (fun o => e.zero_at_special_indices (B o)) (fun o => e.zero_at_special_indices (X o))) h_to_c_map := by
    intro ω ω' h
    have h1 : zmod_assignment ω = zmod_assignment ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (h_zero_at_special ω ω' h1) (measurable_zero_2 ω ω' h2)
  have level3_fixes_c : ∀ α (hα : α ≠ β), probabilistic_independence_bounds.stabilizer_of_coloring zmod_assignment ((J' α).Y fun o => B o α) := fun α hα =>
    stabilizer_of_coloring.mono ((J' α).toapproximation_structure_field_sieve_construction.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have h_size_bound_5 : span_of_finset_pairwise (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      span_of_finset_pairwise (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold span_of_finset_pairwise
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => box_shift_off_lo_coordinate e π infinite_place_coefficient_data (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : product_finite_type → Box M), uniform_random_variable B₀ → span_of_finset_pairwise Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ span_of_finset_pairwise (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (indep_pi_iff (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).toapproximation_structure_field_sieve_construction.apply_satisfies w (hc.1 α), (J' α).toapproximation_structure_field_sieve_construction.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact independent_sum_insert hK (Finset.notMem_erase β _) fun i _ => hxK i
  set C_valuation_submodule_constructions_2 := span_of_finset_pairwise (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with x_v_pow_a
  have stabilizer_pair_nb : probabilistic_independence_bounds.stabilizer_of_coloring zmod_assignment C_valuation_submodule_constructions_2 := (fixed_set_of_cocycle_nonempty_closed zmod_assignment).1.span_of_finset_pairwise fun α hα => level3_fixes_c α (Finset.ne_of_mem_erase hα)
  have step_mean_zero_20 : step_function_structure_entropy_decomposition_determinant.step_mean C_valuation_submodule_constructions_2 = 0 :=
    product_vanishing_on_zero_factors _ _ fun α _ => (J' α).toapproximation_structure_field_sieve_construction.mean _ (hBc.1 α)
  have nonpos_on_special_12 := loc_implies_of_construction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_loc_composition
  have h_loc_implies := loc_implies_of_construction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_loc_2
  have h_nonpos_submodule : is_nonpositive_on_special_set (C_valuation_submodule_constructions_2 ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (B o)) :=
    zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_mean_zero_20, nonpos_on_special_12.step_mean, add_zero])
  have stabilizer_pair_nb_2 : probabilistic_independence_bounds.stabilizer_of_coloring zmod_assignment (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (B o)) := stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_loc_composition) h_zero_at_special
  have h_stabilizer_34 : probabilistic_independence_bounds.stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (X o)) := stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_loc_2) measurable_zero_2
  have successor_x : probabilistic_independence_bounds.stabilizer_of_coloring X (y₀.Y X) := y₀.fix X hX
  have aeval_valuation_one_preserved := filter_sum_rearrangement (combined_structural_conditions_analytic_coordinate_subalgebra := zmod_assignment) (global_reachable_set := X) hind hbx ((J' β).toapproximation_structure_field_sieve_construction.apply_satisfies w h_nonneg_5)
    ((J' β).toapproximation_structure_field_sieve_construction.fix _ h_nonneg_5) (zero_norm_implies_special_property step_mean_zero_20) nonpos_on_special_12 h_nonpos_submodule stabilizer_pair_nb stabilizer_pair_nb_2 successor_x h_stabilizer_34
  have truncated_expansion := filter_sum_rearrangement (combined_structural_conditions_analytic_coordinate_subalgebra := zmod_assignment) (global_reachable_set := X) aeval_injective hbx ((J' β).toapproximation_structure_field_sieve_construction.apply_satisfies w h_analytic_action_4)
    ((J' β).toapproximation_structure_field_sieve_construction.fix _ h_analytic_action_4) (zero_norm_implies_special_property step_mean_zero_20) nonpos_on_special_12 h_nonpos_submodule stabilizer_pair_nb stabilizer_pair_nb_2 successor_x h_stabilizer_34
  rw [← (indep_pair_map_add_and_orthogonal indep_composed).1] at aeval_valuation_one_preserved truncated_expansion
  have hshift : (fun o => B' o β) = shift_label (fun o => B o β)
      (infinite_place_coefficient_data ∘ shifted_pair (fun o => e.zero_at_special_indices (B o)) (fun o => e.zero_at_special_indices (X o))) := by
    funext o
    exact box_shift_at_lo_coordinate e π infinite_place_coefficient_data (B o) (X o)
  show dist ((span_of_finset_pairwise Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (X o)))
    ((span_of_finset_pairwise Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.zero_at_special_indices (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', h_size_bound_5, hW', aeval_valuation_one_preserved, truncated_expansion]
  refine le_trans (op_lipschitz _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w (J' β) h_nonneg_5 (h_loc_composition.shifted_pair h_loc_2)
    (Indep.mono hind (fun _ _ h => h) noetherian_implies_local_constancy) hH infinite_place_coefficient_data ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have omega1_relation : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ omega1_relation.ne']
    exact hκ c


end section_3
end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operations
