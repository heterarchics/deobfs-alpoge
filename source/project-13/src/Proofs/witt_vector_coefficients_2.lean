import Proofs.eigenvalue_fixed_points
import Proofs.witt_vector_decomposition_2
import Proofs.witt_vector_congruence
import Proofs.gaussian_step_meet_valuation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace ghost_map_reduce_witt_coefficients
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem ghost_map_linear_combination (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) :
    apply_g_to_sum g v = Finsupp.linearCombination (witt_vector_over_Zp p) (fun l => witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem ghost_map_coefficient_vanishing (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0) : apply_g_to_sum g v i = 0 := by
  unfold apply_g_to_sum
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [witt_vector_of_poly, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem hyperspace_zeroth_coefficient_vanishes {a : finsupp_zmod_p_pow p m} (ha : a ∈ module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0) : a 0 = 0 := by
  have hle : module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zmod_to_witt_ring_hom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

def witte_vector_constant_coeff : witt_vector_finsupp p →+ (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toAddMonoidHom

def reduce (g : transfer_structure_congruence p m) : (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  Finsupp.linearCombination (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun l => (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_ring_hom p m) (map_zero _)

theorem constant_coeff_of_teichmuller_lift (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : witt_vector_over_Zp p)) = zmod_to_witt_ring_hom p m x := by
  rw [map_natCast, zmod_to_witt_ring_hom, ZMod.castHom_apply, ZMod.natCast_val]

theorem constant_coeff_smul_witt_polynomial (x : witt_vector_over_Zp p) (a : finsupp_zmod_p_pow p m) :
    witte_vector_constant_coeff (x • witt_vector_of_poly a) = WittVector.constantCoeff x • a.mapRange (zmod_to_witt_ring_hom p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : witt_vector_over_Zp p)) =
      WittVector.constantCoeff x * zmod_to_witt_ring_hom p m (a i)
  rw [map_mul, constant_coeff_of_teichmuller_lift]

theorem reduce_commutes_with_constant_coeff (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) : witte_vector_constant_coeff (apply_g_to_sum g v) =
    reduce g (witte_vector_constant_coeff v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [ghost_map_linear_combination]
  | add v w boolean_component_weight hw =>
    rw [ghost_map_linear_combination, map_add, ← ghost_map_linear_combination,
      ← ghost_map_linear_combination, map_add, boolean_component_weight, hw, map_add, map_add]
  | single l x =>
    rw [apply_g_to_sum, Finsupp.sum_single_index (by rw [zero_smul]), constant_coeff_smul_witt_polynomial]
    simp [witte_vector_constant_coeff, reduce, Finsupp.linearCombination_single]

theorem reduce_commutes_with_mapRange (g : transfer_structure_congruence p m) (a : finsupp_zmod_p_pow p m) :
    reduce g (a.mapRange (zmod_to_witt_ring_hom p m) (map_zero _)) =
        (g.1 a).mapRange (zmod_to_witt_ring_hom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have sieve_exists : (Finsupp.single l r : finsupp_zmod_p_pow p m) = r • single_finsupp_probabilistic_independence_bounds l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, sieve_exists, map_smul]
    ext i
    simp

theorem reduce_is_injective (g : transfer_structure_congruence p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have h_rk_apply : (g⁻¹).1 (g.1 (single_finsupp_probabilistic_independence_bounds l)) = single_finsupp_probabilistic_independence_bounds l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have sieve_exists : reduce g (Finsupp.single l b) =
        b • (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_ring_hom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, sieve_exists, map_smul, reduce_commutes_with_mapRange, h_rk_apply, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_vector_is_unit_iff_constant_coeff_ne_zero (x : witt_vector_over_Zp p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem g_preserves_support_condition (g : transfer_structure_congruence p m) {v : witt_vector_finsupp p} (boolean_component_weight : v.witt_vector_is_unit_coeff) :
    (apply_g_to_sum g v).witt_vector_is_unit_coeff := by
  obtain ⟨l, hl⟩ := boolean_component_weight
  have kernel_nonzero : witte_vector_constant_coeff v ≠ 0 := fun h =>
    (witt_vector_is_unit_iff_constant_coeff_ne_zero _).1 hl (by simpa [witte_vector_constant_coeff] using DFunLike.congr_fun h l)
  have hne' : witte_vector_constant_coeff (apply_g_to_sum g v) ≠ 0 := by
    rw [reduce_commutes_with_constant_coeff]
    exact fun h => kernel_nonzero (reduce_is_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (witt_vector_is_unit_iff_constant_coeff_ne_zero _).2 (by simpa [witte_vector_constant_coeff] using hi)⟩

end ghost_map_reduce_witt_coefficients

open ghost_map_reduce_witt_coefficients in
theorem witt_vector_operator_preserves_vanishing_and_scaling : ghost_map_reduce_witt_coefficients := by
  intro p _ m g v i cons_le_sum_pairs _ alg_hom_result boolean_component_weight
  refine ⟨ghost_map_coefficient_vanishing g v 0 fun l hl => ?_, g_preserves_support_condition g boolean_component_weight,
    ghost_map_coefficient_vanishing g v i, fun c => ?_⟩
  · have h_last_bound : l ≠ 0 := by
      rintro rfl
      exact hl cons_le_sum_pairs
    have hmem : single_finsupp_probabilistic_independence_bounds l ∈ module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 := Submodule.subset_span ⟨l, h_last_bound, rfl⟩
    refine hyperspace_zeroth_coefficient_vanishes ?_
    rw [← alg_hom_result]
    exact Submodule.mem_map_of_mem hmem
  · simp only [ghost_map_linear_combination, map_smul]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace conditional_majorant_identities
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem eq_G (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg _ k), S.lift_of_component ok.pf holds_for_l hk]

theorem in_set (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k)) := by
  rw [eq_G S ok ι i hk]
  exact ((S.S_G_is ok.pf hk).eqv.flat_implies zmod_nat_indep).atom_in_empty_support (depends_on_special_element (Finset.mem_singleton_self _))

end conditional_majorant_identities

theorem instance_witt_vector_advanced_properties_3 : conditional_majorant_identities := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨conditional_majorant_identities.in_set S ok ι i hk, ?_⟩
  rw [to_subspace_family, ← succ_eq_span_singleton_module_map_teichmuller_2]
  exact conditional_majorant_identities.in_set S ok ι i le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow single_finsupp_probabilistic_independence_bounds)

namespace finsupp_single_eq_smul_basis

theorem finsupp_single_eq_smul_basis_2 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : finsupp_zmod_p_pow p m) = a • single_finsupp_probabilistic_independence_bounds k := by
  simp [single_finsupp_probabilistic_independence_bounds, Finsupp.smul_single]

end finsupp_single_eq_smul_basis

open implication_prop_def finsupp_single_eq_smul_basis in
theorem basis_decomposition_implies_existence_witt_vector_advanced_properties_3 : finsupp_single_eq_smul_basis := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => witt_digit_list l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, witt_digit_list,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsupp_single_eq_smul_basis_2 l _⟩
  · intro l
    rw [witt_ghost_map_additive_on_flatmap, Finset.sum_map_toList w.support fun i =>
        witt_vector_word_sum (witt_digit_list (m := m) i (t i) (m + 1))]
    simp only [partial_sum_teichmuller_expansion _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace scalar_invariance_construction

open witt_vector_ghost_map_congruence

theorem distance_scaling_invariance {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (h : exists_renaming_subgroup) {x y : W.M.F} {c : ℝ}
    (hn : witt_congruence_pair x y c) : witt_congruence_pair (h • x) (h • y) c :=
  (preserved_under_map_module_map_teichmuller_2 (W.log_bound_invariant h)).2 hn

theorem ghost_component_vanishing_lemma {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : exists_renaming_subgroup} {g : transfer_structure_congruence p m} {i k c : ℕ}
    {w : witt_vector_finsupp p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : map_scalar_mult g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (single_finsupp_probabilistic_independence_bounds k) i = 0)
    (h_val_lt_one_2 : loc_rename h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (g.1 (single_finsupp_probabilistic_independence_bounds k))) :
    let a : finsupp_zmod_p_pow p m := (p : ZMod (p ^ (m + 1))) ^ c • single_finsupp_probabilistic_independence_bounds k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ loc_rename h (teichmuller_rep_eval ι a) = teichmuller_rep_eval ι (g.1 a) := by
  intro a
  have transition_matrix_existence : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm transition_matrix_existence), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact fixed_point_implies_zeroth_coefficient_vanishes hH (off 0 (Ne.symm transition_matrix_existence))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, teichmuller_rep_eval, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_2]
    funext ω
    have e := congrFun h_val_lt_one_2 ω
    simp only [loc_rename, Function.comp_apply, teichmuller_rep_eval] at e ⊢
    rw [e]

end scalar_invariance_construction

open scalar_invariance_construction witt_vector_ghost_map_congruence in
theorem equivariance_under_transformed_point_witt_vector_advanced_properties_2 : scalar_invariance_construction := by
  intro lim feasible_set_def h_teichmuller_cocycle hz h_equivariant_shift p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      hw0 hwi hg0 hH
    alg_hom_result h_homogeneous hfix
  obtain ⟨u, hu, huw⟩ := feasible_set_def p m w
  have tree_to_leaf_list : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      loc_rename h (teichmuller_rep_eval ι l.1) = teichmuller_rep_eval ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact ghost_component_vanishing_lemma hw0 hwi hk hH (alg_hom_result k hk).1 (alg_hom_result k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_u_prime_ne_zero : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (tree_to_leaf_list y hy).2.2.1
  have hc' : (witt_vector_word_sum u').sub_module_monotone_structure (m + 1) (apply_g_to_sum g w) :=
    congruence_transitive (congruence_symmetric (ghost_map_commutes_with_trunc_witt_vector_ghost_map_congruence g u)) (frobenius_map_respects_congruence g huw)
  have step : ∀ E, h • map_field_element hφ (X.a s • X.power_2 E (map_second_component_frobenius E u)) =
      map_field_element hφ (X.a s • X.power_2 E (map_second_component_frobenius E u')) :=
    fun E => by
      have e := h_teichmuller_cocycle hz h_equivariant_shift p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (map_second_component_frobenius E u) hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact tree_to_leaf_list y hy) h_homogeneous hfix
      rw [e]
      simp [u', map_second_component_frobenius, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (tree_to_leaf_list l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (apply_g_to_sum g w) h_u_prime_ne_zero hc'
  have t₁ : cauchy_seq_witt_vector p (fun E => map_field_element hφ (X.a s • X.power_2 E (map_second_component_frobenius E u')))
      (h • map_field_element hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact distance_scaling_invariance h ((preserved_under_map_module_map_teichmuller_2 hφ).2 (hE.smul _))⟩
  have t₂ : cauchy_seq_witt_vector p (fun E => map_field_element hφ (X.a s • X.power_2 E (map_second_component_frobenius E u')))
      (map_field_element hφ (X.a s • O.pt (apply_g_to_sum g w))) :=
    ⟨c₂, h₂.mono fun E hE => (preserved_under_map_module_map_teichmuller_2 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace local_relation_equivalence
open probabilistic_independence_bounds
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

private theorem equivalence_relation_on_sub_unit {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x') {U : W.M.Sub Unit} (hU : U ∈ complement_family W I) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y → ∀ a, finite_strict_complete_distance.log_cubed_bound (U ⊓ y.step a) =
      finite_strict_complete_distance.log_cubed_bound U * finite_strict_complete_distance.log_cubed_bound (y.step a) := fun hy a => by
    have := meet_measure_multiplicative_for_span hU (hy.sqrt_2 hd.symm a)
    rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, inf_comm, mul_comm] at this
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, pairing_factorization_for_independent_sub (indep hx), pairing_factorization_for_independent_sub (indep hx'), h.step_mean]
  ring

private theorem pred_implies_mem_range {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x') {S : W.M.Sub Unit} (hS : in_complement_family W I S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x.is_unit_translation (-x.step_mean)) (x'.is_unit_translation (-(-x.step_mean))) U :=
          fun {U} => by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left]
    constructor <;> intro e <;> linarith
  have mass : top_val (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (finite_strict_complete_distance.equivalence_preserved_in_closure (h.is_unit_translation _) ?_
      (fun U hU => shift.1 (equivalence_relation_on_sub_unit h hx hx' hU)) hS)
  rw [step_function_structure_entropy_decomposition_determinant.mass_add_const, mass]
  ring

end local_relation_equivalence

theorem is_witt_vector_advanced_properties : local_relation_equivalence := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up eval_composed_with_w_nonzero
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.implies_module_map_teichmuller_3]
  obtain ⟨d, on⟩ := S.exists_divisor_with_height_bound ok hN
  exact fun t => local_relation_equivalence.pred_implies_mem_range n.H_dominates_image up eval_composed_with_w_nonzero (on.sqrt_2 singleton_disjoint_from_erased t)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

theorem additive_stabilizing_action_exists : additive_and_stabilizing_action := by
  intro p _ _ W h
  refine ⟨fun x y => admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action _ h x y, fun n x hu hd hx => ?_⟩
  have eval_with_bound := finite_strict_complete_distance.isometry_preserves_ternary_relation_iff _ (W.log_bound_invariant h Unit) n.H_dominates_image hx
  change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h • n.up) (h • n.eval_composed_with_w_nonzero) (h • x) at eval_with_bound
  rwa [hu, hd] at eval_with_bound

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure)

namespace equality_from_valuation_closeness

theorem limit_separation {L : Type} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : witt_congruence_pair x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end equality_from_valuation_closeness

theorem cancellation_in_eigenspace_sum_witt_vector_advanced_properties_2 : equality_from_valuation_closeness := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk step_bound_transfer h
  obtain ⟨o₁, orthogonality_pair, -, order_bound, h_support_bound⟩ := S.exists_order_with_support_and_bound (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, orthogonal_pair, -, h_support_bound_2, -⟩ := S.exists_order_with_support_and_bound (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) j) =
      S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) :=
    fun j hj => (S.fg_s_implies_s_eq (component_is_fg _ _)).trans (S.lift_of_component ok.pf holds_for_l hj)
  have atom_empty_support_2 : ∀ j ≤ m + 1, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i}
      (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m))) := by
    intro j hj
    have := ((S.S_G_is ok.pf hj).eqv.flat_implies (zmod_nat_indep (ι := ι) (l := i))).on is_property_of_singleton.ge
    simpa [probabilistic_independence_bounds.partition_block.is_pull_family, probabilistic_independence_bounds.partition_block.identity_basis] using this
  have top : S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) =
      S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) :=
    (congrArg _ (succ_eq_span_singleton_module_map_teichmuller_2 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : filtration_pair W.M := ⟨_, o₁, orthogonality_pair⟩
  let n₂ : filtration_pair W.M := ⟨_, o₂, orthogonal_pair⟩
  obtain ⟨x₁, y₁⟩ := step_bound_transfer n₁ (atom_empty_support_2 _ le_rfl) order_bound
  obtain ⟨x₂, y₂⟩ := step_bound_transfer n₂ (atom_empty_support_2 _ hk) h_support_bound_2
  have base : witt_congruence_pair (x ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1)
      (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i)))
      (y ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1)
          (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i))) 0 := by
    rw [h]
    exact witt_congruence_pair.Le_refl _ le_rfl
  have singleton_lift_bound := witt_congruence_pair.relation_descend orthogonality_pair (orthogonality_pair.mirror_add x₁ (h_support_bound k hk))
      (orthogonality_pair.mirror_add y₁ (h_support_bound k hk)) base
  exact equality_from_valuation_closeness.limit_separation (singleton_lift_bound.relation_descend orthogonal_pair x₂ y₂)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end
