import Proofs.integer_approximation_bound
import Proofs.eigenvalue_weight_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
open N.A (eigenvalue_submodule_above_integer intertwiner_property ev J_mem_ev_J eigenvalue_bound_set principal_element_conditions ad_invariant_submodule_filtration_weight_decomposition auxiliary_structure_analytic_functions_and_graded_rings)
open Module (finrank)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x u E w h : vec_2 D.n ℝ} {P : gl_int D.n} {T : ℝ} {S : Submodule ℝ (vec_2 D.n ℝ)}

theorem approx_trace_zero {f : Module.End ℝ (vec_2 D.n ℝ)} (k : ∀ v ∈ int_lattice_subgroup D.n, f v ∈ int_lattice_subgroup D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => basis_repr_is_integer (P := 1) (k _ (basis_vector_in_lattice (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (fin2_to_int_embedding 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem existence_of_commuting_projection (r : auxiliary_structure_analytic_functions_and_graded_rings (N.special_point_condition.t_pow_r_eq D) S) : ∃ π : Module.End ℝ (vec_2 D.n ℝ), (∀ v ∈ int_lattice_subgroup D.n, π v ∈ int_lattice_subgroup D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : vec_2 D.n ℤ →ₗ[ℤ] vec_2 D.n ℝ, ∀ a, q a = 0 ↔ int_to_real_matrix_map a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (int_to_real_addMonoidHom _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := int_to_real_matrix_map a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (int_to_real_matrix_map a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : sq_matrix D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => int_matrix_maps_lattice_into_lattice A, fun v => ⟨?_, fun m =>
    (real_span_le_iff (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.special_point_condition.comap_restrict_scalars_eq_self r).ge m)⟩⟩
  · rw [← (fin2_to_int_embedding 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, basis_vector_as_transpose_row, mulVecLin_apply, ← matrix_mul_cast_commutes, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := bounded_scalar_multiple_iff (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have matrix_right_inverse : int_to_real_matrix_map B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • int_to_rat_coe b := funext fun i => (coe_vec_apply_eq _ i).trans (congrFun₂ k i i)
    have matrix_left_inverse := matrix_mul_cast_commutes A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (matrix_right_inverse ▸ S.smul_mem _ p)), map_zero, sub_zero, matrix_right_inverse,
      mulVec_smul] at matrix_left_inverse
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) matrix_left_inverse).symm

variable (D) in
def quadratic_form_bound_span (x : vec_2 D.n ℝ) (A : ℝ) (S : Submodule ℝ (vec_2 D.n ℝ)) : Prop :=
  ∃ s : Set (vec_2 D.n ℝ), (∀ v ∈ s, v ∈ int_lattice_subgroup D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem quadratic_form_bound_span.mono {A B : ℝ} (g : quadratic_form_bound_span D x A S) (l : A ≤ B) : quadratic_form_bound_span D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem quadratic_form_bound_span.map (t : 2 ≤ T) {f : Module.End ℝ (vec_2 D.n ℝ)} {i j : ℕ} (g : quadratic_form_bound_span D x (T ^ i) S)
    (k : ∀ v ∈ int_lattice_subgroup D.n, f v ∈ int_lattice_subgroup D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    quadratic_form_bound_span D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def g_inverse_lipschitz (n : ℕ) : ℕ := 1 + (4 * n + 5 + exp_decay_factor n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : spectral_gap_data (iterate_f_bound D) (witt_vector_twist D x) (fin2_to_int_embedding P) a ψ h γ) (B : bounded_quadratic_form_condition_main_reduction_assembly D x P T) (l : D.n ≤ n)
    (R : principal_element_conditions (witt_vector_twist D x) x E w) (i : intertwiner_property w) (st : ∀ z ∈ analytic_continuation_data (fin2_to_int_embedding P) a 0, ad_invariant_submodule_filtration_weight_decomposition z (ev w 2)) (fin_n_vector : auxiliary_structure_analytic_functions_and_graded_rings (N.special_point_condition.t_pow_r_eq D) (ev w 2)) (m : ℤ) :
    quadratic_form_bound_span D x (T ^ g_inverse_lipschitz n) (eigenvalue_submodule_above_integer w m) := by
  have M := (D_satisfies_property_2 D).theorem_combining_ld_tb x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.special_point_condition.scaling_factor_existence (D := D)
  choose π p1 p2 using fun m => existence_of_commuting_projection (N.A.representation_preserves_filtration M R i r (fun φ ψ u x z => (bounded_lattice_approximation.dot_prod_coe_commute _ _).trans (by
    rw [dot_product_symmetry, linear_map_dot_product_identity, show iterate_f_bound D (int_to_rat_coe (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) fin_n_vector m)
  have w_is_grade_zero : analytic_continuation_data (fin2_to_int_embedding P) a 0 ≤ eigenvalue_submodule_above_integer w 0 := fun z k => (N.A.zero_filtration_membership_iff M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, iterate_f_bound D (fin2_to_int_embedding P j) w • mk_derivative_from_leibniz P j := ⟨_, rfl⟩
  have u1 : u ∈ int_lattice_subgroup D.n := hu ▸ sum_mem fun j k => int_scalar_maps_lattice_into_lattice (by
    rw [N.A.kappa_formula_via_trace M R i p2 (w_is_grade_zero (filtered_submodule_antitone ((hs j).1 k) (basis_element_in_filtered_submodule j)))]
    exact approx_trace_zero fun v q => lattice_closed_under_bracket (basis_vector_in_lattice j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (int_cast_mem_lattice _)
  have double_submodule_via_product : u - evaluate_group_homomorphism_at_point D • w ∈ analytic_continuation_data (fin2_to_int_embedding P) a 1 := by
    rw [N.A.dual_basis_expansion_filtration_weight_decomposition C (dual_basis_pairing_formula (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (filtered_submodule_antitone (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (membership_main_reduction_assembly Z j))
  have root_of_unity_map := (R.root_of_unity_map M).trans ((quadratic_form_bound_on_lattice (X_mem_domain_of_L B.1)).trans (nat_le_pow_main_reduction_assembly l t))
  have opaque_implication_3 : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have h_perturbation : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
    exact product_le_pow_sum t opaque_implication_3 ((C.has_transition _ _).trans (product_le_pow_sum t root_of_unity_map ((C.twisted_form_theta_invariant _ _).trans_le root_of_unity_map) (C.twisted_form_nonneg _))) (C.twisted_form_nonneg _)
  have triple_product_of_t_minus_one_is_zero : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + exp_decay_factor n) := hu ▸ (C.sum_quadratic_bound_filtration_weight_decomposition fun j _ => (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le (product_le_pow_sum t ((C.real_inner_product_compatibility _ _).trans
    (product_le_pow_sum t (B.one_2 j) h_perturbation (C.twisted_form_nonneg _))) ((B.dual_rep l).2 j) (C.twisted_form_nonneg _))).trans ((product_le_pow_sum t (square_power_bound t (Nat.cast_nonneg _)
      (nat_le_pow_main_reduction_assembly ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.filtration_boundary_values M R i
  have top : quadratic_form_bound_span D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨basis_vector_in_lattice j, B.one_2 j⟩, (fin2_to_int_embedding P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → quadratic_form_bound_span D x (T ^ (1 + (4 * n + 5 + exp_decay_factor n + 1 + 1) * n * k)) (eigenvalue_submodule_above_integer w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.filtration_is_filtered_and_dual M R i).1.g_S_bound (N.A.upper_submodule_is_weight_decomposition i) det_D_nonzero (w_is_grade_zero (filtered_submodule_antitone zero_le_one double_submodule_via_product))
        (Z.F.multiplicative_map_preserves_nilpotent fun b v m => filtered_submodule_antitone (add_comm b 1).le (Z.F.commutator_x _ _ _ double_submodule_via_product _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + exp_decay_factor n + 1 + 1) (fun v m => ?_) _).mono (computable_pred_nat_le_computable_function_closure_5 t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (lattice_closed_under_bracket u1 m) (int_scalar_maps_lattice_into_lattice ⟨(k - 2) * (transpose_relation D.L ℤ).det, by rw [Int.cast_mul, evaluate_group_homomorphism_at_point]⟩ m), (C.f_subadditivity_property _ _).trans ?_⟩
        have pair_four_eq_neg_2 : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := sum_le_pow_succ t triple_product_of_t_minus_one_is_zero (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (product_le_pow_sum t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) opaque_implication_3) (B.dual_rep l).1 (sq_nonneg _))).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
        rw [quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
        linarith [mul_le_mul_of_nonneg_right (sum_le_pow_succ t d d) (C.twisted_form_nonneg v), C.has_transition u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (computable_pred_nat_le_computable_function_closure_5 t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (computable_pred_nat_le_computable_function_closure_5 t (by rw [g_inverse_lipschitz]; gcongr))

theorem equiv_analytic_continuation (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : quadratic_form_bound_span D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → vec_2 D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => int_to_real_matrix_map (N j)) ∧
      ∀ j, 𝐐[D, x] (int_to_real_matrix_map (N j) - u) (int_to_real_matrix_map (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := bounded_height_from_chain m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (int_scalar_maps_lattice_into_lattice (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    int_scalar_maps_lattice_into_lattice ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, int_to_real_matrix_map (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => int_to_real_matrix_map (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have matrix_right_inverse := Fintype.linearIndependent_iff.1 l_fixes_vector_c (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have matrix_left_inverse : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => matrix_right_inverse i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 matrix_left_inverse).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using matrix_right_inverse
  have C := matrix_entry_bound_conjTranspose m
  refine ⟨_, N, .of_comp (int_to_real_addMonoidHom _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := sum_le_pow_succ t (product_le_pow_sum t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (product_le_pow_sum t (square_power_bound t (Nat.cast_nonneg _) (nat_le_pow_main_reduction_assembly ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.twisted_form_nonneg _))
      ((a _ (f1 j)).2.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.integral_add_strict _ _).trans ?_
    rw [quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
    linarith [sum_le_pow_succ t d d]

def construct_lattice_data {W : ℤ → Submodule ℝ (vec_2 D.n ℝ)} (m0 : x ∈ D.X) (R : principal_element_conditions (witt_vector_twist D x) x E w) (F : filtration_structure_filtration_weight_decomposition W) (F' : Dual (iterate_f_bound D) W)
    (st : ∀ z ∈ W 0, ad_invariant_submodule_filtration_weight_decomposition z (ev w 2)) {m : ℕ} {ν : Fin m → vec_2 D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, int_to_real_matrix_map (ν j) ∈ eigenvalue_bound_set (iterate_f_bound D) (witt_vector_twist D x) x w 0) : D.cone_data_approximation_admissibility :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.special_point_condition.mapped_G_satisfies_condition (D_satisfies_property_2 D) m0 R hN,
    ((D_satisfies_property_2 D).lift_preserves_property_probabilistic_independence_bounds m0 R F F' st).elim fun _ h_mu_property => N.special_point_condition.to_nat_primrec (D_satisfies_property_2 D) m0 R hN h_mu_property N.matrix_exponential_convergence.matrix_exp_properties_hold, 0, fun _ _ _ h => h.elim⟩

theorem spectral_decomposition_property_holds : spectral_decomposition_property_matrix_determinant_diophantine_approximation := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + g_inverse_lipschitz n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g theta_specialization => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := existence_of_approximating_polynomial g
  have M := (D_satisfies_property_2 D).theorem_combining_ld_tb x B.1
  have C := Z.C
  have t := B.2.1
  have g_at_base := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.special_point_condition.scaling_factor_existence (D := D)
  obtain ⟨_, e, b, -, O, F, -, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (D_satisfies_property_2 D).param_matrix r Z.F Z.D
    (fun b => determinant_identity_main_reduction_assembly (P := P) a b ▸ fun φ _ m => coe_mem_real_span (toR_mem_span_toR.1 m φ)) B.1
  obtain ⟨st, fin_n_vector⟩ := card_le_two_pow_T Finset.univ (by simp)
  have R := O.three_way_shifted_sum M F Finset.univ
  have semiconj_submodule := F.semiconj_submodule Finset.univ
  have e1 : ∑ i, e i ∈ analytic_continuation_data (fin2_to_int_embedding P) a 1 := sum_mem fun i _ => filtered_submodule_antitone (bound_iterated i).1 (bound_iterated i).2.2.1
  replace k_leq_R_bound := k_leq_R_bound.1
  rw [Finset.sum_add_distrib, ← map_sum] at k_leq_R_bound
  generalize ∑ i, e i = E, N.A.period_domain_seminorm_axiom_bundle.shifted_set e (witt_vector_twist D x ∘ e) Finset.univ = w at R semiconj_submodule st fin_n_vector e1 k_leq_R_bound
  have kappa_injective : ∀ j, witt_vector_twist D x (κ j) = -κ j := fun j => lie_pp_iff.1 (theta_specialization.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.lifted_char_poly_eval M (τ := τ) kappa_injective (fun j => by
    have := (theta_specialization.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) theta_specialization.weight_equiv_negation
  rw [← theta_specialization.sum] at f1 f2
  have key : ∀ g, N.is_good_transform D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.is_lift_unique C Z.F Z.D ?_ e1 (Z.weight_ker_subgroup g_at_base ?_) k_leq_R_bound
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.to_nat_primrec (by rw [← mulVec_smul, ← (f1 j).1, group_action_preserves_bracket u, q]) (theta_specialization.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [group_action_preserves_bracket u, q, mulVec_zero, mulVec_sub, mulVec_add, ← group_action_commutes_with_cross_product u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, witt_vector_twist D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact anti_commutation_iff.1 p
  have iterate_f_bound : witt_vector_twist D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, kappa_injective, Finset.sum_neg_distrib]
  have e2 : E - witt_vector_twist D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have p_adic_prime_nonzero := (R.p_adic_prime_nonzero M (J_mem_ev_J.2 R.top)).2
    have l1 := congrArg (witt_vector_twist D x) p_adic_prime_nonzero
    have choice_q_H_pi_bound := sq _ iterate_f_bound
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, p_adic_prime_nonzero, l1] at choice_q_H_pi_bound
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • choice_q_H_pi_bound
  have G := gen Z B l R semiconj_submodule st fin_n_vector
  have top_level_sigma_equals_base : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [J_mem_ev_J, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, fiber_norm_scaling⟩ := equiv_analytic_continuation B.1 l t ((N.A.filtration_boundary_values M R semiconj_submodule).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (J_mem_ev_J.2 R.top))
  rw [← hδ] at fiber_norm_scaling
  have off_diag_param := (quadratic_form_bound_on_lattice (X_mem_domain_of_L B.1)).trans (nat_le_pow_main_reduction_assembly l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, int_to_real_matrix_map (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (product_le_pow_sum t t2 (product_le_pow_sum t (fiber_norm_scaling j) off_diag_param (C.twisted_form_nonneg _)) (mul_nonneg (C.twisted_form_nonneg _) (C.twisted_form_nonneg _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have prime_power_norm : ∀ j, 𝐐[D, x] (int_to_real_matrix_map (ν j)) (int_to_real_matrix_map (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := sum_le_pow_succ t (i := 2 * δ + 3 * n + 8) ((fiber_norm_scaling j).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))) ((product_le_pow_sum t (product_le_pow_sum t t2 (square_power_bound t p.le le_rfl) (sq_nonneg _))
      ((R.root_of_unity_map M).trans off_diag_param) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
    have := C.integral_add_strict (int_to_real_matrix_map (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, quadratic_form_scalar_homogeneity_filtration_weight_decomposition, mul_pow, neg_sq] at this
    linarith [sum_le_pow_succ t d d]
  refine ⟨fun j => (Z.to_nat_primrec (f1 j).1 (theta_specialization.pos j).1).2 fun z => (theta_specialization.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨construct_lattice_data B.1 R Z.F Z.D st li fun j => (N.A.eigenvector_membership_with_bound M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (pp_membership_iff (X_mem_domain_of_L B.1)).2 iterate_f_bound⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using theta_specialization.scale_factor 1, fun v => (top_level_sigma_equals_base v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (quadratic_form_equals_bilinear _ _).trans_le ((prime_power_norm j).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩, fun α s0 u double_submodule_via_product ⟨q, q0, q_bracket_bound, d⟩ triple_product_of_t_minus_one_is_zero u4 => ?_⟩
  · rw [← sq _ (kappa_injective j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨int_to_real_matrix_map ⁻¹' S, fun v m => (quadratic_form_equals_bilinear _ _).trans_le ((s1 _ m).2.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), (N.A.scaled_element_submodule_identity semiconj_submodule μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := int_to_real_matrix_map) fun v m => (s1 v m).1]
  · have matrix_right_inverse := (top_level_sigma_equals_base E).1 (J_mem_ev_J.2 R.top)
    have matrix_left_inverse := C.bracket_theta_eigenvalue_negation iterate_f_bound (matrix_right_inverse.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, matrix_right_inverse, matrix_left_inverse, neg_one_smul, lie_neg, neg_neg]
  replace triple_product_of_t_minus_one_is_zero : over_morphism_component_properties α *ᵥ x = x := triple_product_of_t_minus_one_is_zero
  have a1 := key _ u.1 triple_product_of_t_minus_one_is_zero u4
  have a2 : ∀ v, 𝐐[D, x] (v + over_morphism_component_properties α *ᵥ v) (v + over_morphism_component_properties α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := quadratic_form_invariance_under_group u.1 x v v
    rw [triple_product_of_t_minus_one_is_zero] at this
    linarith [C.integral_add_strict v (over_morphism_component_properties α *ᵥ v)]
  have a3 : over_morphism_component_properties α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, group_action_preserves_bracket u.1, ← group_action_commutes_with_cross_product u.1, triple_product_of_t_minus_one_is_zero, a1]
  have mu_prime_at_base : E ≠ 0 := fun z => (theta_specialization.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have matrix_right_inverse := (theta_specialization.pos ⟨0, s0⟩).2.2.2
    have matrix_left_inverse := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at matrix_left_inverse
    replace matrix_left_inverse := matrix_left_inverse.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (theta_specialization.weight_equiv_negation ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at matrix_right_inverse
    rw [← sq _ (kappa_injective _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from matrix_right_inverse, ← matrix_left_inverse, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => mu_prime_at_base (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (J_mem_ev_J.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (int_scalar_maps_lattice_into_lattice (c := q) ⟨q, rfl⟩ (int_cast_mem_lattice (ν j))) (scaled_rational_matrix_maps_lattice_into_lattice d (int_cast_mem_lattice (ν j)))
  replace hV : int_to_real_matrix_map V = (q : ℝ) • (int_to_real_matrix_map (ν j) + over_morphism_component_properties α *ᵥ int_to_real_matrix_map (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : int_to_real_matrix_map V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (J_mem_ev_J.2 (by
    rw [← mulVec_smul, ← J_mem_ev_J.1 (nm j), group_action_preserves_bracket u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.eigenvector_membership_with_bound M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = int_to_real_matrix_map (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show int_to_real_matrix_map V - _ = (q : ℝ) • (z + over_morphism_component_properties α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.twisted_form_nonneg x)) (sq_nonneg (q : ℝ))])
  refine ⟨construct_lattice_data B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 mu_prime_at_base
    ((congrArg int_to_real_matrix_map z).trans (map_zero (int_to_real_addMonoidHom _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show over_morphism_component_properties α *ᵥ int_to_real_matrix_map V = int_to_real_matrix_map V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← cast_preserves_multiplication, double_submodule_via_product, show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec, add_comm]
  have bound_g_by_beta_J : int_to_real_matrix_map V ∈ analytic_continuation_data (fin2_to_int_embedding P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.filtration_is_filtered_and_dual M R semiconj_submodule).2 0 z).1
    ((N.A.zero_filtration_membership_iff M R semiconj_submodule).2 (st z k)) _ (N.A.eigenvector_in_upper_submodule (by norm_num) (J_mem_ev_J.1 v1)))
  have height_one_spectrum_at_five := bounded_of_succ Z bound_g_by_beta_J fun i k => (Z.val_power_bound i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (int_to_real_matrix_map V) (int_to_real_matrix_map V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
    exact (product_le_pow_sum t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 q_bracket_bound) 2) ((a2 _).trans (product_le_pow_sum t (i := 2) (by linarith) (prime_power_norm j) (C.twisted_form_nonneg _)))
      (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at height_one_spectrum_at_five
  refine le_trans ?_ (height_one_spectrum_at_five.trans v6)
  rw [quadratic_form_equals_bilinear]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((matrix_entry_bound_conjTranspose ((D_satisfies_property_2 D).mem _ _ B.1)).twisted_form_nonneg _)

theorem spectral_decomposition_main_implication : main_implication_spectral := fun _ _ => spectral_decomposition_property_holds

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
