import Mathlib
import Proofs.lie_adjugation_padic_approx
import Proofs.distinguished_set_properties
import Proofs.rational_span_subset
import Proofs.matrix_lie_algebra

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix
variable (S : zeta_measure_structure)

theorem algebraic_element_has_bounded_conjugates {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem algebraic_element_scales_to_integral {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := h_zsmul_bound h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem exists_intermediate_field_fixed_point (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds) (D : data_bundle_almost_complex_lattice_automorphic) :
    ∃ (y : vec_2 D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).monotone_predicate_le k y ∧ (S.C D).bounded_growth_embeddings k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.good_sequence_properties ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, almost_complex_lattice_automorphic.L.mem_real_span_top⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (field_special_element_in_closure D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.matrix_entrywise_bounded_analytic y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have algebraic_from_algebra_map : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with h_poly_ideal
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact algebraic_from_algebra_map.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have opaque_X_property_from_group_data : (S.C D).monotone_predicate_le (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, opaque_X_property_from_group_data, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => algebraic_element_scales_to_integral (alg i j)
  set d0 : ℤ := ∏ i, d i with moller_character_formula
  have d0_ne_zero : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have integrable_on_sum_div : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, moller_character_formula, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => algebraic_element_has_bounded_conjugates ((integrable_on_sum_div i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), opaque_X_property_from_group_data, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 d0_ne_zero) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), integrable_on_sum_div i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def bounded_integer_point_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → ∃ b : ℕ, ∀ (x : vec_2 D.n ℝ) (δ : sq_matrix D.n ℚ) (N : ℕ), D.Hom D δ → frobenius_lift_framework.is_clearable_by_scaling N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.integrality_conditions_main δ y = y ↔ y = x) →
    ∃ t : vec_2 D.n ℤ, E.root_data_structure D ⊤ t x ∧ |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem bottom_lattice_eq_top (D : data_bundle_almost_complex_lattice_automorphic) : D.exists_commute ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem main_conclusion_under_hypotheses_lie_adjugation_intertwining (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds) (linear_form_in_ideal : bounded_integer_point_property) : predicate_b_implies_predicate_c S := by
  intro theorem_f_s_galois_descent_iterated_bounds_3 D cr
  obtain ⟨c, hc⟩ := theorem_f_s_galois_descent_iterated_bounds_3 D cr
  obtain ⟨b, hb⟩ := linear_form_in_ideal D cr
  obtain ⟨y, k, η, opaque_X_property_from_group_data, hh⟩ := exists_intermediate_field_fixed_point S property_N field_special_element_in_closure combined_symplectic_specialization_result D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) opaque_X_property_from_group_data hh ⟨bounded_lattice_approximation.trivial_submodule_point_properties opaque_X_property_from_group_data.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [cast_vec_int_to_rat]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [bottom_lattice_eq_top]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [bottom_lattice_eq_top]; exact almost_complex_lattice_automorphic.L.mem_real_span_top⟩ (by rw [bottom_lattice_eq_top]; exact hp) ht
  obtain ⟨k', -, hfin, torsion_pow_bound, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_max_bound_3 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_max_bound_3 c
  refine ⟨k', torsion_pow_bound, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section linear_form_in_ideal
variable {D : data_bundle_almost_complex_lattice_automorphic}

def fixed_subspace_of_delta (δ : sq_matrix D.n ℚ) : nat_le_mul_class D.n := LinearMap.ker (δ - 1).mulVecLin

theorem mem_fixed_subspace_iff {δ : sq_matrix D.n ℚ} {v : vec_2 D.n ℚ} : v ∈ fixed_subspace_of_delta δ ↔ δ *ᵥ v = v := by
  simp [fixed_subspace_of_delta, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem real_fixed_point_iff_action_fixes {δ : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} : y ∈ real_span_lie (fixed_subspace_of_delta δ) ↔ W.integrality_conditions_main δ y = y := by
  constructor
  · intro h
    have hle : real_span_lie (fixed_subspace_of_delta δ) ≤ LinearMap.eqLocus (frobenius_lift_framework.map_to_real_x δ).mulVecLin LinearMap.id := almost_complex_lattice_automorphic.L.real_span_le_iff.2 fun v boolean_component_weight => by
      show frobenius_lift_framework.map_to_real_x δ *ᵥ int_to_rat_coe v = int_to_rat_coe v
      have e : frobenius_lift_framework.map_to_real_x δ *ᵥ int_to_rat_coe v = int_to_rat_coe (δ *ᵥ v) := by
        funext i
        simp [frobenius_lift_framework.map_to_real_x, int_to_rat_coe, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, mem_fixed_subspace_iff.1 boolean_component_weight]
    exact hle h
  · intro h
    refine almost_complex_lattice_automorphic.L.toR_mem_span_toR.2 fun φ => mem_fixed_subspace_iff.2 ?_
    rw [← almost_complex_lattice_automorphic.L.qlinear_map_matrix_vecMul_commute]
    exact congrArg (φ ∘ ·) h

theorem eval_zero_is_zero_lie_adjugation_intertwining : int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 := funext fun i => by simp [int_to_rat_coe]

theorem extend_vanishing_to_top (δ : sq_matrix D.n ℚ) (x : vec_2 D.n ℝ) (hxp : x ∈ special_mu_set D.L) (hxV : x ∈ real_span_lie (fixed_subspace_of_delta δ)) (j₀ : ℕ)
    (diag_conjugator_low_eigenvalue : ∀ j < j₀, ∀ a ∈ fixed_subspace_of_delta δ, MvPolynomial.eval a (charpoly_coeff_of_ad D.L j) = 0) (t : vec_2 D.n ℤ)
    (htV : E.root_data_structure D (fixed_subspace_of_delta δ) t x) (hP : MvPolynomial.eval (cast_vec_int_to_rat t) (charpoly_coeff_of_ad D.L j₀) ≠ 0) : E.root_data_structure D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have h_step_mean_zero_11 : ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := htV.2 _ htV.1 (almost_complex_lattice_automorphic.L.ad_self_zero _)
  have htx : ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t)) *ᵥ x = 0 := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, h_step_mean_zero_11, neg_zero]
  have log_bound_12 : int_to_rat_coe (cast_vec_int_to_rat t) ∈ real_span_lie (fixed_subspace_of_delta δ) := almost_complex_lattice_automorphic.bounded_lattice_approximation.toR_mem_span_toR htV.1
  have h_deg : ∀ j : ℕ, (ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t))).charpoly.coeff j = ((ad D.L ℚ (cast_vec_int_to_rat t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t)) = (ad D.L ℚ (cast_vec_int_to_rat t)).map (Rat.castHom ℝ) :=
      (ad_map_ring_hom_lie_adjugation_intertwining_3 D.L (Rat.castHom ℝ) (cast_vec_int_to_rat t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (cast_vec_int_to_rat t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← aeval_charpoly_coeff_ad]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have exists_orthogonal_nilpotent_element : ∀ a b : ℝ, (ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • int_to_rat_coe (cast_vec_int_to_rat t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [h_deg]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← aeval_charpoly_coeff_ad]
    exact eval_vanishes_on_real_span _ _ (fun a' ha' => diag_conjugator_low_eigenvalue j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ log_bound_12) (Submodule.smul_mem _ _ hxV))
  refine engel_maximality_implies_annihilation D.L (int_to_rat_coe (cast_vec_int_to_rat t)) x htx hxp.1 exists_orthogonal_nilpotent_element (int_to_rat_coe a) ?_
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, almost_complex_lattice_automorphic.bounded_lattice_approximation.ad_real_commutes_with_coe, ← almost_complex_lattice_automorphic.bounded_lattice_approximation.rat_coe_mulVec_commute, ha, eval_zero_is_zero_lie_adjugation_intertwining, neg_zero]

noncomputable def total_degree_sum (D : data_bundle_almost_complex_lattice_automorphic) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (charpoly_coeff_of_ad D.L j).totalDegree

theorem top_degree_poly_nonvanishing (D : data_bundle_almost_complex_lattice_automorphic) (a : vec_2 D.n ℚ) : MvPolynomial.eval a (charpoly_coeff_of_ad D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (charpoly_coeff_of_ad D.L D.n) = MvPolynomial.aeval a (charpoly_coeff_of_ad D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [aeval_charpoly_coeff_ad]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem bounded_coefficient_existence_lie_adjugation_intertwining (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ (x : vec_2 D.n ℝ) (δ : sq_matrix D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.integrality_conditions_main δ y = y ↔ y = x) → transfer_structure_congruence.bounded_rational_submodule (fixed_subspace_of_delta δ) B →
      ∃ t : vec_2 D.n ℤ, E.root_data_structure D ⊤ t x ∧ ∀ i, |t i| ≤ (B + total_degree_sum D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives.exists_integer_vector_sequence D
  refine ⟨c, fun x δ B hδ hx hfix h_maximal => ?_⟩
  have hxV : x ∈ real_span_lie (fixed_subspace_of_delta δ) := real_fixed_point_iff_action_fixes.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ fixed_subspace_of_delta δ, MvPolynomial.eval a (charpoly_coeff_of_ad D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, top_degree_poly_nonvanishing D 0⟩
  have sieve_bound_2 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, top_degree_poly_nonvanishing D 0⟩
  have diag_conjugator_low_eigenvalue : ∀ j < Nat.find ex, ∀ a ∈ fixed_subspace_of_delta δ, MvPolynomial.eval a (charpoly_coeff_of_ad D.L j) = 0 := by
    intro j hj a ha
    by_contra kernel_nonzero
    exact Nat.find_min ex hj ⟨a, ha, kernel_nonzero⟩
  have hsub : D.Sub (fixed_subspace_of_delta δ) := fun u hu u' hu' => mem_fixed_subspace_iff.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, mem_fixed_subspace_iff.1 hu, mem_fixed_subspace_iff.1 hu'])
  have h_dom : D.compatible_tau_lie (fixed_subspace_of_delta δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ real_span_lie (fixed_subspace_of_delta δ), ad D.L ℝ y *ᵥ int_to_rat_coe u ∈ real_span_lie (fixed_subspace_of_delta δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, boolean_component_weight, rfl⟩ := hy
        rw [almost_complex_lattice_automorphic.bounded_lattice_approximation.ad_real_commutes_with_coe, ← almost_complex_lattice_automorphic.bounded_lattice_approximation.rat_coe_mulVec_commute]
        exact almost_complex_lattice_automorphic.bounded_lattice_approximation.toR_mem_span_toR (hsub v boolean_component_weight u hu)
      | zero => simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]
      | add y z _ _ hy hz =>
        rw [almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (charpoly_coeff_of_ad D.L (Nat.find ex)).totalDegree ≤ total_degree_sum D :=
    Finset.single_le_sum (f := fun j => (charpoly_coeff_of_ad D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_v_bound_3, h_bound_61, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hc (fixed_subspace_of_delta δ) x B (total_degree_sum D) _ h_dom h_maximal hκ sieve_bound_2
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (real_fixed_point_iff_action_fixes.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, extend_vanishing_to_top δ x' (connectedComponentIn_subset _ _ hx) hxV _ diag_conjugator_low_eigenvalue t h_v_bound_3 h_bound_61, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
end linear_form_in_ideal

end almost_complex_lattice_automorphic.lie_adjugation_intertwining
