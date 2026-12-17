import Proofs.quadratic_form_adjoint_action
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.nat_le_mul_class
open Matrix NumberField basis_good_condition
open L (parabolic_automorphism_structure left_mult_conjugation ad_antisymmetric_simultaneous_diagonalization_lie ad_smul_linear_bilinear_symplectic_bounds ad_subtractive_simultaneous_diagonalization_lie ad_additive_adjoint_structure_constants ad_finset_sum ad_zero_simultaneous_diagonalization_lie dot_product_symmetry ad_transpose_anti_commute)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula evaluation_norm_bound)
open W (integrality_conditions_main)
section
variable {n m : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac m} {T : Submodule ℂ (vec_2 n ℂ)} (R : weight_space_structure L T) {e ε π : sq_matrix n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : is_isomorphism_data L L₁ J J' ε) {Y : vec_2 m ℂ} {u : vec_2 n ℂ}
include p
end
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
theorem bracket_vanishing_membership [fast_growing_bounds_algebraic.T.Sc] (M_of : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_2_commutator_property) (instance_algebraic_integer_cardinality_3 : product_formula_bound) (auxiliary_result_B : uniform_bounded_prime_existence) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.linear_recurrence_and_polynomial_bounds := by
  intro c c₁
  refine (M_of c₁).compose_bounded_search_witness fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e coordinate_cell pa submatrix_2
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := finite_dimensional_join s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1
  have q0 := κ.b.quarter_min.2.1
  have coefficient_inl : map_ofReal_formula (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (unit_conjugate (int_to_rat_coe y')) := map_ad_map (Rat.castHom ℂ) y'
  have param_b_n_k_product : IsNilpotent (ad κ.D₁.L ℂ (unit_conjugate (int_to_rat_coe y'))) := coefficient_inl ▸ coordinate_cell.map (Rat.castHom ℂ).mapMatrix
  have ce := centralizer_zero s.R' p (int_weight_to_lie s mod_p_ring_hom) param_b_n_k_product (coefficient_inl ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y')) = κ.b.J'.map σ *ᵥ unit_conjugate (int_to_rat_coe y') := fun σ =>
    (map_mulVec_commute_spectral_height_and_semilinear_maps σ _ (unit_conjugate (int_to_rat_coe y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => valuation_power_decay s.R' (p.map σ) (r := int_to_rat_coe y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.quarter_min.2.2.1.2.2.2.1 _ s.scaling_factor_existence.2.1.pt.1.1)) (by
      rw [approximation_data_weight_decomposition_proximity.x', integrality_conditions_main, L.mat_vec_mul_commutes_real_embedding, show Matrix.map _ Complex.ofReal = (matrix_int_cast ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [matrix_int_cast],
        mulVec_mulVec, ← bounded_mat_mul, left_cancel_J_mul_Jprime p κ.b.pair_element.2.2.2.1]
      exact projection_preserves_T s.R' (p.map σ).e (L.lie_algebra_galois_descent.2 fun φ =>
        L.toR_mem_span_toR.1 s.scaling_factor_existence.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (replace_form s κ.b.rat.1 σ) (replace_form s κ.b.rat.2.1 σ) k (s.scaling_factor_existence.2.1.pr k).2.2.2.2.1
  have le_add_dup : ∀ (l : e7_structure) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (evaluated_family_in_kernel D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ unit_conjugate (int_to_rat_coe y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [pure_shimura_bounds_composite_structure.valuation_inverse_formula_approximation_and_galois_equivariance _ h]; exact one_le_pow₀ (height_one_inv_le_two l)
    have alg_independent_y : OpSubgroupStructure (p_adic_val l) 1 (Rat.castHom ℚ_[l] ∘ cast_vec_int_to_rat y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have eval_mv_poly_map : Rat.castHom ℚ_[l] ∘ y' = (shifted_finsupp_construction l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ cast_vec_int_to_rat y) := e ▸ map_mulVec_commute_spectral_height_and_semilinear_maps _ _ _
    rw [show unit_conjugate (int_to_rat_coe y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, bound_upper_root_height_bounds_3, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine valuation_bound_padic κ auxiliary_result_B m (by positivity) ce (fun z => mem_filter_decreasing (sp l m k ((κ.on l m).2.2.1 ▸ bound_upper_root_height_bounds_3) _ z ?_) ?_) σ j
      · rw [eval_mv_poly_map, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring kK.1.2.1.1 alg_independent_y one_pos.le one_pos.le
      · rw [pow_mul', ← pure_shimura_bounds_composite_structure.valuation_inverse_formula_approximation_and_galois_equivariance (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine extract_witness_from_existential_bounded_field_degree_framework κ auxiliary_result_B _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [eval_mv_poly_map]
      refine (lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring ((tr.2.2 l).1 m).1 alg_independent_y (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← valuation_of_natural_at_least_one_over_n (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have block_determinant_construction : ∀ k, (κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      action_preserves_membership (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * evaluated_family_in_kernel D.L (s.R'.π j) (κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (block_determinant_construction k)
        (action_preserves_membership (A := transpose_relation D.L ℂ) (fun _ _ => intCast_mem _ _) (action_preserves_membership (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.scaling_factor_existence.2.1.pr j).2.2.1 a b)) block_determinant_construction) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * evaluated_family_in_kernel D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ unit_conjugate (int_to_rat_coe y')) := fun φ => by
      obtain ⟨σ, h⟩ := lie_adjugation_intertwining.contraction_like_map.ring_hom_extension_exists (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.scaling_factor_existence.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [quadratic_form_ring_equiv_compat, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ evaluation_norm_bound κ.D₁ κ.x' (int_to_rat_coe y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := instance_algebraic_integer_cardinality_3 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * evaluation_norm_bound κ.D₁ κ.x' (int_to_rat_coe y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (le_add_dup ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) submatrix_2 Module.finrank_pos.ne').not_ge this)
  have t := lift_zero_mem s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y') = 0 := L.ad_trivial_kernel D.mem (matrix_eq_of_agree_on_basis s.R' (fun b w => by rw [zero_mulVec, (s.R'.span_covers_top _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.span_covers_top _ t).2 k).1, nil' p param_b_n_k_product (s.R'.existence_of_commuting_projection k).1 ((s.R'.span_covers_top _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (ultrametric_alg_closed_embedding κ.b fun σ => by rw [← sY, u, pure_shimura_bounds_composite_structure.f_comp_zero]) k))
  have : cast_vec_int_to_rat y = 0 := by rw [← one_mulVec (cast_vec_int_to_rat y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end almost_complex_lattice_automorphic.weight_decomposition_proximity.nat_le_mul_class
