import Proofs.lie_representation_classification
import Proofs.lie_algebra_structure
import Proofs.exp_conjugation_psi_posdef

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.S
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.M
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element height_growth_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs)
open LT.A (fixed_weight_structure transcendental_witness)
open Top.U (p_adic_val map_int_poly_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : filtration_structure_filtration_weight_decomposition} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ}
  {z : sq_matrix m ℝ} {n : fixed_weight_structure → ℤ} {K : normal_basis_data E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : fixed_weight_structure → algebraic_structure_data_centralizer_adjoin_approximation ι} {c : sq_matrix m ℂ}

section
variable (u v : sq_matrix m ℚ) (u' v' : sq_matrix m ℝ)
theorem mapMatrix_mul : map_ofReal_formula (u * v) = map_ofReal_formula u * map_ofReal_formula v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem mapMatrix_add_x : map_ofReal_formula (u + v) = map_ofReal_formula u + map_ofReal_formula v := Matrix.map_add _ Rat.cast_add _ _
theorem mapMatrix_sub_x : map_ofReal_formula (u - v) = map_ofReal_formula u - map_ofReal_formula v := Matrix.map_sub _ Rat.cast_sub _ _
theorem mapMatrix_zero_x : map_ofReal_formula (0 : sq_matrix m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem mapMatrix_transpose : map_ofReal_formula uᵀ = (map_ofReal_formula u)ᵀ := rfl
theorem mapMatrix_injective : Function.Injective (map_ofReal_formula : sq_matrix m ℚ → _) := map_injective Rat.cast_injective
def real_cast_bound_at_level : sq_matrix m ℝ →+* sq_matrix m ℂ := ofRealHom.mapMatrix
theorem map_r_matrix_injective : Function.Injective (real_cast_bound_at_level : sq_matrix m ℝ → _) := map_injective ofReal_injective
theorem ofReal_conj_compatibility : real_cast_bound_at_level (over_morphism_component_properties u) = map_ofReal_formula u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem ofReal_transpose : real_cast_bound_at_level u'ᵀ = (real_cast_bound_at_level u')ᵀ := rfl
theorem ofReal_trace : (real_cast_bound_at_level u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem mapMatrix_linear_combination (x : vec_2 D.n ℚ) : map_ofReal_formula (∑ k, x k • ϱ k) = complex_matrix_linear_combination ϱ (p_adic_val ℂ x) := by ext; simp [map_ofReal_formula, complex_matrix_linear_combination, p_adic_val, Matrix.sum_apply]
theorem approx_sum_type_extend (x : vec_2 D.n ℝ) : real_cast_bound_at_level (∑ k, x k • over_morphism_component_properties (ϱ k)) = complex_matrix_linear_combination ϱ (unit_conjugate x) := by ext; simp [real_cast_bound_at_level, map_ofReal_formula, over_morphism_component_properties, complex_matrix_linear_combination, unit_conjugate, Matrix.sum_apply]
theorem coe_single_eq_algebraMap_single (i) : complex_matrix_linear_combination ϱ (Pi.single i 1) = map_ofReal_formula (ϱ i) := by simp [complex_matrix_linear_combination, Pi.single_apply]
theorem coe_single_eq_id_single {k : ℕ} (i : Fin k) : p_adic_val ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [p_adic_val, Pi.single_apply, apply_ite]
theorem gal_action_fixes_coe_rational_vector {k : ℕ} (σ : fixed_weight_structure) (x : vec_2 k ℚ) : σ ∘ p_adic_val ℂ x = p_adic_val ℂ x := funext fun _ => map_ratCast σ _
theorem gal_commutes_with_matrix_mulVec {k l : ℕ} (σ : fixed_weight_structure) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (map_ofReal_formula t *ᵥ x) = map_ofReal_formula t *ᵥ σ ∘ x := Top.U.reindexed_product_function σ x
theorem matrix_mulVec_coe_commutes {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : map_ofReal_formula t *ᵥ p_adic_val ℂ x = p_adic_val ℂ (t *ᵥ x) := Top.U.matrix_rat_cast_vec_mul t x
theorem map_mulVec_2 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : unit_conjugate (integrality_conditions_main t x) = map_ofReal_formula t *ᵥ unit_conjugate x :=
  funext fun i => by simp [unit_conjugate, integrality_conditions_main, map_ofReal_formula, mulVec, dotProduct]
def block_diag (σ : fixed_weight_structure) : algebraic_structure_data_centralizer_adjoin_approximation ι ≃+* algebraic_structure_data_centralizer_adjoin_approximation ι := σ.mapMatrix
theorem map_eq_mapMatrix (σ : fixed_weight_structure) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) : Y.map σ = block_diag σ Y := rfl
theorem graded_pair_smul (σ : fixed_weight_structure) (w : ℂ) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) : block_diag σ (w • Y) = σ w • block_diag σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem mapMatrix_symm_left_inv (σ : fixed_weight_structure) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) : block_diag σ (block_diag σ.symm Y) = Y := (block_diag σ).apply_symm_apply Y
theorem mapMatrix_symm_right_inv (σ : fixed_weight_structure) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) : block_diag σ.symm (block_diag σ Y) = Y := (block_diag σ).symm_apply_apply Y
theorem mapMatrix_diagonal (σ : fixed_weight_structure) (d : ι → ℂ) : block_diag σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem mapMatrix_fixes_lie_rep_solution_2 (σ : fixed_weight_structure) (U : Finset ι) : block_diag σ (linear_map_lift U) = linear_map_lift U := by simp [linear_map_lift, mapMatrix_diagonal, apply_ite σ]
theorem mapMatrix_fixes_lie_rep_solution_3 (σ : fixed_weight_structure) (d : ι → ℤ) : block_diag σ (digit_weighted_with_piecewise_gamma d) = digit_weighted_with_piecewise_gamma d := by simp [digit_weighted_with_piecewise_gamma, mapMatrix_diagonal]
theorem mapMatrix_trace (σ : fixed_weight_structure) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) : (block_diag σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem map_star_one_smul (w : ℂ) : (w • (1 : algebraic_structure_data_centralizer_adjoin_approximation ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem indicator_idempotent_lie_rep_solution (U : Finset ι) : linear_map_lift U * linear_map_lift U = linear_map_lift U := by
  rw [linear_map_lift, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem complement_indicator_formula (U : Finset ι) : trace_sequence U = 1 - (linear_map_lift U + linear_map_lift U) := by
  rw [trace_sequence, linear_map_lift, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem complement_indicator_idempotent (U : Finset ι) : trace_sequence U * trace_sequence U = 1 := by
  rw [trace_sequence, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem commutation_equivalence {U : Finset ι} {Y : algebraic_structure_data_centralizer_adjoin_approximation ι} : Y * trace_sequence U = trace_sequence U * Y ↔ Y * linear_map_lift U = linear_map_lift U * Y := by
  rw [complement_indicator_formula, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem indicator_in_subalgebra (U : Finset ι) : entries_in_ring E (linear_map_lift U) := fun p q => by
  rw [linear_map_lift, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem quadratic_form_indicator {U : Finset ι} {e : sq_matrix m ℚ} (r : point_satisfies_conditions β (linear_map_lift U) e) : Q β (fun _ => linear_map_lift U) (map_ofReal_formula e) := (Q.proportional_entries_from r).congr fun σ => mapMatrix_fixes_lie_rep_solution_2 σ U
variable (ρ) in
def filter_add_step (σ : fixed_weight_structure) (x : vec_2 D.n ℂ) : algebraic_structure_data_centralizer_adjoin_approximation ι := block_diag σ (ρ (σ.symm ∘ x))
theorem matrix_representation_expansion (σ : fixed_weight_structure) (x) : filter_add_step ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [filter_add_step, ← map_eq_mapMatrix, coefficient_map_commutes ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem quadratic_form_representation (r : ∀ k, point_satisfies_conditions β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => filter_add_step ρ σ x) (complex_matrix_linear_combination ϱ x) :=
  (Q.height_sum_le_bounded_arithmetic_instances_3 (fun k => Q.proportional_entries_from (r k)) x).congr fun σ => (matrix_representation_expansion σ x).symm
section
variable (R : algebraic_conditions D J E h ν 𝔪 ρ)
include R
theorem respects_commutator (σ x y) : filter_add_step ρ σ (ad D.L ℂ x *ᵥ y) = filter_add_step ρ σ x * filter_add_step ρ σ y - filter_add_step ρ σ y * filter_add_step ρ σ x := by
  simp only [filter_add_step, star_commutes_with_ad_mul_vec, R.lie, map_sub, map_mul]
theorem representation_injective {x y} (e : ∀ σ, filter_add_step ρ σ x = filter_add_step ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((block_diag σ.symm).injective (e σ.symm)))
theorem rho_injective_on_vectors {x y} (e : ρ (p_adic_val ℂ x) = ρ (p_adic_val ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (representation_injective R (x := p_adic_val ℂ x) (y := p_adic_val ℂ y) fun σ => by rw [filter_add_step, filter_add_step, gal_action_fixes_coe_rational_vector, gal_action_fixes_coe_rational_vector, e]) k)
theorem anticommutation_relation_lie_rep_solution (δ : ℂ) (σ x) : (filter_add_step ρ (conjugate_tau σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * filter_add_step ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.ad_L_anticommutes_with (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.matrix_eq_entrywise _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [matrix_representation_expansion, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, conjugate_tau σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem bottom_iff_le_closure {σ : fixed_weight_structure} {C : algebraic_structure_data_centralizer_adjoin_approximation ι} : main_structure_valuation_subgroup_factorization 𝔪 (block_diag σ.symm C) ↔ ∀ x, C * filter_add_step ρ σ x = filter_add_step ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, mapMatrix_symm_left_inv] using! congrArg (block_diag σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [filter_add_step, star_right_inverse, map_mul, mapMatrix_symm_right_inv] using congrArg (block_diag σ.symm) (k (σ ∘ x))
theorem index_type_nonempty : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure hensel_lift_structure : Prop where
  product_height : main_structure_graded_algebra_evaluation_complex J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.period_domain_seminorm_axiom_bundle β γ K
  semiconj_map : Q β (fun σ => σ α • 1) (map_ofReal_formula a)
  embed_to_r_vector : map_ofReal_formula ψ = neighborhood_structure β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : fixed_weight_structure, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : fixed_weight_structure) p, star (σ (δ * h p)) = -σ (δ * h p)
  lifted_point_value : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : fixed_weight_structure) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem main_structure_holds (M : main_structure_graded_algebra_evaluation_complex J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : normal_basis_data E), ∃ γ α δ, hensel_lift_structure J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold, implies_nine_le, c1, c2, abs_le_one_cases⟩ := M.fr
  have s := M.matrix_int_to_zmod.1.mem.2.1.2.2
  have k := M.matrix_int_to_zmod.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩, (Q.proportional_entries_from poly_struct_invariance).congr fun σ => (graded_pair_smul σ _ _).trans (by rw [map_one]),
    le_two_pow_T.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨p_adic_quotient_comp, implies_nine_le⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem h_bound_le_threshold (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem h_bound_le_threshold (k p).1, abs_le_one_cases⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (bound_iterated q p)).2]
  rfl
namespace hensel_lift_structure
variable (k : hensel_lift_structure J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem map_to_real_x (x) : Q β (fun σ => filter_add_step ρ σ x) (complex_matrix_linear_combination ϱ x) := quadratic_form_representation k.product_height.t_pow_r_eq x
theorem q_form_on_scaled_imaginary_element : Q β (fun σ => I • digit_weighted_with_piecewise_gamma fun p => 2 * n σ + 1 - 2 * ν σ p) (real_cast_bound_at_level (eval2_hom_from_subring ϱ z J)) := fun σ => (k.product_height.integral_matrix_properties σ).2
theorem zeta_first_n_coords : ∃ w : fixed_weight_structure → ℝ, Q β (fun σ => (I * w σ) • 1) (real_cast_bound_at_level z) := by
  choose w e using fun σ => (k.product_height.integral_matrix_properties σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem scaled_matrix {w : fixed_weight_structure → ℂ} {b : sq_matrix m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem zero_linear_map (σ : fixed_weight_structure) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem p_adic_span_submodule (x y) : complex_matrix_linear_combination ϱ (ad D.L ℂ x *ᵥ y) = complex_matrix_linear_combination ϱ x * complex_matrix_linear_combination ϱ y - complex_matrix_linear_combination ϱ y * complex_matrix_linear_combination ϱ x :=
  k.f.ext (k.map_to_real_x _) (((k.map_to_real_x x).mul (k.map_to_real_x y)).sub_2 ((k.map_to_real_x y).mul (k.map_to_real_x x))) fun σ => respects_commutator k.product_height.matrix_int_to_zmod.1 σ x y
theorem ad_L_anticommutes_with (x) : (complex_matrix_linear_combination ϱ x)ᵀ * map_ofReal_formula ψ + map_ofReal_formula ψ * complex_matrix_linear_combination ϱ x = 0 := by
  rw [k.embed_to_r_vector]; exact descent_quadratic_form_anticommutator (k.map_to_real_x x) fun σ => anticommutation_relation_lie_rep_solution k.product_height.matrix_int_to_zmod.1 δ σ x
theorem int_to_rat_coe (e : c * map_ofReal_formula a = map_ofReal_formula a * c) : ∃ X, Q β X c := ⟨_, k.f.mapped_G_satisfies_condition k.pr k.semiconj_map e⟩
theorem scalar_form_under_central_commutation (u : Q β X c) (e : ∀ x, c * complex_matrix_linear_combination ϱ x = complex_matrix_linear_combination ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.product_height.matrix_int_to_zmod.2 _ ((bottom_iff_le_closure k.product_height.matrix_int_to_zmod.1).2 fun x => k.f.inj (u.mul (k.map_to_real_x x)) ((k.map_to_real_x x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← mapMatrix_symm_left_inv σ (X σ), q, graded_pair_smul, map_one]⟩
theorem idempotent_commutation_properties {U : Finset ι} {e : sq_matrix m ℚ} (r : point_satisfies_conditions β (linear_map_lift U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := quadratic_form_indicator r
  refine ⟨mapMatrix_injective ((mapMatrix_mul _ _).trans (k.f.ext (q.mul q) q fun _ => indicator_idempotent_lie_rep_solution U)), mapMatrix_injective ?_, mapMatrix_injective (by
    rw [mapMatrix_mul, mapMatrix_mul, k.scaled_matrix k.semiconj_map q])⟩
  rw [mapMatrix_mul, mapMatrix_mul, mapMatrix_transpose, k.embed_to_r_vector, ← mul_one (_ * neighborhood_structure _ _ _), descent_quadratic_form_mul .one_2 q, ← one_mul (neighborhood_structure β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), descent_quadratic_form_mul q .one_2]
  simp [linear_map_lift, mul_comm]
end hensel_lift_structure
end almost_complex_lattice_automorphic.matrix_factorization_inductive.S
