import Proofs.abelian_variety_heights_2
import Proofs.algebraic_closure_embedding_3
import Proofs.theta_series_quadratic_forms_2
import Proofs.theta_nonzero_density
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.height_logheight_formula_instance (he : theta_abelian_variety_heights.height_logheight_formula) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) : theta_abelian_variety_heights.height_bound_dual_implication := by
  intro g e W c ε θ ex_mem_degree_sum R H hR ev derivation_ideal_power L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := number_field_embedding_lifting.prime_subfield_ring_hom e i
  choose ζ hζ derivative_bound_2 using fun b : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R => number_field_embedding_lifting.exists_root_extending_independent_tuple e (by positivity : 0 < 2 * R ^ 2) (matrix_quadratic_forms_2.root_of_unity_order_bound_matrix_quadratic_forms b)
  have eq_scaled_up : ∀ b : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R, ring_automorphism_lifting.K.scaled_y0 b = vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail b) := fun b =>
    Prod.ext (funext fun i => by simp [ring_automorphism_lifting.K.scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail]) (funext fun i => by simp [ring_automorphism_lifting.K.scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail])
  have eq : ∀ b, κ * i (y b) = matrix_quadratic_forms_2.bilinear_form_evaluation_matrix_quadratic_forms b * ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic W (ring_automorphism_lifting.K.scaled_y0 b) := fun b =>
    (congrFun hy b).symm.trans (matrix_quadratic_forms_2.twisted_eval_symmetric_case ex_mem_degree_sum.sg.1 b)
  have kappa_witness : κ ≠ 0 := fun q => ring_automorphism_lifting.K.symmetric_positive_definite_imaginary.vector_x_one_ne_zero ex_mem_degree_sum.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic W (ring_automorphism_lifting.K.scaled_y0 b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [ring_automorphism_lifting.K.to_int_finsupp, ring_automorphism_lifting.K.sqrt_eight_lambda_eta, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R)
  have val : ∀ b, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε θ ((1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail (σ.symm (σ b))) 0 = θ (vanishing_ideal_cone_geometry.project_to_tail b) := fun b => by
    have p0 : vanishing_ideal_cone_geometry.project_to_tail (0 : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [vanishing_ideal_cone_geometry.project_to_tail]) (funext fun i => by simp [vanishing_ideal_cone_geometry.project_to_tail])
    have e0 : ε 0 = 1 := e.injective (by rw [ex_mem_degree_sum.ex]; simp [ring_automorphism_lifting.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail b = vanishing_ideal_cone_geometry.project_to_tail b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : vanishing_ideal_cone_geometry.cross_term_matrix 0 (vanishing_ideal_cone_geometry.project_to_tail b) = 0 := by simp [vanishing_ideal_cone_geometry.cross_term_matrix]
    rw [σ.symm_apply_apply, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, p0, e1, add_zero, e2, e0, one_mul]
  have hz : theta_abelian_variety_heights.ht (fun b => ζ b * θ (vanishing_ideal_cone_geometry.project_to_tail b)) ≤ H :=
    ((hk (Fin n × ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) _ (fun p => vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε θ ((1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail (σ.symm p.1)) p.2) fun b => ζ b * θ (vanishing_ideal_cone_geometry.project_to_tail b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (derivation_ideal_power n fun k => (1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail (σ.symm k))
  have hy' : theta_abelian_variety_heights.ht (j ∘ y) ≤ H := by
    rcases number_field_embedding_lifting.G_base_constant e (y := j ∘ y) (z := fun b => ζ b * θ (vanishing_ideal_cone_geometry.project_to_tail b)) (c := c) kappa_witness
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, derivative_bound_2, eq_scaled_up, ex_mem_degree_sum.coefficient_true_branch]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (vanishing_ideal_cone_geometry.project_to_tail b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith
