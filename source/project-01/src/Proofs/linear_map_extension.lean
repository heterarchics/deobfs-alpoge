import Proofs.integer_valued_lattice_forms
import Proofs.eigenform_lattice_structure
import Proofs.lattice_sigma_structure
import Proofs.symplectic_sigma_decomposition
import Proofs.theta_nonzero_density

namespace generic_point_structure

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : field_structure_def}
  [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n)}
  {θ' : pair_of_rational_vectors n' → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ' : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n' ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n')} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem map_smul_sigma_decomposition_and_lattice (k : ℕ) (a : pair_of_rational_vectors n) : replace_form (k • a) = (k : ℝ) • replace_form a := by ext <;> simp [replace_form]

omit [DecidableEq n'] [Fintype n'] in
theorem exists_continuous_linear_extension (φ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (replace_form a) = replace_form (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => replace_form (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' replace_form additive_sigma_decomposition_and_lattice).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' replace_form additive_sigma_decomposition_and_lattice).toRatLinearMap.comp φ) fun i => by
      have : replace_form (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [replace_form, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (replace_form (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem periodic_scaled (h : symmetric_positive_definite_imaginary Ω) (l : (n → ℤ) × (n → ℤ)) : sqrt_eight_lambda_eta 1 ((2 : ℝ) • lattice_span l) (relation_data_fast_growing_bounds_algebraic Ω) = relation_data_fast_growing_bounds_algebraic Ω := by
  have := h.gaussian_shift_on_base ((2 : ℤ) • l)
  rw [approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem idempotent_shift (h : symmetric_positive_definite_imaginary Ω) {u l : pair_of_rational_vectors n} (hu : 2 • u ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) (hl : l ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) :
    sqrt_eight_lambda_eta 1 (replace_form (2 • l)) (sqrt_eight_lambda_eta 1 (replace_form u) (relation_data_fast_growing_bounds_algebraic Ω)) = sqrt_eight_lambda_eta 1 (replace_form u) (relation_data_fast_growing_bounds_algebraic Ω) := by
  obtain ⟨z, hz⟩ := integer_valued_sequences.bilinear_form_integer_valued hu hl
  obtain ⟨x, hx⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hl
  have := gaussian_shift_composition 1 (replace_form u) (replace_form (2 • l)) (relation_data_fast_growing_bounds_algebraic Ω)
  rw [map_smul_sigma_decomposition_and_lattice 2 l, hx, Nat.cast_ofNat, periodic_scaled h] at this
  rw [gaussian_shift_composition, map_smul_sigma_decomposition_and_lattice 2 l, hx, Nat.cast_ofNat, this, add_comm, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (replace_form u)]
  congr 1
  refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two z ?_
  rw [← hx, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← sym_eq_inner_product, map_smul_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry]
  push_cast
  ring

theorem transfer_operator_existence (h : structure_sigma_decomposition_and_lattice Ω Ω' φ N) (sym_implies : symmetric_positive_definite_imaginary Ω) (h_is_symm_3 : symmetric_positive_definite_imaginary Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (replace_form a) = replace_form (φ i a)) ∧ ∀ u : ι → pair_of_rational_vectors n', (∀ i, 2 • u i ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n') →
      structure_differentiable_at_zero Ω 1 (fun a => ∏ i, sqrt_eight_lambda_eta 1 (replace_form (u i)) (relation_data_fast_growing_bounds_algebraic Ω') (T i a)) ∧ ∀ l, sqrt_eight_lambda_eta 1 (((2 * N : ℕ) : ℝ) • lattice_span l)
        (fun a => ∏ i, sqrt_eight_lambda_eta 1 (replace_form (u i)) (relation_data_fast_growing_bounds_algebraic Ω') (T i a)) = fun a => ∏ i, sqrt_eight_lambda_eta 1 (replace_form (u i)) (relation_data_fast_growing_bounds_algebraic Ω') (T i a) := by
  choose T hT using fun i => exists_continuous_linear_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_eq_inner_product]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨structure_differentiable_at_zero.prod_2 sym_implies (l := fun _ => 1) (fun _ => h_is_symm_3)
    (fun _ => h_is_symm_3.c_prime_is_valid.sqrt_eight_lambda_eta h_is_symm_3 _) (fun i => (T i).toLinearMap) A (fun i x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on
      (p := fun x => affine_transform Ω' (T i x) = A i *ᵥ affine_transform Ω x) x
      (isClosed_eq (by unfold affine_transform cast_to_complex; fun_prop) (by unfold affine_transform cast_to_complex; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (approximation_hypotheses_valuation_definitions.is_rat_theta_exponential_symmetry_2 l)
  have period_matrix_col0 := integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, hw⟩
  rw [sqrt_eight_lambda_eta, ← s, ← hw, ← map_smul_sigma_decomposition_and_lattice, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (idempotent_shift h_is_symm_3 (hu i) (h.den i w period_matrix_col0)) _

noncomputable def bilinear_exponential_form (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) (b a : pair_of_rational_vectors n) : algebraic_closure_Q_galois_stabilizer_arithmetic := E (cross_term_matrix b a) * θ (a + b)

omit [DecidableEq n] in
theorem equals_c_times_e (k : noetherian_condition e Ω c E θ) (b a : pair_of_rational_vectors n) :
    sqrt_eight_lambda_eta 1 (replace_form b) (relation_data_fast_growing_bounds_algebraic Ω) (replace_form a) = c * e (bilinear_exponential_form E θ b a) := by
  rw [sqrt_eight_lambda_eta, ← additive_sigma_decomposition_and_lattice, k.coefficient_true_branch, bilinear_exponential_form, map_mul, k.ex, sym_eq_inner_product, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem equals_sigma_decomposition_and_lattice {m : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms n m) : replace_form (project_to_tail b) = scaled_y0 b := by ext <;> simp [replace_form, project_to_tail, scaled_y0]

theorem kernel_evaluation_at_half (k : noetherian_condition e Ω c E θ) (a : pair_of_rational_vectors n) (b : extended_index_type_sieve_bilinear_intersection_axioms n 2) :
    ring_automorphism_lifting.K.to_int_finsupp 2 Ω (replace_form ((2 : ℚ)⁻¹ • a)) b = c * e (bilinear_exponential_form E θ (project_to_tail b) a) := by
  rw [ring_automorphism_lifting.K.to_int_finsupp, ← map_smul_sigma_decomposition_and_lattice, ← equals_sigma_decomposition_and_lattice, equals_c_times_e k, two_nsmul, ← add_smul]
  norm_num

theorem nonvanishing_bilinear_form (k : noetherian_condition e Ω c E θ) (a : pair_of_rational_vectors n) : ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n 2, c * e (bilinear_exponential_form E θ (project_to_tail b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.vector_x_one_ne_zero even_two two_ne_zero _)).imp fun b h => kernel_evaluation_at_half k a b ▸ h

theorem structure_sigma_decomposition_and_lattice.sum_adjugate_product_bound (h : structure_sigma_decomposition_and_lattice Ω Ω' φ N) (sym_implies : symmetric_positive_definite_imaginary Ω) (k' : noetherian_condition e Ω' c' E θ') :
    ∃ (y : pair_of_rational_vectors n) (u : pair_of_rational_vectors n') (d : ℂ), (2 * N) • y ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n ∧ 2 • u ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n' ∧
      ∀ a, relation_data_fast_growing_bounds_algebraic Ω (replace_form a) = d * e (∑ b : extended_index_type_sieve_bilinear_intersection_axioms n (2 * N),
        let x := (2 * N) • project_to_tail b
        E (x.1 ⬝ᵥ x.2 + cross_term_matrix x a + cross_term_matrix y (a + x)) *
          ∏ i, E (cross_term_matrix u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := transfer_operator_existence h sym_implies k'.sg
  obtain ⟨β, hβ⟩ := nonvanishing_bilinear_form k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => project_to_tail β) fun i => integer_valued_sequences.smul_representative_mem two_ne_zero _
  have v : ∀ a, ∏ i, sqrt_eight_lambda_eta 1 (replace_form (project_to_tail β)) (relation_data_fast_growing_bounds_algebraic Ω') (T i (replace_form a)) =
      c' ^ Fintype.card ι * e (∏ i, bilinear_exponential_form E θ' (project_to_tail β) (φ i a)) := fun a => by
    simp only [t1, equals_c_times_e k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, sqrt_eight_lambda_eta 1 (replace_form (project_to_tail β)) (relation_data_fast_growing_bounds_algebraic Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (replace_form a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using approximation_hypotheses_valuation_definitions.theta_projection_eigenvalue sym_implies (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (approximation_hypotheses_valuation_definitions.theta_projection_sum_identity (m := 2 * N) (F := F)) (replace_form 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-project_to_tail b, project_to_tail β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (integer_valued_sequences.smul_representative_mem N2 b), integer_valued_sequences.smul_representative_mem two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (replace_form (a - project_to_tail b))
  rw [Pi.smul_apply, sqrt_eight_lambda_eta, ← equals_sigma_decomposition_and_lattice, ← additive_sigma_decomposition_and_lattice, sub_add_cancel, sym_eq_inner_product, smul_eq_mul, approximation_hypotheses_valuation_definitions.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : lattice_span (approximation_hypotheses_valuation_definitions.up x) = replace_form ((2 * N) • project_to_tail x) := by
    rw [map_smul_sigma_decomposition_and_lattice, equals_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.eq_scaled_up, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((approximation_hypotheses_valuation_definitions.up x).1 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up x).2 : ℤ) : ℂ) =
      (((2 * N) • project_to_tail x).1 ⬝ᵥ ((2 * N) • project_to_tail x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • project_to_tail x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [approximation_hypotheses_valuation_definitions.up, dotProduct]
  simp only [Pi.smul_apply, approximation_hypotheses_valuation_definitions.S, sqrt_eight_lambda_eta, smul_eq_mul, e₁, e₂, ← equals_sigma_decomposition_and_lattice, ← additive_sigma_decomposition_and_lattice, sym_eq_inner_product, v]
  generalize (2 * N) • project_to_tail x = w, project_to_tail b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← approximation_hypotheses_valuation_definitions.ex_additive_law, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← approximation_hypotheses_valuation_definitions.ex_additive_law]
  congr 2
  simp only [cross_term_matrix, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end generic_point_structure
