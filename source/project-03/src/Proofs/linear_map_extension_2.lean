import Proofs.integer_valued_lattice_forms
import Proofs.eigenform_lattice_structure
import Proofs.lattice_sigma_structure
import Proofs.symplectic_sigma_decomposition
import Proofs.theta_nonzero_density

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : intermediate_field_Q_galois_stabilizer_arithmetic}
  [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n)}
  {θ' : pair_of_rational_vectors n' → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ' : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n' ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n')} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ}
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

theorem periodic_scaled (h : symmetric_positive_definite_imaginary Ω) (l : (n → ℤ) × (n → ℤ)) : alg_ev_map 1 ((2 : ℝ) • energy_vector l) (gaussian_lattice_product Ω) = gaussian_lattice_product Ω := by
  have := h.gaussian_shift_on_base ((2 : ℤ) • l)
  rw [approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem idempotent_shift (h : symmetric_positive_definite_imaginary Ω) {u l : pair_of_rational_vectors n} (hu : 2 • u ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) (hl : l ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) :
    alg_ev_map 1 (replace_form (2 • l)) (alg_ev_map 1 (replace_form u) (gaussian_lattice_product Ω)) = alg_ev_map 1 (replace_form u) (gaussian_lattice_product Ω) := by
  obtain ⟨z, hz⟩ := integer_valued_sequences.bilinear_form_integer_valued hu hl
  obtain ⟨x, hx⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hl
  have := gaussian_shift_composition 1 (replace_form u) (replace_form (2 • l)) (gaussian_lattice_product Ω)
  rw [map_smul_sigma_decomposition_and_lattice 2 l, hx, Nat.cast_ofNat, periodic_scaled h] at this
  rw [gaussian_shift_composition, map_smul_sigma_decomposition_and_lattice 2 l, hx, Nat.cast_ofNat, this, add_comm, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (replace_form u)]
  congr 1
  refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two z ?_
  rw [← hx, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← sym_eq_inner_product, map_smul_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry]
  push_cast
  ring

theorem transfer_operator_existence (h : structure_sigma_decomposition_and_lattice Ω Ω' φ N) (sym_implies : symmetric_positive_definite_imaginary Ω) (h_is_symm_2 : symmetric_positive_definite_imaginary Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (replace_form a) = replace_form (φ i a)) ∧ ∀ u : ι → pair_of_rational_vectors n', (∀ i, 2 • u i ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n') →
      structure_differentiable_at_zero Ω 1 (fun a => ∏ i, alg_ev_map 1 (replace_form (u i)) (gaussian_lattice_product Ω') (T i a)) ∧ ∀ l, alg_ev_map 1 (((2 * N : ℕ) : ℝ) • energy_vector l)
        (fun a => ∏ i, alg_ev_map 1 (replace_form (u i)) (gaussian_lattice_product Ω') (T i a)) = fun a => ∏ i, alg_ev_map 1 (replace_form (u i)) (gaussian_lattice_product Ω') (T i a) := by
  choose T hT using fun i => exists_continuous_linear_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_eq_inner_product]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨structure_differentiable_at_zero.finset_prod_x sym_implies (l := fun _ => 1) (fun _ => h_is_symm_2)
    (fun _ => h_is_symm_2.gaussians_is_gaussian.alg_ev_map h_is_symm_2 _) (fun i => (T i).toLinearMap) A (fun i x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on
      (p := fun x => affine_transform Ω' (T i x) = A i *ᵥ affine_transform Ω x) x
      (isClosed_eq (by unfold affine_transform embed_real_to_complex_complex_exponential_fundamentals; fun_prop) (by unfold affine_transform embed_real_to_complex_complex_exponential_fundamentals; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (approximation_hypotheses_valuation_definitions.is_rat_theta_exponential_symmetry_2 l)
  have period_matrix_col0 := integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, hw⟩
  rw [alg_ev_map, ← s, ← hw, ← map_smul_sigma_decomposition_and_lattice, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (idempotent_shift h_is_symm_2 (hu i) (h.den i w period_matrix_col0)) _

noncomputable def bilinear_exponential_form (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) (b a : pair_of_rational_vectors n) : algebraic_closure_Q_galois_stabilizer_arithmetic := E (alternating_dot_product b a) * θ (a + b)

omit [DecidableEq n] in
theorem equals_c_times_e (k : eigenform_compatibility_structure e Ω c E θ) (b a : pair_of_rational_vectors n) :
    alg_ev_map 1 (replace_form b) (gaussian_lattice_product Ω) (replace_form a) = c * e (bilinear_exponential_form E θ b a) := by
  rw [alg_ev_map, ← additive_sigma_decomposition_and_lattice, k.sc_nnreal, bilinear_exponential_form, map_mul, k.ex, sym_eq_inner_product, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem equals_sigma_decomposition_and_lattice {m : ℕ} (b : connected_decomposition_group_action n m) : replace_form (scaled_rational_vector_pair b) = scaled_base_point b := by ext <;> simp [replace_form, scaled_rational_vector_pair, scaled_base_point]

theorem kernel_evaluation_at_half (k : eigenform_compatibility_structure e Ω c E θ) (a : pair_of_rational_vectors n) (b : connected_decomposition_group_action n 2) :
    ring_automorphism_lifting.K.one_point_coords 2 Ω (replace_form ((2 : ℚ)⁻¹ • a)) b = c * e (bilinear_exponential_form E θ (scaled_rational_vector_pair b) a) := by
  rw [ring_automorphism_lifting.K.one_point_coords, ← map_smul_sigma_decomposition_and_lattice, ← equals_sigma_decomposition_and_lattice, equals_c_times_e k, two_nsmul, ← add_smul]
  norm_num

theorem nonvanishing_bilinear_form (k : eigenform_compatibility_structure e Ω c E θ) (a : pair_of_rational_vectors n) : ∃ b : connected_decomposition_group_action n 2, c * e (bilinear_exponential_form E θ (scaled_rational_vector_pair b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.even_index_theta_nonzero even_two two_ne_zero _)).imp fun b h => kernel_evaluation_at_half k a b ▸ h

theorem structure_sigma_decomposition_and_lattice.theta_series_transformation_sigma_decomposition_and_lattice (h : structure_sigma_decomposition_and_lattice Ω Ω' φ N) (sym_implies : symmetric_positive_definite_imaginary Ω) (k' : eigenform_compatibility_structure e Ω' c' E θ') :
    ∃ (y : pair_of_rational_vectors n) (u : pair_of_rational_vectors n') (d : ℂ), (2 * N) • y ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n ∧ 2 • u ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n' ∧
      ∀ a, gaussian_lattice_product Ω (replace_form a) = d * e (∑ b : connected_decomposition_group_action n (2 * N),
        let x := (2 * N) • scaled_rational_vector_pair b
        E (x.1 ⬝ᵥ x.2 + alternating_dot_product x a + alternating_dot_product y (a + x)) *
          ∏ i, E (alternating_dot_product u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := transfer_operator_existence h sym_implies k'.sg
  obtain ⟨β, hβ⟩ := nonvanishing_bilinear_form k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => scaled_rational_vector_pair β) fun i => integer_valued_sequences.smul_representative_mem two_ne_zero _
  have v : ∀ a, ∏ i, alg_ev_map 1 (replace_form (scaled_rational_vector_pair β)) (gaussian_lattice_product Ω') (T i (replace_form a)) =
      c' ^ Fintype.card ι * e (∏ i, bilinear_exponential_form E θ' (scaled_rational_vector_pair β) (φ i a)) := fun a => by
    simp only [t1, equals_c_times_e k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, alg_ev_map 1 (replace_form (scaled_rational_vector_pair β)) (gaussian_lattice_product Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (replace_form a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using approximation_hypotheses_valuation_definitions.theta_projection_eigenvalue sym_implies (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (approximation_hypotheses_valuation_definitions.theta_projection_sum_identity (m := 2 * N) (F := F)) (replace_form 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-scaled_rational_vector_pair b, scaled_rational_vector_pair β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (integer_valued_sequences.smul_representative_mem N2 b), integer_valued_sequences.smul_representative_mem two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (replace_form (a - scaled_rational_vector_pair b))
  rw [Pi.smul_apply, alg_ev_map, ← equals_sigma_decomposition_and_lattice, ← additive_sigma_decomposition_and_lattice, sub_add_cancel, sym_eq_inner_product, smul_eq_mul, approximation_hypotheses_valuation_definitions.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : energy_vector (approximation_hypotheses_valuation_definitions.up x) = replace_form ((2 * N) • scaled_rational_vector_pair x) := by
    rw [map_smul_sigma_decomposition_and_lattice, equals_sigma_decomposition_and_lattice, approximation_hypotheses_valuation_definitions.eq_scaled_up, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((approximation_hypotheses_valuation_definitions.up x).1 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up x).2 : ℤ) : ℂ) =
      (((2 * N) • scaled_rational_vector_pair x).1 ⬝ᵥ ((2 * N) • scaled_rational_vector_pair x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • scaled_rational_vector_pair x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [approximation_hypotheses_valuation_definitions.up, dotProduct]
  simp only [Pi.smul_apply, approximation_hypotheses_valuation_definitions.S, alg_ev_map, smul_eq_mul, e₁, e₂, ← equals_sigma_decomposition_and_lattice, ← additive_sigma_decomposition_and_lattice, sym_eq_inner_product, v]
  generalize (2 * N) • scaled_rational_vector_pair x = w, scaled_rational_vector_pair b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier]
  congr 2
  simp only [alternating_dot_product, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end sigma_decomposition_and_lattice
