import Proofs.rational_matrix_pseudo_inverse

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset
variable {n Q : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
  {S S' : Set (M n ℚ)}
def smul_degree_class (Q : ℕ) (A : Subalgebra ℚ (M n ℚ)) : Prop := ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, algebraic_element A.toSubmodule b b' ∧ ∀ i, bounded_rational_matrix_shadowing_orbit_matrix_bounds 7 Q (b i) ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 7 Q (b' i)
variable (g₀ : approximation_growth_bounds.growth_param_conditions Q) (h_size_bound_9 : n * n ≤ Q) (lin : pseudo_inverse_existence)
include g₀ h_size_bound_9 lin
theorem main_parametric_subspace_theorem (f : descent_data_centralizer_adjoin_approximation ψ a e A C U Ψ) (filter_bilinear_form_step : smul_degree_class Q (B a)) (sc_from_ack_two : smul_degree_class Q A) (gaussian_sum : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 6 Q y})
    (property_embedding_monotone_in_R : bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q e) (h_disjoint_sum : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ),
    (∀ x ∈ S ∪ S', bounded_rational_matrix_shadowing_orbit_matrix_bounds 15 Q x) ∧ c₀ ≤ approximation_growth_bounds.E 8 Q ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    multiplier_structure ψ a κ → is_compatible_galois_descent_and_valuation_bounds q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, box_combined_bound, embed_right_real, derivation_approximation_framework⟩ := f.le
  obtain ⟨e1, e2, inverse_twelve_k_sq⟩ := f.exp_decay_factor
  obtain ⟨_, lb, b, b', hb, block_extract_lower_right⟩ := filter_bilinear_form_step
  obtain ⟨ν, n1, shift_two, derivation_w⟩ := exists_invertible_central_element g₀ h_size_bound_9 lin f.fx lb hb block_extract_lower_right
  obtain ⟨derivation_vanishes_on_k0, -, c, c', hc, scale_params_3⟩ := sc_from_ack_two
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have discriminant_of_z : ∀ x ∈ C₀, digit_weighted_with_piecewise_gamma ψ x ∈ C₀ := fun x p => ⟨f.discriminant_of_z x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (digit_weighted_with_piecewise_gamma ψ) (show e * x * e = x from p.2)⟩
  have derived_algebra_property_transfer : state_type_bounded_approximation_arrays C₀ := fun x p h => by_contra fun z => (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (discriminant_of_z x p)))
  obtain ⟨_, d, hd, d0⟩ := involutions_yield_dual_basis (U := C₀) (digit_weighted_with_piecewise_gamma ψ) discriminant_of_z sk.indicator_vec (fun x y => by rw [← sk.transpose_2, sk.mul, sk.indicator_vec]) derived_algebra_property_transfer
  have symm_submodule : Submodule.span ℚ {y | y ∈ C₀ ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 8 Q y} = C₀ := le_antisymm (Submodule.span_le.2 fun _ p => p.1) fun x p => by
    rw [← show e * x * e = x from p.2]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeftRight ℚ (e, e)) _)).2 (fun y r => ?_) (gaussian_sum x p.1))
    exact Submodule.subset_span ⟨⟨C.mul_mem (C.mul_mem inverse_twelve_k_sq r.1) inverse_twelve_k_sq, show e * (e * y * e) * e = e * y * e by
      rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e1]⟩, factorial_power_bound_inductive_growth_and_conjugacy_bounds g₀ h_size_bound_9 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g₀ h_size_bound_9 property_embedding_monotone_in_R.mono r.2) property_embedding_monotone_in_R.mono⟩
  obtain ⟨_, ld, d₁, d₂, hd₁, sd⟩ := dual_basis_from_span g₀ h_size_bound_9 lin symm_submodule derived_algebra_property_transfer fun _ p => p.2
  have w_is_grade_zero : ∀ i, 0 < (digit_weighted_with_piecewise_gamma ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (digit_weighted_with_piecewise_gamma ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd w_is_grade_zero
  have h_c_bound : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.mapped_G_satisfies_condition y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.mapped_G_satisfies_condition y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.mapped_G_satisfies_condition y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.mapped_G_satisfies_condition y p).2, ← mul_assoc, this]⟩
  have proportional_to_algebraic : ∀ x, ∑ i, d i * x * w i • digit_weighted_with_piecewise_gamma ψ (d i) ∈ A := fun x => centralizer_is_subalgebra f.nd fun y p => (hd.mapped_G_satisfies_condition (h_c_bound y p) x).symm
  have d_a_param : ∀ i, d i ∈ B a ∧ w i • digit_weighted_with_piecewise_gamma ψ (d i) ∈ B a := fun i => ⟨box_combined_bound (hd.m i).1, box_combined_bound (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1, s1⟩ : ∃ c₁ : ℕ, 0 < c₁ ∧ (∀ i : (Fin derivation_vanishes_on_k0 ⊕ Fin derivation_vanishes_on_k0) × Fin n × Fin n, ∃ z : ℤ, c₁ • i.1.elim c c' i.2.1 i.2.2 = z) ∧
      c₁ = (approximation_growth_bounds.E 7 Q).factorial := ⟨_, Nat.factorial_pos _, fun ⟨i, j, l⟩ => bounded_denominator_factorial_clears (by
        cases i; exacts [((scale_params_3 _).1 j l).2, ((scale_params_3 _).2 j l).2]), rfl⟩
  let c₂ := fun _ : Fin n × Fin n => Q.factorial
  have c2 : ∀ i, 0 < c₂ i := fun _ => Q.factorial_pos
  have norm_inv_two_complex_le_one := fun i : Fin n × Fin n => mv_poly_bounded_denom_aeval (h_disjoint_sum i.1 i.2)
  refine ⟨{1, ∑ i, w i • digit_weighted_with_piecewise_gamma ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • digit_weighted_with_piecewise_gamma ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), ?_, ?_, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ (((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact house_one_le_one_house_function_and_theta_polynomials g₀
    · exact (congrArg (bounded_rational_matrix_shadowing_orbit_matrix_bounds 15 Q) (hd.symm.lift_factorization_existence hd₁.symm (LinearMap.mul ℚ _))).mpr (bound_sum_fintype g₀ ld fun i => factorial_power_bound_inductive_growth_and_conjugacy_bounds g₀ h_size_bound_9 (sd i).2 (sd i).1.2.mono)
    · exact (block_extract_lower_right i).1.mono
    · exact (factorial_power_bound_inductive_growth_and_conjugacy_bounds g₀ h_size_bound_9 (block_extract_lower_right i).2.mono derivation_w).mono
    · exact (scale_params_3 i).1.mono
    · exact (scale_params_3 i).2.mono
    exact (congrArg (bounded_rational_matrix_shadowing_orbit_matrix_bounds 15 Q) (hd.dual_pair_sum_mul_invariance hd₁ (c' i))).mpr (bound_sum_fintype g₀ ld fun j => factorial_power_bound_inductive_growth_and_conjugacy_bounds g₀ h_size_bound_9 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g₀ h_size_bound_9 (sd j).1.2 (scale_params_3 i).2.mono).mono (sd j).2)
  · rw [s1, prod_const, card_univ]
    exact approximation_growth_bounds.approximate_function g₀ (approximation_growth_bounds.Le.mono (j := 6) (.mul .rational_num_bound (.mul (.le_factorial (.le_of_le_R le_rfl)) (.pow (.le_factorial (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 7 Q)))
      (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 7 (by simpa using h_size_bound_9)))))))
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (d_a_param i).2 (d_a_param i).1, hb.m i, (B a).mul_mem (hb.m' i) (shift_two a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, proportional_to_algebraic _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 dvd_map hS hS' N g u triangular_action_conditions eg h_valuation_bound_12 g1 g2 eta2_over_eta3_cubed mem_pow_mul_E
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, surjectivity_alpha⟩ := existence_of_dense_star_subalgebra R
  obtain ⟨s, π, t, hT⟩ := coefficient_true_branch f.fx hb n1 shift_two k inj surjectivity_alpha
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans dvd_map
  have tower_one_lower_bound : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) triangular_action_conditions
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.submatrix_2, t.submatrix_2, trace_mul_comm]
  have iterated_tower_bounds : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.matrix_conjugate
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have irreducible_triple_structure : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using iterated_tower_bounds _ (mul_mem (hS' y p) m)
  have diophantine_approximation_and_covering : ∀ (z : Fin derivation_vanishes_on_k0 → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have c_in_o : ∀ (i : Fin derivation_vanishes_on_k0 ⊕ Fin derivation_vanishes_on_k0) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans dvd_map
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, up_entry_eq_algebraMap, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.dual_basis_reconstruct_subalgebra fun y p => (sc (box_combined_bound (f.mapped_G_satisfies_condition y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • digit_weighted_with_piecewise_gamma ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • digit_weighted_with_piecewise_gamma ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have poly_q : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.embed_to_r_vector (P x), ← ex _ fun y p => ?_]
    · refine diophantine_approximation_and_covering _ 3 fun j => ?_
      convert irreducible_triple_structure _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (d_a_param _).1 (mul_mem cm.2 (d_a_param _).2), k.mul cm.2 (d_a_param _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • digit_weighted_with_piecewise_gamma ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • digit_weighted_with_piecewise_gamma ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.double_ad_action_sum (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (h_c_bound y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (box_combined_bound (f.mapped_G_satisfies_condition y p).1) (d_a_param _).2,
      k.mul (d_a_param _).1 (box_combined_bound (f.mapped_G_satisfies_condition y p).1)] using this
  have g_in_lam : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem h_valuation_bound_12 _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have gap_expression : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (poly_q _ (r.st u h_valuation_bound_12).1) g_in_lam) (nsmul_mem (mul_mem (poly_q 1 (one_mem _)) h_valuation_bound_12) q))
    have := fixing_group r.existence_of_torsion_free_subalgebra r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨w_is_grade_zero i, (mem_pow_mul_E _ (hd.m i).1 (hd.m i).2).1, (mem_pow_mul_E _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.complex_analytic_bound (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (d_a_param _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (d_a_param _).2 (d_a_param _).1, map_smul, k.st (d_a_param _).1] using tower_one_lower_bound _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have h_zero_smul := mul_pos (pow_pos q0 8) triangular_action_conditions
  have nonunit_shift_preserves_nonunit : ∀ {x}, Commute x g → Commute x u := fun h => rat_matrix_smul_cancel h_zero_smul (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have neg_units_bounded : u * κ e = u := (sub_eq_zero.1 (rat_matrix_smul_cancel h_zero_smul (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at eta2_over_eta3_cubed))).symm
  have exists_weight_one := ex u fun y p => by
    have h1 := nonunit_shift_preserves_nonunit (gap_expression e ⟨inverse_twelve_k_sq, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (nonunit_shift_preserves_nonunit (gap_expression _ (h_c_bound y p e ⟨inverse_twelve_k_sq, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (box_combined_bound (f.mapped_G_satisfies_condition y p).1) (box_combined_bound inverse_twelve_k_sq), mul_assoc, h1.eq, neg_units_bounded, ← k.mul (box_combined_bound (f.mapped_G_satisfies_condition y p).1) (box_combined_bound inverse_twelve_k_sq), ← (f.mapped_G_satisfies_condition y p).2,
      k.mul (box_combined_bound inverse_twelve_k_sq) (box_combined_bound (f.mapped_G_satisfies_condition y p).1), ← mul_assoc, neg_units_bounded] at h2
  have one_le_y_x : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← exists_weight_one, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (irreducible_triple_structure _ (.inr (.inl ⟨l, rfl⟩)) u h_valuation_bound_12) (c_in_o (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + conjugate_tau (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (one_le_y_x i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (one_le_y_x i j) q) this
  have mem_bot_filter : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := surjectivity_alpha (κ a) (k.surjectivity_alpha _ fun y p => (k.mul p mem_bot_filter).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul mem_bot_filter p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl mem_bot_filter x).1, ← (t.sl mem_bot_filter x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * conjugate_tau (s x) = -l • conjugate_tau (s x) := fun x => by
    simpa only [map_mul, up_map_a_eq_up, map_finsupp_smul, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st mem_bot_filter, f.fx.as, map_neg])] using congrArg conjugate_tau (a1 x).1
  have one_le_I_one : ∀ x y, s x * conjugate_tau (s y) = 0 := fun x y => by
    refine (((f.fx.pair_action_identity a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (rat_matrix_smul_cancel two_pos ?_)
    have := mul_assoc (s x) (up Z a) (conjugate_tau (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have one_le_two_pow_nat : ∀ x y, conjugate_tau (s x) * s y = 0 := fun x y => by simpa only [map_mul, conjugate_involution, map_zero] using congrArg conjugate_tau (one_le_I_one x y)
  have property_B_monotone_in_R : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.submatrix_2, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + conjugate_tau (s x)).det = star (1 + s x).det := by
    rw [show 1 + conjugate_tau (s x) = conjugate_tau (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := det_is_involution one_le_y_x (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((fixing_group r.existence_of_torsion_free_subalgebra r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.exists_commute _ fun _ => (Algebra.commutes _ _).symm).1, (r.exists_commute _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.one_2, ← t.h_star_relation, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using tower_one_lower_bound _ (.inl (.inl rfl)) 2
  have g_inverse_lipschitz : 1 + s x + conjugate_tau (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + conjugate_tau (s u)) := by
    simp only [← hx, map_nsmul]; module
  have idempotent_commutes_with_ad : s x * up Z e = s x := by rw [← (t.sl (box_combined_bound inverse_twelve_k_sq) x).2, ← hx, smul_mul_assoc, neg_units_bounded]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, boolean_component_weight⟩ := (r.exists_commute _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := surjectivity_alpha ↑v⁻¹ fun y => Commute.units_inv_right (boolean_component_weight ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← boolean_component_weight, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + conjugate_tau (s u))) rfl (by rw [g_inverse_lipschitz, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (one_le_I_one x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have double_poly_map := congrArg conjugate_tau m1
      simp only [map_mul, map_add, map_one] at double_poly_map
      rw [map_add, map_add, sk.one_2, ← t.h_star_relation, show digit_weighted_with_piecewise_gamma ψ (s x) = conjugate_tau (s (star x)) by rw [t.h_star_relation, matrix_map_compat, conjugate_involution]]
      linear_combination (norm := noncomm_ring) m1 + double_poly_map + one_le_I_one (star x) x + one_le_two_pow_nat (star x) x) (by
      have := congrArg conjugate_tau idempotent_commutes_with_ad
      rw [map_mul, up_map_a_eq_up] at this
      linear_combination (norm := noncomm_ring) -idempotent_commutes_with_ad - this) fun y p h => by
      have := sc (box_combined_bound p) (hx ▸ (nonunit_shift_preserves_nonunit (gap_expression y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [up_map_a_eq_up] using this.map conjugate_tau)
  have bG : conjugate_tau (set_indicator_representation Ψ (1 + s x + conjugate_tau (s x))) = set_indicator_representation Ψ (1 + s x + conjugate_tau (s x)) := by
    rw [eval_map_eq_ev, map_add, map_add, map_one, conjugate_involution, add_right_comm]
  obtain ⟨y, h_zero_set_cover, def_delta_weighted_term⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ set_indicator_representation Ψ (1 + s x + conjugate_tau (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y h_zero_set_cover def_delta_weighted_term using fun i => (norm_inv_two_complex_le_one i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + conjugate_tau (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v boolean_component_weight using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans dvd_map
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (h_zero_set_cover _) _, ?_⟩
    rw [g_inverse_lipschitz]
    nth_rw 2 [← f.one_2]
    ext i j
    refine rat_matrix_smul_cancel (c2 (i, j)) ((def_delta_weighted_term (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ (i, j)), ← boolean_component_weight (i, j), ← mul_assoc, ← pow_succ']
    rfl
  generalize set_indicator_representation Ψ (1 + s x + conjugate_tau (s x)) = G at h1 h2 h3 h4 bG def_delta_weighted_term
  have aG := h3 a embed_right_real
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have sc_from_growth : star (π G) = π (digit_weighted_with_piecewise_gamma ψ G) := by rw [← t.commute_star_relation aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [def_delta_weighted_term, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [sc_from_growth, ← t.pm (sk.mapped_G_satisfies_condition (by rw [twisted_transpose_commutes_with_rational_up, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.dual_basis_reconstruct_subalgebra (X := y) fun z p => rat_matrix_smul_cancel (mul_pos (pow_pos q0 2) triangular_action_conditions) (by
      simpa only [def_delta_weighted_term, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.mapped_G_satisfies_condition z p).1).symm.eq)]
    refine diophantine_approximation_and_covering _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (c_in_o (.inr i) j l) (h_zero_set_cover l j)
  · have : π (conjugate_tau (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.embed_to_r_vector 1, ← t.pm (property_B_monotone_in_R 1), ← mul_assoc, one_le_I_one, zero_mul, map_zero]
    rw [← t.pu (box_combined_bound inverse_twelve_k_sq), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (property_B_monotone_in_R x)), map_add, p1,
      t.embed_to_r_vector, eg, hx]
  · rw [← t.pu (box_combined_bound p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (box_combined_bound p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, boolean_component_weight, int_weight_to_lie⟩ := h4 j y p
  have w_relation_result := congrArg conjugate_tau int_weight_to_lie
  simp only [map_mul, matrix_map_compat, bG, up_map_a_eq_up, map_sum, map_finsupp_smul] at w_relation_result
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [sc_from_growth, ← t.pu (derivation_approximation_framework j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (derivation_approximation_framework j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) int_weight_to_lie w_relation_result, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (derivation_approximation_framework j _ (boolean_component_weight i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (boolean_component_weight i)

theorem real_approximation_unitary_construction (f : descent_data_centralizer_adjoin_approximation ψ a e (Algebra.adjoin ℚ S') C U Ψ) (hS : B a = Algebra.adjoin ℚ S) (eta_to_fourth : ∀ s ∈ S, bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q s) (h_nonneg_le : ∀ s ∈ S', bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q s)
    (gaussian_sum : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 6 Q y}) (property_embedding_monotone_in_R : bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q e) (h_disjoint_sum : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) :
    ∃ c ≤ approximation_growth_bounds.E 18 Q, 0 < c ∧ ∀ m ψ' a' κ (P : M m ℝ) q (θ : M n ℚ → _),
    algebraic_structure_data_centralizer_adjoin_approximation ψ a S S' ψ' a' κ P q → c.factorial ∣ q → (∀ x, P * up ℝ (κ x) * digit_weighted_with_piecewise_gamma ψ' P = θ x) → q ^ c • θ e ∈ Λ m ∧ ∀ (N : ℕ) J g u, analytic_path_structure ψ' J →
    Commute (up ℝ a') J → 0 < N → g = 1 + ((q ^ c) ^ 8 * N) • u → u ∈ Λ m → Commute (up ℝ a') u → digit_weighted_with_piecewise_gamma ψ' g * g = 1 → g * (1 - θ e) = 1 - θ e →
    (∀ c ∈ C, e * c * e = c → Commute J (θ c) ∧ Commute J (digit_weighted_with_piecewise_gamma ψ' g * θ c * g)) → ∃ G, ∃ v ∈ Λ m, G = 1 + N • v ∧ digit_weighted_with_piecewise_gamma ψ' G * G = 1 ∧
      Commute (up ℝ a') G ∧ G * θ e = g * θ e ∧ (∀ c ∈ C, Commute (θ c) G) ∧ ∀ j (W : Submodule ℝ (M m ℝ)),
        (∀ y ∈ W, up ℝ a' * up ℝ a' * y ∈ W) → (∀ y ∈ U j, θ y ∈ W) → ∀ x ∈ U j, G * θ x * digit_weighted_with_piecewise_gamma ψ' G ∈ W := by
  have sc_J_pow_floor : state_type_bounded_approximation_arrays (Algebra.adjoin ℚ S).toSubmodule := hS ▸ f.fx.nd
  have submatrix_2 : ∀ {S}, state_type_bounded_approximation_arrays (Algebra.adjoin ℚ S).toSubmodule → (∀ s ∈ S, bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q s) → smul_degree_class Q (Algebra.adjoin ℚ S : Subalgebra ℚ (M n ℚ)) := fun p r =>
    (dual_basis_adjoin g₀ h_size_bound_9 lin p r).imp fun _ k => ⟨k.1, k.2.imp fun _ k => k.imp fun _ k => ⟨k.1, fun i => (k.2 i).2⟩⟩
  obtain ⟨T, T', c₀, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, c0, h⟩ := main_parametric_subspace_theorem g₀ h_size_bound_9 lin f (hS ▸ submatrix_2 sc_J_pow_floor eta_to_fourth) (submatrix_2 f.nd h_nonneg_le) gaussian_sum property_embedding_monotone_in_R h_disjoint_sum
  obtain ⟨c, c_i_in_E, cl⟩ : ∃ c, c ≤ approximation_growth_bounds.E 18 Q ∧ approximation_growth_bounds.E 17 Q < c :=
    ⟨_, le_rfl, approximation_growth_bounds.approximate_function g₀ (approximation_growth_bounds.Le.mono (j := 1) (.add (.le_of_le_R le_rfl) (b := 1) .rational_num_bound))⟩
  have c1 : c₀ ≤ c := (approximation_growth_bounds.up t2).trans cl.le
  have c2 : 2 ≤ c := (le_trans (by norm_num) (g₀.E 17)).trans cl.le
  obtain ⟨tb, implies_four_properties, product_valuation_bound_relation_valuation_construction⟩ : ∃ tb ≤ c, ∀ x ∈ T, ∀ m (X : M m ℚ), x.charpoly.aeval X = 0 → X.trace ≤ m * tb :=
    ⟨n * approximation_growth_bounds.E 15 Q, (approximation_growth_bounds.up (approximation_growth_bounds.approximate_function g₀ (approximation_growth_bounds.Le.mono (j := 1) (.mul (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 15 ((Nat.le_mul_self n).trans h_size_bound_9)))
      (.le_of_le_R le_rfl))))).trans cl.le, fun x p m => matrix_root_trace_bound fun i j => fast_growing_bounds_algebraic.B.bounded_implies_abs_le (t1 x (.inl p) i j)⟩
  have d1 := fun x p => scalar_mul_map_into_subring g₀ h_size_bound_9 lin hS.ge sc_J_pow_floor eta_to_fourth (hS.le (sum_bounded_by_next_growth p)) (t1 x (.inl p)) cl
  have d2 := fun x p => scalar_mul_map_into_subring g₀ h_size_bound_9 lin f.le.1 f.nd h_nonneg_le (opaque_implication_3 p) (t1 x (.inr p)) cl
  have d3 := scalar_mul_map_into_subring g₀ h_size_bound_9 lin f.le.1 f.nd h_nonneg_le (centralizer_is_subalgebra f.nd fun y p => (f.mapped_G_satisfies_condition y p).2) property_embedding_monotone_in_R.mono cl
  refine ⟨c, c_i_in_E, two_pos.trans_le c2, fun m ψ' a' κ P q θ k dvd_map hθ => ?_⟩
  obtain rfl := funext hθ
  obtain ⟨sk, s, a0⟩ := k.sk
  obtain ⟨q0, map_int_poly_to_rat, e1, e2, g_inverse_lipschitz⟩ := k.den
  replace s : digit_weighted_with_piecewise_gamma ψ' (up ℝ a') = -up ℝ a' := by rw [twisted_transpose_commutes_with_rational_up, s, map_neg]
  letI := star_ring_on_centralizer sk s
  have i := mul_eq_one_comm.1 k.u.1
  haveI : Nontrivial (real_span_of_B (up ℝ a')) := ⟨⟨⟨_, Commute.refl _⟩, 0, fun z => a0 (up_injective_centralizer_adjoin_approximation ((congrArg Subtype.val z).trans (map_zero _).symm))⟩⟩
  let V := (real_span_of_B (up ℝ a')).val
  obtain ⟨θ, hθ⟩ : ∃ θ : M n ℚ →ₗ[ℚ] real_span_of_B (up ℝ a'), ∀ x, (θ x).1 = P * up ℝ (κ x) * digit_weighted_with_piecewise_gamma ψ' P := ⟨⟨⟨fun x => ⟨_, (k.u.2.mul_right
    ((k.action_preserves_C x).map (up ℝ))).mul_right (sk.mapped_G_satisfies_condition s k.u.2)⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩,
    fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have zc : ∀ x : real_span_of_B (up ℝ a'), (∀ y ∈ B a, Commute (θ y) x) → x.1 ∈ Algebra.adjoin ℝ {up ℝ a'} := fun x r =>
    k.surjectivity_alpha _ x.2 fun y p => hθ y ▸ (r y p).map V
  have hk : multiplier_structure ψ a θ := ⟨Subtype.ext (by rw [hθ, k.one, map_one, mul_one, i]; rfl), fun p r => Subtype.ext (by
      simp only [Subalgebra.coe_mul, hθ, k.mul p r, map_mul, mul_assoc, ← mul_assoc _ P, k.u.1, one_mul]),
    fun p => Subtype.ext (show _ = digit_weighted_with_piecewise_gamma ψ' _ by simp only [hθ, sk.mul, sk.indicator_vec, k.st p, twisted_transpose_commutes_with_rational_up, mul_assoc]), fun x r y =>
      Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute (zc x r) (Commute.symm y.2))⟩
  let matrix_conjugate : M m ℝ →+* M m ℝ := ⟨⟨⟨fun x => digit_weighted_with_piecewise_gamma ψ' P * x * P, by rw [mul_one, k.u.1]⟩, fun x y => by
    simp only [mul_assoc, ← mul_assoc P, i, one_mul]⟩, by simp, fun x y => by simp only [mul_add, add_mul]⟩
  have cc : ∀ x, matrix_conjugate (P * x * digit_weighted_with_piecewise_gamma ψ' P) = x := fun x => show digit_weighted_with_piecewise_gamma ψ' P * _ * P = _ by
    simp only [mul_assoc, k.u.1, mul_one]; rw [← mul_assoc, k.u.1, one_mul]
  have eventually_property_c_at_top : ∀ s ∈ S', q • θ s ∈ (Λ m).comap V.toRingHom := fun s p => show q • (θ s).1 ∈ Λ m from hθ s ▸ g_inverse_lipschitz s p
  simp only [← hθ]
  refine ⟨d3 _ _ θ q hk.one hk.mul dvd_map eventually_property_c_at_top, fun N J g u embed_to_r_vector lift_to_q_module_via_pi triangular_action_conditions eg h_valuation_bound_12 property_N g1 g2 eta2_over_eta3_cubed => ?_⟩
  have component_x : Commute (up ℝ a') g := eg ▸ (Commute.one_right _).add_right (property_N.smul_right _)
  obtain ⟨G, v, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h (real_span_of_B (up ℝ a')) θ (q ^ c) ((Λ m).comap (matrix_conjugate.comp V.toRingHom)) ((Λ m).comap V.toRingHom)
    ((real_span_of_B J).toSubring.toAddSubgroup.comap V.toAddMonoidHom) ((traceLinearMap _ ℝ ℝ ∘ₗ V.toLinearMap).restrictScalars ℚ) hk
    ⟨⟨⟨P, k.u.2⟩, star ⟨P, k.u.2⟩, Subtype.ext k.u.1, Subtype.ext i, fun x => (congrArg (· ∈ Λ m) (cc x.1)).to_iff.symm⟩, fun x p => ⟨by
      simpa only [smul_smul, ← pow_succ, Nat.sub_add_cancel (one_le_two.trans c2)] using! nsmul_mem (e1 _ p) (q ^ (c - 1)),
      (isIntegral_algHom_iff V.toRingHom.toIntAlgHom Subtype.val_injective).1 (lam p).1, (lam p).2.1⟩, fun x y => trace_mul_comm x.1 y.1,
      fun _ => sk.transpose_2 _, fun x r => (embed_to_r_vector x r).imp_right fun k z => Subtype.ext (k z), fun x r => ⟨(r ⟨J, lift_to_q_module_via_pi⟩).map V, fun p z => by
        obtain ⟨y, hy⟩ := (lam p).2.2.2
        obtain ⟨w, hw⟩ := (k.pair_action_identity y (hy ▸ zc x fun _ _ => r _) fun d => z (Subtype.ext (hy.symm.trans (by rw [d, map_zero]; rfl)))).map (up ℝ)
        replace hw : w.1 = x.1 := hw.trans hy
        exact ⟨⟨x, ⟨w⁻¹.1, Commute.units_inv_right (hw ▸ x.2)⟩, Subtype.ext (hw ▸ w.mul_inv :), Subtype.ext (hw ▸ w.inv_mul :)⟩, rfl⟩⟩⟩
    (pow_pos q0 c) (((Nat.dvd_factorial c0 c1).trans dvd_map).pow (by omega)) (fun x p => ⟨d1 x p _ _ θ q hk.one hk.mul dvd_map fun s r =>
      show matrix_conjugate (q • (θ s).1) ∈ Λ m by rw [map_nsmul, hθ, cc]; exact e2 s r, show (θ x).1.trace ≤ _ by
        rw [hθ, trace_mul_cycle, k.u.1, one_mul, up_trace_eq_algebraMap]
        have := product_valuation_bound_relation_valuation_construction x p m (κ x) ((Polynomial.aeval_algHom_apply (AlgHom.ofLinearMap (κ ∘ₗ (B a).val.toLinearMap) k.one fun x y =>
          k.mul x.2 y.2) ⟨x, sum_bounded_by_next_growth p⟩ _).trans ((congrArg κ ((Polynomial.aeval_algHom_apply (B a).val _ _).symm.trans
            (aeval_self_charpoly x))).trans (map_zero κ)))
        have l : m * tb ≤ q ^ c := (Nat.mul_le_mul map_int_poly_to_rat ((implies_four_properties.trans c.self_le_factorial).trans (Nat.le_of_dvd q0 dvd_map))).trans
          ((sq q).ge.trans (Nat.pow_le_pow_right q0 c2))
        exact (Rat.cast_le.2 this).trans (by exact_mod_cast l)⟩) (fun x p => d2 x p _ _ θ q hk.one hk.mul dvd_map eventually_property_c_at_top) N ⟨g, component_x⟩ ⟨u, property_N⟩ triangular_action_conditions
    (Subtype.ext eg) h_valuation_bound_12 (Subtype.ext g1) (Subtype.ext (mul_eq_one_comm.1 g1)) (Subtype.ext g2) eta2_over_eta3_cubed
  exact ⟨G, v, h1, congrArg V h2, congrArg V h3, G.2, congrArg V h4, fun c p => (h5 c p).map V, fun j W p r =>
    reduction_coordinate_height_dichotomy j ((W.comap V.toLinearMap).restrictScalars ℚ) fun z w y t => involution_module_closure sk s (zc z fun _ _ => w _) p (r y t)⟩

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
