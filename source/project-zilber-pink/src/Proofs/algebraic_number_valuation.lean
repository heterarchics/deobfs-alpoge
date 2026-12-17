import Proofs.integer_matrix_representation
import Proofs.entropy_nonempty

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem valuation_of_nonzero_element_algebraic_number_theory_minkowski {a : 𝓞 𝔽} (ha : a ≠ 0) : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, integer_matrix_change_of_basis_compat ω E.b E.b_eq (ι := ι), ← E.st.map, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (IsUnit.mk0 _ ha'),
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

private theorem submodule_trivial_for_nonzero {a : 𝓞 𝔽} (ha : a ≠ 0) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι b) * matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι b * integer_matrix_rep_of_integral_element ω ι a) =
        matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι b) * matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← integer_matrix_is_multiplicative, mul_comm, ← hb, integer_matrix_of_integer_is_scalar_identity]
    ext i j
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι a)) (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι b)) ⊥) :=
        matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le
    _ = ⊥ := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, hinv, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_smul_eq_comap (IsUnit.mk0 _ hN), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]

theorem valuation_additive_on_products_algebraic_number_theory_minkowski (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι (a * b)) (E.st.e ι S) =
      A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S) + A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι b) (E.st.e ι S) := by
  have h := matroid_structure_entropy_decomposition_determinant_3.measure_mul_eq_add ℓ (integer_matrix_rep_of_integral_element ω ι a) (integer_matrix_rep_of_integral_element ω ι b) (E.st.e ι S)
  rw [valuation_of_nonzero_element_algebraic_number_theory_minkowski E S hb, matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, submodule_trivial_for_nonzero ha, inf_bot_eq, matroid_structure_entropy_decomposition_determinant_3.lattice_map_bot_is_bot,
    (A.pl ℓ).T.rel_zero_of_le bot_le, add_zero, ← integer_matrix_is_multiplicative] at h
  exact h

theorem valuation_of_integer_embedding_algebraic_number_theory_minkowski (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * finite_strict_complete_distance.theta_log_map S)) := by
  have h1 : matrix_map_int_to_ring ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [matrix_map_int_to_ring, Matrix.one_apply]
  rw [integer_matrix_of_integer_is_scalar_identity, matroid_structure_entropy_decomposition_determinant_3.measure_smul_eq_add_scaled ℓ hq, matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ (Matrix.one_mul 1), zero_add, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, h1,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, E.st.theta_log_map, Fintype.card_fin]

theorem valuation_finite (hS : A.sub_module_closure_inductive (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempty_entropy_decomposition_determinant_5 A
  exact matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite ℓ (d.summable _ _ hS)

theorem product_formula_valuation (char : quasi_character_uniqueness) (hS : A.sub_module_closure_inductive (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.delta_i (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * finite_strict_complete_distance.theta_log_map S * local_height_weight a := by
  obtain ⟨d⟩ := nonempty_entropy_decomposition_determinant_5 A
  have hlg : finite_strict_complete_distance.theta_log_map (E.st.e ι S) = finrank ℚ 𝔽 * finite_strict_complete_distance.theta_log_map S := by rw [E.st.theta_log_map, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := log_operator_norm_bounded_by_height ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := finite_strict_complete_distance.theta_log_map (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.delta_i (integer_matrix_rep_of_integral_element ω ι x) (E.st.e ι S)) (finite_strict_complete_distance.theta_log_map (E.st.e ι S)) C (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i]
    rw [← (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times (d.summable _ _ hS)).tsum_add (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, valuation_additive_on_products_algebraic_number_theory_minkowski E S p hx hy,
      ENNReal.toReal_add (valuation_finite E S hS p x) (valuation_finite E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have h_zero_locus_prop := d.g_S_bound (integer_matrix_rep_of_integral_element ω ι x) (E.st.e ι S) hS (integer_matrix_mulvec_injective_for_nonzero ω hx)
    rw [valuation_of_nonzero_element_algebraic_number_theory_minkowski E S hx] at h_zero_locus_prop
    have h1 := hC₁ x hx
    have h2 := sparse_matrix_log_bound (integer_matrix_rep_of_integral_element ω ι x)
    have h3 : finite_strict_complete_distance.theta_log_map (E.st.e ι S) * Real.log (matrix_max_abs_entry (integer_matrix_rep_of_integral_element ω ι x)) ≤ finite_strict_complete_distance.theta_log_map (E.st.e ι S) * (log_house x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : matrix_map_int_to_ring ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [matrix_map_int_to_ring, Matrix.one_apply]
    have h0 : A.global_relation_ennreal (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [matroid_structure_entropy_decomposition_determinant_3.global_relation_ennreal, matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.delta_i (integer_matrix_rep_of_integral_element ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_toReal (d.summable _ _ hS), integer_matrix_of_integer_is_scalar_identity, matroid_structure_entropy_decomposition_determinant_3.smul_eq_add_log hq, h0, zero_add, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, h1,
      matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, ENNReal.toReal_ofReal (mul_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (Real.log_nonneg integral_valued_implies_bounded_denominator)), one_le_pow_2,
      max_eq_right integral_valued_implies_bounded_denominator]

end bounded_height_framework.algebraic_number_theory_minkowski
