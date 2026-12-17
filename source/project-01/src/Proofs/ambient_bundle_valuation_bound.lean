import Proofs.good_valuation_transfer
import Proofs.derivation_adjoin_valuation
import Proofs.derivation_jacobian_det
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
open MvPolynomial Set derivation_frame_existence derivation_adjoin_and_valuation_subring

theorem ambient_bundle_implies_valuation_bound : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → valuation_bound_under_adjoin := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top G_composition gt_implies_trivial_gt O fiber_over_set measurable_option_wrap l' S' ι κ mem_valuation_subring
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := fiber_over_set }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have x_divides_polynomial_minus_constant_term : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have witt_index_inl : ∀ i j, x' i j ∈ O := fun i j => x_divides_polynomial_minus_constant_term i j ▸ (mem_valuation_subring i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (x_divides_polynomial_minus_constant_term i _).trans (div_self (mem_valuation_subring i).2.1)
  have germ_at_zero : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, successor_via φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have neg_twice_imag_part : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [x_divides_polynomial_minus_constant_term, x_divides_polynomial_minus_constant_term, div_div_div_cancel_right₀ (mem_valuation_subring i).2.1]
  have witt_vector_generator_root_height_bounds_3_2 := fun i => (mem_valuation_subring i).1
  have v2 := fun i => good_pair_condition_algebraic_independence_heights_3.mem_and_inv_mem_implies_reduction_nonzero (mem_valuation_subring i).2.2.2
  simp only [← hx] at v2
  simp only [← x_divides_polynomial_minus_constant_term]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (good_pair_condition_algebraic_independence_heights_3.dual_derivations_determinant_nonsingular (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (G_composition.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => good_pair_condition_algebraic_independence_heights_3.derivation_zero_via_jacobian_derivation_valuation_determinant_lemmas δ φ (fun c => power_product_in _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => germ_at_zero i _) (v2 i).1 fun j h => by
        by_cases ring_int_embedding : j = l' i
        · rw [ring_int_embedding, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((witt_vector_generator_root_height_bounds_3_2 i j).2 ⟨ring_int_embedding, u⟩)
          exact s (i, r)
      refine good_pair_condition_algebraic_independence_heights_3.derivation_zero_on_adjoin_top δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [neg_twice_imag_part, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (good_pair_condition_algebraic_independence_heights_3.block_identity_det_reduction_derivation_valuation_determinant_lemmas _ fun r v => G_composition.dual r (.inl v)).trans hΔ.symm
  refine good_pair_condition_algebraic_independence_heights_3.fin d1 ?_
  obtain ⟨D', M, m1, rho_inv_mul_eq_one, implication_chain_14⟩ := extend_derivations_to_adjoin D _ (dt.trans_ne d1)
  simp only [dt] at implication_chain_14
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (det_update_col_def G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have period_matrix_col0 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have period_matrix_col1 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have third_moment_residual : ∀ i, (eval₂ φ (x' i) (det_update_col_def G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := lift_fraction_ring (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (period_matrix_col0.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [neg_twice_imag_part]
      exact div_mem (IntermediateField.subset_adjoin k W (period_matrix_col1 i j)) (IntermediateField.subset_adjoin k W (period_matrix_col1 i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine monic_root_in_integral_closure (B := Algebra.adjoin k W) (le W ?_) (o.c_prime_is_valid k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => stab_u _ Algebra.subset_adjoin ?_) fun O' height_data_distance => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [measurable_option_wrap i, witt_index_inl _ _, (v2 i).2]
  · have vanishing_on_invertible_R_matrices : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => G_composition.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono period_matrix_col0 ((hy i).1 u))
        rw [this.trans (rho_inv_mul_eq_one r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have scalar_mul_filtration_step := fun i => composition_bound (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono period_matrix_col0 (hφ c))
      (fun c => stab_u _ (period_matrix_col0.trans Algebra.subset_adjoin) (forall_mem_range.2 vanishing_on_invertible_R_matrices) _ (hφ c)) (fun j => Algebra.subset_adjoin (period_matrix_col1 i j))
      (fun j => G (ι i j)) (κ i) (fun j => germ_at_zero i _) rfl (v2 i).1 (Algebra.subset_adjoin (third_moment_residual i)) fun j h => by
        by_cases ring_int_embedding : j = l' i
        · rw [ring_int_embedding, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((witt_vector_generator_root_height_bounds_3_2 i j).2 ⟨ring_int_embedding, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from rho_inv_mul_eq_one r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [vanishing_on_invertible_R_matrices i, (scalar_mul_filtration_step _).1 _, (scalar_mul_filtration_step i).2]
  · obtain ⟨u, mu, v⟩ := gt_implies_trivial_gt O' height_data_distance
    refine ⟨u, mu, ?_⟩
    rw [transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2, implication_chain_14, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end ideal_saturation_main_theorems.B
