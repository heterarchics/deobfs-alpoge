import Proofs.irreducibility_framework
import Proofs.derivation_adjoin_valuation
set_option autoImplicit false

namespace ideal_saturation_main_theorems
open MvPolynomial Set derivation_frame_existence derivation_adjoin_and_valuation_subring

theorem integrality_from_wronskian_condition : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_duality_property → local_ring_unit_property → structure_differentiable_at_zero → Integral := by
  intro _ _ cc nonunit_shift_preserves_nonunit c_prime_is_valid N n d a b e q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G γ l S t y x D g hG can on hφ hy top G_composition gt_implies_trivial_gt O l' fiber_over_set measurable_option_wrap mem_valuation_subring
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := fiber_over_set }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have x_divides_polynomial_minus_constant_term : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have witt_index_inl : ∀ i j, x' i j ∈ O := fun i j => x_divides_polynomial_minus_constant_term i j ▸ (mem_valuation_subring i).2 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (x_divides_polynomial_minus_constant_term i _).trans (div_self (mem_valuation_subring i).1)
  have germ_at_zero : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, successor_via φ (hG j), (on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A →+* O, O.subtype.comp φ' = φ :=
    ⟨φ.codRestrict O fun c => le _ (forall_mem_range.2 measurable_option_wrap) _ (hφ c), RingHom.ext fun _ => rfl⟩
  have ev : ∀ i f, ((eval₂ φ' (fun j => ⟨x' i j, witt_index_inl i j⟩) f : O) : L) = eval₂ φ (x' i) f := fun i f =>
    (eval₂_comp_left O.subtype φ' _ f).trans (by rw [hφ']; rfl)
  choose S' ι κ u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 using fun i => nonunit_shift_preserves_nonunit N n a b e d A O J φ' G γ (l' i) (fun j => ⟨x' i j, witt_index_inl i j⟩) hG can (Subtype.ext (x1 i))
    fun j => Subtype.ext ((ev i _).trans (germ_at_zero i j))
  have v1 := fun i => mem_and_inv_mem_implies_reduction_nonzero (u1 i)
  have v2 := fun i => mem_and_inv_mem_implies_reduction_nonzero (primrec_snd_unpair i)
  simp only [ev] at v1 v2
  have var_index_eq : ∀ u c, D (.inr u) (φ c) = 0 := fun u c => power_product_in _ (forall_mem_range.2 fun i => (hy i).2 u) _ (hφ c)
  have ch := fun i => cc N n a b e d k A L J φ G γ l S (x i) (fun j => D (.inr (i, j))) hG can (on i).1 (on i).2 (fun j => var_index_eq _)
    fun j j' => (G_composition.dual _ (.inr (i, j'))).trans (by simp)
  have matrix_divisibility_implies_subspace_preservation := fun i => (ch i).2.2 (l' i) (S' i) (mem_valuation_subring i).1
  simp only [← hx, ← x_divides_polynomial_minus_constant_term] at matrix_divisibility_implies_subspace_preservation
  have isomorphism_property_O : (∏ i, eval₂ φ (x' i) (norm_tuple γ (l' i) (S' i))) ^ m ∈ O := pow_mem (prod_mem fun i _ => ev i _ ▸ Subtype.prop _) m
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → L, ∀ i, Δ i = (Matrix.of fun j j' => D (.inr (i, j)) (x' i (S' i j'))).det := ⟨_, fun _ => rfl⟩
  simp only [← hΔ] at matrix_divisibility_implies_subspace_preservation
  have d0 : ∀ i, Δ i ^ a ≠ 0 := fun i => right_ne_zero_of_mul ((matrix_divisibility_implies_subspace_preservation i).symm.trans_ne (mul_ne_zero (v1 i).1 (pow_ne_zero _ (mem_valuation_subring i).1)))
  have e1 : ∀ i, eval₂ φ (x i) (norm_tuple γ l S) / x i (l' i) ^ b = eval₂ φ (x' i) (norm_tuple γ (l' i) (S' i)) / Δ i ^ a := fun i =>
    (div_eq_div_iff (pow_ne_zero _ (mem_valuation_subring i).1) (d0 i)).2 (matrix_divisibility_implies_subspace_preservation i).symm
  have e2 : g ^ a * (∏ i, eval₂ φ (x i) (norm_tuple γ l S) / x i (l' i) ^ b) ^ m =
      (g / (∏ i, Δ i) ^ m) ^ a * (∏ i, eval₂ φ (x' i) (norm_tuple γ (l' i) (S' i))) ^ m := by
    simp only [e1]
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm a m]
    ring
  rw [e2]
  refine mul_mem ?_ isomorphism_property_O
  rcases a.eq_zero_or_pos with a0 | a0
  · have z : ∀ w : L, w ^ a = 1 := fun w => by rw [a0, pow_zero]
    rw [z]
    exact one_mem O
  refine pow_mem ?_ a
  have d1 : ∏ i, Δ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => d0 i (by rw [z, zero_pow a0.ne'])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = ∏ i, Δ i := by
    refine (block_identity_det_reduction_derivation_valuation_determinant_lemmas _ (fun r v => G_composition.dual r (.inl v)) fun i j i' j' ne => ?_).trans (Finset.prod_congr rfl fun i _ => (hΔ i).symm)
    have z := (ch i').2.1 (D (.inr (i, j))) (var_index_eq _) fun s => (G_composition.dual _ (.inr (i', s))).trans (by simp [ne])
    show D (.inr (i, j)) (x' i' (S' i' j')) = 0
    rw [x_divides_polynomial_minus_constant_term, Derivation.leibniz_div, z, z, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨D', M, m1, rho_inv_mul_eq_one, implication_chain_14⟩ := extend_derivations_to_adjoin D _ (dt.trans_ne d1)
  simp only [dt] at implication_chain_14
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (det_update_col_def G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have period_matrix_col0 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have period_matrix_col1 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have third_moment_residual : ∀ i, (eval₂ φ (x' i) (det_update_col_def G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := lift_fraction_ring (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (period_matrix_col0.trans (IntermediateField.subset_adjoin k W)) (range_subset_iff.2 fun u => by
      have := div_mem (IntermediateField.subset_adjoin k W (period_matrix_col1 u.1 u.2)) (IntermediateField.subset_adjoin k W (period_matrix_col1 u.1 l))
      rwa [x_divides_polynomial_minus_constant_term, x_divides_polynomial_minus_constant_term, div_div_div_cancel_right₀ (mem_valuation_subring u.1).1, (on u.1).2, div_one] at this)))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine monic_root_in_integral_closure (B := Algebra.adjoin k W) (le W ?_) (c_prime_is_valid k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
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

end ideal_saturation_main_theorems
