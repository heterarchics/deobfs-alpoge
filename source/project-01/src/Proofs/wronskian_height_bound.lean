import Proofs.hypotheses_bundle_structure
import Proofs.det_valuation_identities
import Proofs.valuation_matrix_transfer
import Proofs.valuation_bounds_evaluation
import Proofs.nonarch_valuation_subring
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter derivation_frame_existence ideal_saturation_main_theorems.valuation_bounds_and_evaluation ideal_saturation_main_theorems.B ideal_saturation_main_theorems.B.galois_descent_valuation IntermediateField bounded_height_framework_2.schneider_transcendence_height
namespace ideal_saturation_main_theorems.D

theorem valuation_wronskian_height_bound_chain : auxiliary_data_spectral_sl2_analytic → ax_finite_valuation_cover → ax_schneider_transcendence → valuation_transfer_main → matrix_determinant_height_bound_main_implication_chain_4 := by
  intro sum_map_inl_x cp torus_section hp K ι _ _ _ s p m x ψ τ f _ forall_measurable _ hF δ du
  classical
  have component_2 : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → ∀ u ∈ adjoin ℚ (Set.range τ), ∀ a,
      D a u = δ a u ∧ δ a u ∈ adjoin ℚ (Set.range τ) := fun D d u h a => by
    obtain ⟨c, c1, c2⟩ := poly_q.parametrized_family_existence h
    have e : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → D a u = c a := fun D d => by simpa [d] using c2 K (.id K) (D a)
    rw [e D d, e δ du]
    exact ⟨rfl, c1 a⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : {u : Fin p → K // det_ratio_def δ u ≠ 0 ∧ ∀ i, u i ∈ adjoin ℚ (Set.range τ)} → K, ∀ u, J u = det_ratio_def δ u := ⟨_, fun _ => rfl⟩
  have eisenstein_lambert_series : ∀ u, J u ≠ 0 := fun u => (left_kernel_of_one_minus_eps u).trans_ne u.2.1
  have h_j_in_adjoin : ∀ u, J u ∈ adjoin ℚ (Set.range τ) := fun u => by
    rw [left_kernel_of_one_minus_eps, det_ratio_def, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (component_2 δ du _ (u.2.2 i) _).2 (u.2.2 i))
  have fr : ∀ O : ValuationSubring K, Over ℚ O → ∃ u ξ, ξ ≠ 0 ∧ ξ ∈ O ∧ (∀ a, f * one_2 τ a / (J u * ξ) ^ m ∈ O) ∧
      (good_basis_data ψ O x → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u.1 i) = 1) := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := hF O o
    obtain ⟨u, D, u1, d1, ring_int_embedding, aeval_ring_hom_transcendence_composite_result⟩ := torus_section ℚ K O _ p _ (Finset.univ.image z) o (determinant_valuation_transcendence.basis_repr_decomposition τ forall_measurable)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    obtain ⟨I, n, hI⟩ := determinant_valuation_transcendence.sigma_tendsto_at_top O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose, show ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = det_ratio_def D fun i => z (I i) from rfl] at n hI
    obtain ⟨j_cusp_form_discriminant_decay, h_main_implication⟩ := aeval_ring_hom_transcendence_composite_result (fun i => z (I i)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [show det_ratio_def D u = det_ratio_def δ u from congrArg Matrix.det (Matrix.ext fun a i => congrArg (· / u i) (component_2 D d1 _ (u1 i) a).1)] at ring_int_embedding j_cusp_form_discriminant_decay h_main_implication
    have v0 := O.valuation.pos_iff.2 ring_int_embedding
    refine ⟨⟨u, ring_int_embedding, u1⟩, _, div_ne_zero n ring_int_embedding, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ v0).2 j_cusp_form_discriminant_decay)), fun i => ?_, fun g =>
      or_iff_not_imp_right.2 fun r => (map_div₀ _ _ _).trans_lt ((div_lt_one₀ v0).2 (h_main_implication (not_forall.1 r) fun i => (z0 _).2 g))⟩
    rw [left_kernel_of_one_minus_eps, mul_div_cancel₀ _ ring_int_embedding]
    exact hI m _ (hρ i)
  have eval_composed_with_w_nonzero : ∀ (O : ValuationSubring K) u ξ a, ξ ≠ 0 → ξ ∈ O → f * one_2 τ a / (J u * ξ) ^ m ∈ O → f * one_2 τ a / J u ^ m ∈ O := fun O u ξ a n r h => by
    have := mul_mem h (pow_mem r m)
    rwa [mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m n)] at this
  have lo : main_arithmetic_geometry_results τ f := determinant_valuation_transcendence.adjoin_algebraic_of_algebraically_independent _ fun O o => by
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O fun q => o _ (IntermediateField.algebraMap_mem _ q)
    have := mul_mem (eval_composed_with_w_nonzero O u ξ 0 a b (c 0)) (pow_mem (o _ (h_j_in_adjoin u)) m)
    rwa [div_mul_cancel₀ _ (pow_ne_zero m (eisenstein_lambert_series u)), show one_2 τ 0 = 1 from rfl, mul_one] at this
  obtain ⟨L, hL⟩ : ∃ L : Subfield K, ∀ y, y ∈ L ↔ main_arithmetic_geometry_results τ y := ⟨(algebraicClosure (adjoin ℚ (Set.range τ)) K).toSubfield, fun _ => mem_algebraicClosure_iff⟩
  have false_paired_element_from_galois : ∀ y ∈ adjoin ℚ (Set.range τ), y ∈ L := fun y h => (hL y).2 (isAlgebraic_algebraMap (⟨y, h⟩ : adjoin ℚ (Set.range τ)))
  have h_one_mem_l : ∀ a, one_2 τ a ∈ L := Fin.cases (one_mem L) fun a => false_paired_element_from_galois _ (subset_adjoin ℚ _ ⟨a, rfl⟩)
  have block_assembly_clm : ∀ u a, f * one_2 τ a / J u ^ m ∈ L := fun u a => div_mem (mul_mem ((hL f).2 lo) (h_one_mem_l a)) (pow_mem (false_paired_element_from_galois _ (h_j_in_adjoin u)) m)
  obtain ⟨s₀, M, H, M0, c₀⟩ := exp_linear_map sum_map_inl_x.finite_cover_val_subring hp (fun u => Finset.univ.image fun a => (⟨_, block_assembly_clm u a⟩ : L)) ∅ fun O o _ => by
    obtain ⟨O', e⟩ := poly_q.ext L.subtype O
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O' fun q => L.subtype.toRatAlgHom.commutes q ▸ (e _).2 (o q)
    exact ⟨u, Finset.coe_image.trans_le (Set.image_subset_iff.2 fun i _ => (e _).1 (eval_composed_with_w_nonzero O' u ξ i a b (c i)))⟩
  obtain ⟨u₀, -⟩ := fr ⊤ fun _ => trivial
  have ce : ∀ O : ValuationSubring K, ∃ (A A' : Finset K) (n : ℕ) (u : _) (ξ : K), 0 < n ∧ ξ ≠ 0 ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ A', O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, ((∀ a ∈ A, a ∈ O') ∧ ∀ b ∈ A', O'.valuation b < 1) → ¬ O'.valuation n < 1 → (∀ i, x i ∈ O') →
        (∃ l, ¬ O'.valuation (aeval x (ψ l)) < 1) → ξ ∈ O' ∧ (∀ a, f * one_2 τ a / (J u * ξ) ^ m ∈ O') ∧ (O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u.1 i) = 1) := fun O => by
    by_cases c1 : ∃ n : ℕ, 0 < n ∧ O.valuation n < 1
    · obtain ⟨n, a, b⟩ := c1
      exact ⟨∅, {(n : K)}, n, u₀, 1, a, one_ne_zero, by simpa using b, fun O' h r => (r (h.2 _ (Finset.mem_singleton_self _))).elim⟩
    have o : Over ℚ O := lift_to_over_mk fun n a b => c1 ⟨n, a, b⟩
    by_cases c2 : ∀ i, x i ∈ O
    swap
    · obtain ⟨i, c2⟩ := not_forall.1 c2
      have n0 : x i ≠ 0 := fun z => c2 (z ▸ zero_mem O)
      exact ⟨∅, {(x i)⁻¹}, 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, fun b r => Finset.mem_singleton.1 r ▸ (preimage_2 n0).2 c2⟩,
        fun O' h _ r => ((preimage_2 n0).1 (h.2 _ (Finset.mem_singleton_self _)) (r i)).elim⟩
    by_cases matrix_divisibility_implies_subspace_preservation : ∃ l, O.valuation (aeval x (ψ l)) = 1
    swap
    · exact ⟨∅, Finset.univ.image fun l => aeval x (ψ l), 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, Finset.forall_mem_image.2 fun l _ =>
        ((O.valuation_le_one_iff _).2 (aeval_in_subring_valuation_bounds_and_evaluation O o c2 _)).lt_of_ne fun r => matrix_divisibility_implies_subspace_preservation ⟨l, r⟩⟩, fun O' h _ _ ⟨l, r⟩ => (r (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).elim⟩
    obtain ⟨u, ξ, a, b, c, d⟩ := fr O o
    obtain ⟨W, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ : ∃ W : Finset K, ξ ∈ W ∧ (∀ a, f * one_2 τ a / (J u * ξ) ^ m ∈ W) ∧ ∀ i, u.1 i ∈ W ∧ (u.1 i)⁻¹ ∈ W := Eventually.exists (f := atTop) (by
      simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
    have k : ∀ O' : ValuationSubring K, (∀ a ∈ W.filter (· ∈ O), a ∈ O') → ∀ y ∈ W, y ∈ O → y ∈ O' := fun O' h y r t => h y (Finset.mem_filter.2 ⟨r, t⟩)
    exact ⟨W.filter (· ∈ O), W.filter (O.valuation · < 1), 1, u, ξ, one_pos, a, ⟨fun _ r => (Finset.mem_filter.1 r).2, fun _ r => (Finset.mem_filter.1 r).2⟩, fun O' h _ _ _ =>
      ⟨k O' h.1 _ period_matrix_col0 b, fun i => k O' h.1 _ (period_matrix_col1 i) (c i), (d ⟨c2, matrix_divisibility_implies_subspace_preservation⟩).imp (fun r => h.2 _ (Finset.mem_filter.2 ⟨period_matrix_col0, r⟩)) fun r i => (determinant_valuation_transcendence.unit_is_type_fn _ _).2
        (((determinant_valuation_transcendence.unit_is_type_fn _ _).1 (r i)).imp_right (And.imp (k O' h.1 _ (third_moment_residual i).1) (k O' h.1 _ (third_moment_residual i).2)))⟩⟩
  choose A A' n u ξ n0 h_k_witness_2 c1 c2 using ce
  obtain ⟨s₁, c₁⟩ := cp K _ A A' fun O => ⟨O, c1 O⟩
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset _, s₀ ⊆ S ∧ ∀ O ∈ s₁, u O ∈ S := ⟨s₀ ∪ s₁.image u, Finset.subset_union_left, fun O r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ r)⟩
  obtain ⟨T, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ : ∃ T : Finset K, (∀ y ∈ H, y.1 ∈ T) ∧ f ∈ T ∧ (∀ a, one_2 τ a ∈ T) ∧ (∀ u ∈ S, J u ∈ T ∧ (∀ a, f * one_2 τ a / J u ^ m ∈ T) ∧ ∀ i, u.1 i ∈ T) ∧
      ∀ O ∈ s₁, ξ O ∈ T ∧ ∀ a, f * one_2 τ a / (J (u O) * ξ O) ^ m ∈ T := Eventually.exists (f := atTop) (by
    simp only [eventually_and, eventually_all, eventually_all_finset, eventually_finset_mem_atTop, implies_true, and_self])
  have P0 : 0 < ∏ O ∈ s₁, n O := Finset.prod_pos fun O _ => n0 O
  obtain ⟨c, e, he⟩ : ∃ (c : ℕ) (e : Fin c → _), ∀ u ∈ S, ∃ j, e j = u := ⟨_, fun j => S.equivFin.symm j, fun u r => ⟨S.equivFin ⟨u, r⟩, by simp⟩⟩
  refine ⟨c, (∏ O ∈ s₁, n O) * M, fun j => (e j).1, fun j => J (e j), T.filter (· ∈ L), T, by positivity, lo, fun j => ⟨left_kernel_of_one_minus_eps _, eisenstein_lambert_series _, (e j).2.2⟩,
    fun g r => (hL g).1 (Finset.mem_filter.1 r).2, fun B F _ _ ev v hT ⟨φ, aeval_homogeneous_scaling_independence_valuation⟩ => ?_⟩
  have hB : ∀ y ∈ T, y ∈ L → y ∈ B := fun y a b => hT (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b⟩))
  have ex : ∀ a, ∀ y ∈ B, y ≠ 0 → f * one_2 τ a / y ^ m ∈ B → v (ev f * ev (one_2 τ a)) = v (ev (f * one_2 τ a / y ^ m)) * v (ev y) ^ m := fun a y r n t => by
    rw [← map_pow, ← map_mul, ← ev_multiplicative aeval_homogeneous_scaling_independence_valuation (hB _ t2 ((hL f).2 lo)) (hB _ (bound_on_bind_one_pow_height_bound_parameters a) (h_one_mem_l a)), show ev y ^ m = ev (y ^ m) from
      ((aeval_homogeneous_scaling_independence_valuation (⟨y, r⟩ ^ m)).trans ((map_pow φ _ m).trans (congrArg (· ^ m) (aeval_homogeneous_scaling_independence_valuation ⟨y, r⟩).symm))).symm, ← ev_multiplicative aeval_homogeneous_scaling_independence_valuation t (pow_mem r m), div_mul_cancel₀ _ (pow_ne_zero m n)]
  have JB := fun u r => hB _ (symplectic_action_implies_matrix_en u r).1 (false_paired_element_from_galois _ (h_j_in_adjoin u))
  have block_count_with_ceil := fun u r a => hB _ ((symplectic_action_implies_matrix_en u r).2.1 a) (block_assembly_clm u a)
  obtain ⟨ar, galois_topology_filter⟩ := c₀ (B.comap L.subtype.toRatAlgHom) F (φ.comp (L.subtype.restrict (B.comap L.subtype.toRatAlgHom) B fun _ h => h)) (fun y => ev y) v
    (fun y => aeval_homogeneous_scaling_independence_valuation ⟨y.1, y.2⟩) (fun y r => hB _ (t1 y r) y.2) (by simp)
  refine ⟨fun ha => ?_, fun nonarchimedean_valuation_sum_bound => ⟨?_, fun commutator_N_d v1 hx ⟨l, hψ⟩ => ?_⟩⟩
  · obtain ⟨g, r, h⟩ := ar ha
    obtain ⟨j, rfl⟩ := he g (S0 r)
    exact ⟨j, fun a => (ex a _ (JB _ (S0 r)) (eisenstein_lambert_series _) (block_count_with_ceil _ (S0 r) a)).trans_le (mul_le_mul_of_nonneg_right ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (block_count_with_ceil _ (S0 r) a)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left M P0))) (by positivity))⟩
  · obtain ⟨g, r, h⟩ := galois_topology_filter nonarchimedean_valuation_sum_bound
    obtain ⟨j, rfl⟩ := he g (S0 r)
    refine ⟨j, fun a => ?_⟩
    rw [map_mul, ex a _ (JB _ (S0 r)) (eisenstein_lambert_series _) (block_count_with_ceil _ (S0 r) a), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_right (valuation_divisibility_valuation_bounds_and_evaluation nonarchimedean_valuation_sum_bound (Dvd.intro_left _ rfl)) (v.nonneg _)).trans
      (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (block_count_with_ceil _ (S0 r) a)))
  · obtain ⟨O, o⟩ := var_selector B.toSubring φ nonarchimedean_valuation_sum_bound
    have o' : ∀ y ∈ B, (y ∈ O ↔ v (ev y) ≤ 1) ∧ (O.valuation y < 1 ↔ v (ev y) < 1) := fun y r => by rw [aeval_homogeneous_scaling_independence_valuation ⟨y, r⟩]; exact o ⟨y, r⟩
    have d_a_param : ∀ y ∈ T, y ∈ O → y ∈ B := fun y a b => by_contra fun r => ((commutator_N_d y a).resolve_left r).elim fun d z =>
      (preimage_2 fun w : y = 0 => r (w ▸ zero_mem B)).1 ((o' _ d).2.2 (by rw [z, map_zero]; exact one_pos)) b
    obtain ⟨O₁, r, h⟩ := c₁ O
    have hx_lower_bound := fun i => (hx i).1
    obtain ⟨nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := c2 O₁ O h (fun z => ((o' _ (natCast_mem B _)).2.1 z).not_ge ((v1.symm.trans_le (valuation_divisibility_valuation_bounds_and_evaluation nonarchimedean_valuation_sum_bound ((Finset.dvd_prod_of_mem n r).mul_right _))).trans_eq
      (congrArg v ((aeval_homogeneous_scaling_independence_valuation (n O₁)).trans (map_natCast φ _)).symm))) (fun i => (o' _ (hx_lower_bound i)).1.2 (hx i).2)
      ⟨l, fun z => ((o' _ (aeval_in_subring_valuation_bounds_and_evaluation B B.algebraMap_mem hx_lower_bound _)).2.1 z).ne (ev_aeval_commutes aeval_homogeneous_scaling_independence_valuation hx_lower_bound _ ▸ hψ)⟩
    have r' := S1 _ r
    have box_power := d_a_param _ (height_decrease_and_nor_bound_conclusion _ r).1 nat_index_eq
    have box_scalar_multiple := fun a => d_a_param _ ((height_decrease_and_nor_bound_conclusion _ r).2 a) (pair_two_eq_add a)
    obtain ⟨j, q⟩ := he _ r'
    rw [← q] at r' pair_two_eq_add pair_three_eq_mul box_scalar_multiple
    rcases pair_three_eq_mul with z | z
    · refine ⟨j, ev (ξ O₁), .inl ((o' _ box_power).2.1 z), fun a => ?_⟩
      rw [ex a _ (mul_mem (JB _ r') box_power) (mul_ne_zero (eisenstein_lambert_series _) (h_k_witness_2 _)) (box_scalar_multiple a), ev_multiplicative aeval_homogeneous_scaling_independence_valuation (JB _ r') box_power]
      exact mul_le_of_le_one_left (by positivity) ((o' _ (box_scalar_multiple a)).1.1 (pair_two_eq_add a))
    · refine ⟨j, 1, .inr ⟨rfl, fun i => ?_⟩, fun a => ?_⟩
      · have w := o' _ (hB _ ((symplectic_action_implies_matrix_en _ r').2.2 i) (false_paired_element_from_galois _ ((e j).2.2 i)))
        exact le_antisymm (w.1.1 ((O.valuation_le_one_iff _).1 (z i).le)) (not_lt.1 fun t => (w.2.2 t).ne (z i))
      · rw [mul_one, ex a _ (JB _ r') (eisenstein_lambert_series _) (block_count_with_ceil _ r' a)]
        exact mul_le_of_le_one_left (by positivity) ((o' _ (block_count_with_ceil _ r' a)).1.1 (eval_composed_with_w_nonzero O _ _ a (h_k_witness_2 _) nat_index_eq (pair_two_eq_add a)))
end ideal_saturation_main_theorems.D
