module
public import Proofs.witt_vector_trace
public import Proofs.p_adic_filter_trace_bound
public import Proofs.ring_hom_map_lifting

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {ψ φ A : Type} [CommRing A] {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ A} {c : extended_structure_with_pivot s ψ φ}

theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.polynomial_in_ideal_degree_bound (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure) (p : ℕ) [Fact p.Prime] (f : φ)
    {i j : Fin s.β.r} (hij : i ≠ j) :
    (fun x : witt_vector_ring_hom p A => (ghost_var_zero p (t.small c f) ^ p) x *
      tree_data_witt_verschiebung_filtration_2.witt_vector_tate_ratio p (x (t.base.branch_scalar j) - x (t.base.branch_scalar i))) ∈ witt_filter_submodule p (t.curry_at_pair c (.inr f)) (2 * p) := by
  have h_sum_elim_eq : (fun x : witt_vector_ring_hom p A => (ghost_var_zero p (t.small c f) ^ p) x *
      tree_data_witt_verschiebung_filtration_2.witt_vector_tate_ratio p (x (t.base.branch_scalar j) - x (t.base.branch_scalar i))) =
      ((c.lower f i j : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) - c.raise f i j) • ghost_var_one p (t.small c f) +
        ghost_var_zero p (t.coeff_map_3 f i j) ^ p * ghost_var_one p (t.part f i j) := by
    funext x
    have hu : (x (t.small c f)).coeff 0 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun w => w.coeff 0) (congrArg x (h.small_times_large_eq_one f))
      simp [map_mul, WittVector.mul_coeff_zero, h0] at h1
    have key := hT.poly_filtration_mono p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x (t.small c f)) (x (t.part f i j)) (x (t.coeff_map_3 f i j))
      (x (t.base.branch_scalar j) - x (t.base.branch_scalar i)) (c.raise f i j) (c.lower f i j) hu
      (by rw [← map_sub, ← map_pow, ← map_mul, ← map_pow, ← map_mul, h.part f i j hij])
      (by rw [← map_mul, h.coeff_map_3 f i j hij])
    simp only [Pi.pow_apply, witt_coeff_zero_simp_lemma, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ghost_var_one, smul_eq_mul]
    rw [key]
  rw [h_sum_elim_eq]
  have hs : t.small c f ∈ t.curry_at_pair c (.inr f) := Set.mem_insert _ _
  have hp : t.part f i j ∈ t.curry_at_pair c (.inr f) := Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have hc : t.coeff_map_3 f i j ∈ t.curry_at_pair c (.inr f) := Set.mem_insert_of_mem _ (Or.inr ⟨(i, j), rfl⟩)
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (monotone_in_subset_and_degree subset_rfl (by omega) (frobenius_image_mem_filtration_p hs))) ?_
  exact monotone_in_subset_and_degree subset_rfl (by omega)
    (mul_mem_filtration (pow_mem_filtration (generator_mem_filtration_one hc) p) (frobenius_image_mem_filtration_p hp))

private theorem ideal_membership_monotone {p : ℕ} [Fact p.Prime] {Z Z' : Set A} (morphism_evaluation_at_points : Z ⊆ Z') {n : ℕ}
    {G : (witt_vector_product_type p A)[X]} (hG : G ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (depth_to_nat_pow p Z) n) : G ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (depth_to_nat_pow p Z') n := by
  intro l
  exact ⟨fun hl => monotone_in_subset_and_degree morphism_evaluation_at_points le_rfl ((hG l).1 hl), (hG l).2⟩

private theorem single_product_identity {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (F : ι → M) (a b : ι)
    (m : ℕ) : ∏ l, F l ^ (Pi.single a m + Pi.single b 1 : ι → ℕ) l = F a ^ m * F b := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single a (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp),
    Finset.prod_eq_single b (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp)]
  simp

private theorem sum_singleton_support {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (m : ℕ) :
    ∑ l, (Pi.single a m + Pi.single b 1 : ι → ℕ) l = m + 1 := by
  simp [Finset.sum_add_distrib]
theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.uniform_ideal_membership_bound_linear_recurrence_and_polynomial_bounds [Finite φ] (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (i j : fiber_index_type s.σ.g) (m : ℕ),
      i.1.1 * m + j.1.1 = p + 1 → ∀ C : ∀ x : witt_vector_ring_hom p A, core_data_structure t.base x,
        ghost_var_zero p (t.small c f) ^ p *
          ghost_var_zero p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) *
          (fun x => (C x).core_family_coeff i j m) ∈ witt_filter_submodule p (t.curry_at_pair c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, hD⟩ := table_data.validity_conditions_ring_homomorphism_compatibility.recurrence_universal_solution h.base h.classes
  refine ⟨s.σ.degree_param_map_ring_hom_group * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1,
    fun p _ hkp f i j m hm C => ?_⟩
  have hp : s.σ.degree_param_map_ring_hom_group * s.β.d < p := by omega
  have h_j_lower_bound : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have hs : t.small c f ∈ t.curry_at_pair c (.inr f) := Set.mem_insert _ _
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : t.classes.curry_at_pair c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f ⊆ t.curry_at_pair c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres last_component_2 using fun x => trace_residue_decomposition (k := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (core_data_structure.witt_extension_transcendental_separable (C x) h.base)
  set sc : witt_vector_ring_hom p A → extended_fiber_index s.σ.g → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun x => (t.classes.pair_data_map x.reduce_element).scale f
  have hinj : ∀ x : witt_vector_ring_hom p A, Function.Injective fun l => (x (t.base.branch_scalar l)).coeff 0 := fun x =>
    ((h.base.map x.reduce_element).core_branch_property (C x).to_multilinear_map).injective
  have h_ratio_in_oval : ∀ q ∈ c.pivot_target_set f,
      (fun x : witt_vector_ring_hom p A => tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple (fun l => (x (t.base.branch_scalar l)).coeff 0) q) ∈
        (depth_to_nat_pow p (t.curry_at_pair c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : witt_vector_ring_hom p A => tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple (fun l => (x (t.base.branch_scalar l)).coeff 0) q) =
        ghost_var_zero p (t.base.boltzmann_factor q) := by
      funext x
      have e := coefficient_data.b_eq_at_q (h.base.map x.reduce_element).branch (c.ne_of_mem f q hq)
      rw [coefficient_data.map_compatible_with_ring_homomorphism_compatibility_5] at e
      exact e.symm
    rw [he]
    exact generator_mem_filtration_one (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have select_local_pick_structure : ghost_var_zero p (t.small c f) ^ p ∈ (depth_to_nat_pow p (t.curry_at_pair c (.inr f))).level p := by
    have house_pow_le_pow_house := pow_mem_filtration (generator_mem_filtration_one (p := p) hs) p
    rw [mul_one] at house_pow_le_pow_house
    exact house_pow_le_pow_house
  have eventually_near_zero : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), tree_data_witt_verschiebung_filtration_2.reduction_problem_data (c.pivot_target_set f) T i' j' →
      ∃ G ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (depth_to_nat_pow p (t.curry_at_pair c (.inr f))) (D * (m + 2)), ∀ x : witt_vector_ring_hom p A,
        (C x).trace_coefficient_map (sc x (.inl i) ^ m * sc x (.inl j)) i j m *
            algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯
              ((x (t.base.branch_scalar j')).coeff 0 - (x (t.base.branch_scalar i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator -
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯ ((x (t.base.branch_scalar i')).coeff 0)) /
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯
                  ((x (t.base.branch_scalar j')).coeff 0 - (x (t.base.branch_scalar i')).coeff 0))
              (tree_data_witt_verschiebung_filtration_2.teichmuller_polynomial (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple fun l => (x (t.base.branch_scalar l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator -
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯ ((x (t.base.branch_scalar i')).coeff 0)) /
                algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯
                  ((x (t.base.branch_scalar j')).coeff 0 - (x (t.base.branch_scalar i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x)) := by
    intro T i' j' hc
    let v : pair_with_distinct_indices (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, h_comap_eq_4⟩ := hD p f (.inr v) (c.inr_mem_lines f v hc) (Pi.single (.inl i) m + Pi.single (.inl j) 1)
    rw [sum_singleton_support] at hQ
    refine ⟨Q, ideal_membership_monotone nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hQ, fun x => ?_⟩
    have hQx := h_comap_eq_4 x (C x).to_multilinear_map
    rw [single_product_identity] at hQx
    exact (C x).trace_aeval_identity h.base (sc x) hm v hQx rfl rfl
  have key := hT.monotone_group_prop p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s.β.r) (witt_vector_ring_hom p A) (depth_to_nat_pow p (t.curry_at_pair c (.inr f)))
    (fun l x => x (t.base.branch_scalar l)) (fun x => (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(C x).adjoin_simple_generator⟯)
    (fun x => AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator)
    (fun x => (C x).trace_coefficient_map (sc x (.inl i) ^ m * sc x (.inl j)) i j m) res
    (ghost_var_zero p (t.small c f) ^ p) (c.pivot_target_set f) (D * (m + 2)) hinj hres h_ratio_in_oval select_local_pick_structure
    (fun i' j' hij => h.polynomial_in_ideal_degree_bound hT p f hij) eventually_near_zero Finset.univ c.root (c.chain_from_atTop_convergence f)
  have heq : ghost_var_zero p (t.small c f) ^ p *
      ghost_var_zero p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) *
        (fun x => (C x).core_family_coeff i j m) = fun x => (ghost_var_zero p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.branch_scalar l)).coeff 0)
            ((C x).trace_coefficient_map (sc x (.inl i) ^ m * sc x (.inl j)) i j m *
              aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C x).adjoin_simple_generator)
                (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (t.base.branch_scalar l)) - tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (t.base.branch_scalar c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : ghost_var_zero p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) x =
        sc x (.inl i) ^ m * sc x (.inl j) := by
      change x.reduce_element _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).product_expansion_via_trace h.base hp (last_component_2 x) _ hm c.root
  rw [heq]
  refine monotone_in_subset_and_degree subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have exponential_inverse_for_level_two : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D exponential_inverse_for_level_two
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.degree_param_map_ring_hom_group * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.ideal_membership_factorization [Finite φ] (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : fiber_index_type s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : witt_vector_ring_hom p A, core_data_structure t.base x, ∃ r ∈ witt_filter_submodule p (t.curry_at_pair c (.inr f)) (k * p),
        (fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m) = ghost_var_zero p (t.summand_weight c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, hk₀⟩ := h.uniform_ideal_membership_bound_linear_recurrence_and_polynomial_bounds hT
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, fun p _ hkp f j m hj hm C => ?_⟩
  have h_degree_bound_3 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.pivot_to_indexed_pair j m hm C
  rw [h.diagonal_base_case f, h.fiber_index_bound f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have h_inv_ge_one : t.base.computable_inv_computable_function_closure_2 ^ e ∈ t.curry_at_pair c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨ghost_var_zero p (t.base.computable_inv_computable_function_closure_2 ^ e) ^ r' * (ghost_var_zero p (t.small c f) ^ p *
    ghost_var_zero p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.computable_inv_computable_function_closure_2 ^ (c.A * e)) *
      fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m), ?_, ?_⟩
  · have h1 := mul_mem_filtration (pow_mem_filtration (generator_mem_filtration_one (p := p) h_inv_ge_one) r') hS
    refine monotone_in_subset_and_degree subset_rfl ?_ h1
    have h_cubic_identity : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : ghost_var_zero p (t.small c f) * ghost_var_zero p (t.complement_value c f) = 1 := by
      rw [← map_mul, h.small_times_large_eq_one, map_one]
    have hq : ghost_var_zero p t.base.q * ghost_var_zero p t.base.computable_inv_computable_function_closure_2 = 1 := by
      rw [← map_mul, h.base.q_mul_inv_eq_one, map_one]
    have exp_nilpotent_intertiner : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [full_data_linear_recurrence_and_polynomial_bounds.summand_weight, map_mul, map_pow, ← pow_mul, exp_nilpotent_intertiner]
    calc (fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m) =
        (ghost_var_zero p (t.small c f) * ghost_var_zero p (t.complement_value c f)) ^ p *
          (ghost_var_zero p t.base.q * ghost_var_zero p t.base.computable_inv_computable_function_closure_2) ^ (e * (p + r' + c.A)) *
            fun x => (C x).core_family_coeff c.pivot_to_indexed_pair j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
