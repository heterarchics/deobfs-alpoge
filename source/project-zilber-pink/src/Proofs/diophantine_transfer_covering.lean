import Proofs.galois_intertwining_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem bounded_search_existence {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q : ℕ} {s : braid_structure i c q} (τ : auxiliary_data_weight_decomposition_proximity s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).direct_sum_decomposition ρ → is_vanishing_on_set (s.L ⊓ i.F) ρ (.refl ℂ) → is_vanishing_on_set s.L ρ (.refl ℂ) := by
  intro l m ρ col_dot_symm component_x z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ col_dot_symm) (map_invariant_under_equiv s.fl.2.2.1 component_x) (map_invariant_under_equiv s.fl.2.2.2.2.1 component_x)
    fun x => ⟨fun h => by simpa [Function.comp_def] using map_le_map_mulVecLin ρ.symm h, map_le_map_mulVecLin ρ⟩
  obtain ⟨j, theta_nonvanishing_teichmuller_lift_congruence⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.scaling_factor_existence.1.to_onnf_abbrev c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have map_to_V : star z ∈ s.L := (s.scaling_factor_existence.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := component_x y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz map_to_V) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz map_to_V) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' theta_nonvanishing_teichmuller_lift_congruence, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem dim_implies_structural_property (hE : algebra_extension_step) : transfer_bounded_covering := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ dvd_map hc adjusted_weight h_triangular co l m β hβ => ?_⟩
  have sp := bounded_search_existence τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.top_level_sigma_equals_base.ty
  have M := τ.top_level_sigma_equals_base.mem
  have K := s.determinant_nat_abs.1
  have hε := K.fa.2.2.1
  have q0 := b.quarter_min.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, partition_data b v e₁ := lift_fixed_matrix b b.pair_element.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := lift_fixed_matrix b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (module_tensor_product (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.is_rational_idempotent_iff_matrix_vanishing.2 he
  replace r : respects_quadratic_scaling b v e i.e := r
  have p_lifts_to_ring {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, coefficient_true_branch b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (lift_fixed_vector b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.is_rational_idempotent_iff_vector_vanishing.2 h.2⟩
  have matrix_int_to_zmod {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.scaling_factor_existence.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.scaling_factor_existence.1.to_onnf_abbrev c _ M.1 T.level_c_preservation.1
  obtain ⟨h, h1, h2⟩ := p_lifts_to_ring (ev T.mem.1) hL
  obtain ⟨x, x1, c0_prime_bound⟩ := p_lifts_to_ring ex (s.scaling_factor_existence.1.to_onnf_abbrev 2 _ M.2.1 T.level_c_preservation.2.1).2
  obtain ⟨E, A_succ2_E1, E2⟩ := p_lifts_to_ring (ev T.mem.2.1) (matrix_int_to_zmod M.2.2.1)
  obtain ⟨E', solve_linear_system, zmod_two⟩ := p_lifts_to_ring (ev T.mem.2.2.1) (matrix_int_to_zmod M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ is_pull_family v i.F σ ∧ is_pull_family v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (galois_equiv_congr g).not (galois_equiv_congr fun z m => g z m.2)) (fun _ _ d => and_congr (galois_equiv_trans_rho d).not (galois_equiv_trans_rho d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : compatible_data b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : compatible_data b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.matrix_conjugate h2 inf_le_right
  have Y := t.transfer_relation_c hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, A_succ2_E1, solve_linear_system]) (by omega) r K.fa.2.1 he h2 c0_prime_bound E2 zmod_two
  obtain ⟨t₀, t1, t2, sum_bounded_by_next_growth⟩ := tor Y.level_c_preservation.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have bound_iterated : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have card_le_two_pow_T {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have trace_of_triple_product : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← evaluation_norm_bound q0, ← Int.cast_natCast q]
    exact (nat_le_pow_T (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans dvd_map)) q0).2
  have majorant_bound_xkt {a c'} (p : a ∈ cons_bit i.𝔱) (z : bounded_representation_data D.L c' a) : OpSubgroupStructure v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (map_transpose s.R pd.ok.1 pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) trace_of_triple_product)
  have j_invariant_shifted_product : lifting_condition_integrality_embedding_bounded v.toVal (l.1 ^ q₁.factorization l) b.J' := matrix_norm_bound_under_field_automorphism v q0 b.rat.2.2.2.1 (.refl ℂ)
  have h_block_one := t.is_rational_idempotent_iff_matrix_vanishing.2 t.2
  have exists_renaming_subgroup_2 : shifted_finsupp_construction l δ ∈ G D₁.L ℚ_[l] := G_map_ring_hom _ h_triangular.1
  have eqv_scaling : shifted_finsupp_construction l w ∈ G D₁.L ℚ_[l] := G_map_ring_hom _ adjusted_weight.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := lagrange_interp_poly T.level_c_preservation.1 co (inj_on_powers_of_nonroot u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := lagrange_interp_poly T.level_c_preservation.1 (fun _ _ => weight_space_iff_ad_eigenvalue.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : compatible_data b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ monotone_sub {(shifted_finsupp_construction l δ).1}) : k ∈ of_lb_and y :=
    stabilizer_membership.2 (p.span_implies T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) h_triangular
      (c_vertex_element T.level_c_preservation.1 fun i _ y m => (hP i y m).trans (weight_space_iff_ad_eigenvalue.1 m).symm) g (centralizer_singleton_membership.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.level_c_preservation hε (bounded_weight_widen T.level_c_preservation.1 (by omega))⟩,
    ⟨fun y p k => card_le_two_pow_T ?_, fun x y => card_le_two_pow_T (t.homogenize_with_none he (by positivity) ?_ x y), fun x y => card_le_two_pow_T (t.homogenize_with_none h_block_one (by positivity) ?_ x y), ?_⟩,
    ⟨t.small_nats_distinct_mod_p_private hε, h_block_one, he, c0_prime_bound, (t.rational_idempotent_cancel_vector (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, refl_approximation_and_galois_equivariance, equiv_refl_approximation_and_galois_equivariance⟩).trans map_zero_approximation_and_galois_equivariance.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, mem_center_iff_commutes.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    eqv_scaling, t.injectivity_of_equiv_on_fixed (by rw [← mul_assoc, (group_G_membership.1 eqv_scaling).2 _ (t.small_nats_distinct_mod_p_private hε), mul_assoc, he]) he ((equiv_of_galois_element adjusted_weight).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => centralizer_singleton_membership.2 (t.comm_scalar_action_element hε h_triangular (P := Q) (h1 ▸ c_vertex_element T.level_c_preservation.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (stabilizer_membership.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, refl_approximation_and_galois_equivariance, fun z m => a z m.1⟩ _ refl_approximation_and_galois_equivariance fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := nat_le_pow_T (l := l) (a := (2 * c₁).factorial * (transpose_relation D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans dvd_map)) q0
    rw [evaluation_norm_bound q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.tower_10_pow_100 (by positivity) (majorant_bound_xkt M.1 T.level_c_preservation.1) k, j'.tower_10_pow_100 (by positivity) (majorant_bound_xkt M.1 T.level_c_preservation.1) k,
      (t.matrix_conjugate c0_prime_bound le_rfl).tower_10_pow_100 (by positivity) (x1 ▸ majorant_bound_xkt M.2.1 T.level_c_preservation.2.1) k]
  · rw [r]; exact lifting_condition_integrality_embedding_bounded.mul (fun x y => (pd.extract_witness_from_existential_bounded_field_degree_framework.1 x y).trans trace_of_triple_product) j_invariant_shifted_product (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (j_invariant_shifted_product x y).trans (le_mul_of_one_le_left (by positivity) bound_iterated)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (identity_matrix_degree_zero x y).trans (one_le_pow₀ l1), fun x y => (identity_matrix_degree_zero x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply sum_bounded_by_next_growth
    · rw [(group_G_membership.1 exists_renaming_subgroup_2).1, t.span_implies hε exists_renaming_subgroup_2 (equiv_of_galois_element h_triangular) c0_prime_bound (by rw [x1, co 0 _ T.level_c_preservation.2.2.1, zpow_zero, one_smul])]
    · rw [(group_G_membership.1 eqv_scaling).1, t.span_implies hε eqv_scaling (equiv_of_galois_element adjusted_weight) c0_prime_bound (by rw [x1, stabilizer_membership.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (G_map_ring_hom v.κ g)
    replace a1 : respects_quadratic_scaling b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨centralizer_singleton_membership.2 (commuting_element_product ((group_G_membership.1 g₀).2 _ hε)
      ((group_G_membership.1 K.ww.1).2 _ hε) a2 (.inr (((equiv_of_galois_element adjusted_weight).mul a1).teichm_ller_lift (centralizer_singleton_membership.1 c.1 ▸ a1.mul (equiv_of_galois_element adjusted_weight))))),
      stabilizer_membership.2 (by rw [← h1, ← a1.fin_enum_to_poly_ring, stabilizer_membership.1 c.2])⟩
    exact centralizer_singleton_membership.2 (t.injectivity_of_equiv_on_fixed (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (group_G_membership.1 g).2 _ (t.small_nats_distinct_mod_p_private hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (centralizer_singleton_membership.1 this))
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
