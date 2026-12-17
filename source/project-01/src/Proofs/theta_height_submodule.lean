import Proofs.theta_abelian_heights_2
import Proofs.polarization_lattice_membership
import Proofs.posdef_matrix_decomp
import Proofs.vanishing_ideal_submodule
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module

theorem vanishing_ideal_filter.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary W) (z : Fin g → ℂ) : ∃ a, affine_transform W a = z := by
  obtain ⟨a, b, h⟩ := posdef_decomposition.mvpoly_eq_sum_monomials_from_support W h.2 z
  exact ⟨(a, b), h⟩

theorem vanishing_ideal_filter.bounded_cover_monotone {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : symmetric_positive_definite_imaginary W) {ψ : growth_bound_schwarz g h} {y : growth_bound_schwarz h h} (p : good_intermediate_field Ω W C ψ) (q : good_intermediate_field W W C' y) :
    good_intermediate_field Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, real_combined_power_bound⟩ := p
  obtain ⟨M, m1, rho_inv_mul_eq_one⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := vanishing_ideal_filter.on sg (N *ᵥ affine_transform Ω a)
  obtain ⟨c', hc'⟩ := vanishing_ideal_filter.on sg (N *ᵥ affine_transform Ω a')
  have h1 := rho_inv_mul_eq_one c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (real_combined_power_bound a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem vanishing_ideal_filter.ackermann_growth_bound_theta_height_main_proofs (growack_function_properties_holds : growack_function_properties) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((vanishing_ideal_filter.base_case_implies_step g _ rfl).trans (growack_function_properties_holds.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (growack_function_properties_holds.2.1 0 g)))).trans (growack_function_properties_holds.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem vanishing_ideal_filter.join_adjoin_refinement (hul : submodule_lattice_property) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : theta_structure_theta_abelian_variety_heights e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, divisibility_at_point (fun m : ℤ => x (m • n • a)) (p * q) → divisibility_at_point (fun m : ℤ => x (m • n • a)) p ∨ divisibility_at_point (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.fin_measurable, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, primrec_snd_unpair⟩, max_valuation⟩ := vanishing_ideal_filter.max_valuation (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, primrec_snd_unpair, fun n n0 l hl hw p q hpq => ?_⟩
  have bound_n_H : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ vanishing_ideal_filter.ideal_homogeneous_condition e ϑ U, divisibility_at_point (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem bound_n_H m)
    exact vanishing_ideal_filter.lift_2 hc (F.ne _) (vanishing_ideal_filter.mem_vanishing_ideal_iff_vanishing_ideal_filter.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, theta_nonvanishing_bound, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, divisibility_at_point (fun m : ℤ => x (m • n • a)) p → p ∈ vanishing_ideal_filter.ideal_homogeneous_condition e ϑ U' := fun p hp => vanishing_ideal_filter.integrand F.fin_measurable.diff r fun v ratio_le_sum_cross k var_index_eq hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k var_index_eq hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact vanishing_ideal_filter.orbit_set_is_closed x _ (x b) ((t v b hb).1 ratio_le_sum_cross) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := max_valuation U' ⟨r, N * n, mul_ne_zero theta_nonvanishing_bound n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (vanishing_ideal_filter.height_one_ideal F.fin_measurable.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem main_theorem_from_growth_and_height_hypotheses (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (hul : theta_abelian_variety_heights.submodule_lattice_property) (ind : theta_abelian_variety_heights.class_induction_statement) (base_iteration_existence_corollary : theta_abelian_variety_heights.base_iteration_existence) (rat : theta_abelian_variety_heights.homomorphism_height_bound) (existence_of_theta_with_polarization_theta_height_main_proofs : theta_abelian_variety_heights.existence_of_theta_with_polarization_theta_abelian_variety_heights) (fin : theta_abelian_variety_heights.exists_torsion_bound) (transfer_ideal_transfer : theta_abelian_variety_heights.uniform_bounded_torsion_property) (tor : theta_abelian_variety_heights.dimension_one_membership) (implies_3_2 : theta_abelian_variety_heights.growth_rate_inequalities_theta_abelian_variety_heights) : theta_abelian_variety_heights.prime_divisibility_property := by
  intro gl_integral_lift K _ A m c s T _ x τ ρ matrix_factorization_consequence g_at_base ψ hψ f C hf sum_is_type_fn P
  obtain ⟨Λ, u, H, ϑ, F, bounded_function_finset, -⟩ := existence_of_theta_with_polarization_theta_height_main_proofs _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum T x τ ρ matrix_factorization_consequence
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.mvpoly_eq_sum_monomials_from_support (up A P)
  have fiber_over_set : ∀ (ψ' : growth_bound_schwarz A.dim (8 * A.dim)) (f' : theta_abelian_variety_heights.main_structure_unitary_approximation_setup A →+ T) (N : Matrix _ _ ℂ), period_lift_condition s ρ ψ' f' → (∀ a, affine_transform s.W (replace_form (ψ' a)) = N *ᵥ affine_transform s.X.Ω (replace_form a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := vanishing_ideal_filter.on bounded_function_finset.sg (N *ᵥ z₀)
    rw [← hb]
    exact (bounded_function_finset.subring_of_pairs b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, var_index_eq, l, hl, hk⟩, join_adjoin_refinement⟩ := vanishing_ideal_filter.join_adjoin_refinement hul F (fiber_over_set ψ f N₁ hf n1)
  have generator_Lambda_formula : affine_transform s.W '' fiber_structure (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (bounded_function_finset.lattice_span b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := vanishing_ideal_filter.on bounded_function_finset.sg z
    exact ⟨b, (bounded_function_finset.lattice_span b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, cross_term_matrix, h_block_mul_vec, composite_factor, nat_index_eq, pair_two_eq_add⟩ := transfer_ideal_transfer _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [generator_Lambda_formula]; exact u1)
  have commute_p_lambda : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := vanishing_ideal_filter.on bounded_function_finset.sg l
    have hb := (bounded_function_finset.lattice_span b).1 hl
    obtain ⟨a, rfl⟩ := group_action_lifting.T.torsion_free_lattice_embedding (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← composite_factor]
    exact (bounded_function_finset.lattice_span _).2 (group_action_lifting.T.lattice_membership_iff_rational_lattice.2 (h_block_mul_vec a (group_action_lifting.T.lattice_membership_iff_rational_lattice.1 hb)))
  have e2 : ∀ a, affine_transform s.W (replace_form ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ affine_transform s.X.Ω (replace_form a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact composite_factor _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => h_block_mul_vec _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ matrix_factorization_consequence
  obtain ⟨f', i'⟩ : ∃ f', period_lift_condition s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := fiber_over_set _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk join_adjoin_refinement
  have predicate_pullback_morphism : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero var_index_eq, F.base.ker.2 _ (by
    have q := nat_index_eq _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 commute_p_lambda)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero g_at_base
  have hB := tor gl_integral_lift _ T _ s.k _ _ x _ _ (base_iteration_existence_corollary K A m c s T x τ ρ matrix_factorization_consequence g_at_base) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (vanishing_ideal_filter.ackermann_growth_bound_theta_height_main_proofs growack_function_properties_holds _ g1))
  have ho := vanishing_ideal_filter.to_fin_conversion (S := {a | CompatibleResidueMapClass s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ matrix_factorization_consequence _ h2 f' _ i' (vanishing_ideal_filter.bounded_cover_monotone bounded_function_finset.sg sum_is_type_fn cross_term_matrix) _).1, predicate_pullback_morphism.nsmul⟩) hB
  have approx_zero_diophantine_approximation_main_3 := Nat.mul_pos predicate_pullback_morphism.addOrderOf_pos n0
  have h_nsmul_mem := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at h_nsmul_mem
  refine ⟨_, approx_zero_diophantine_approximation_main_3, vanishing_ideal_filter.le_of_le_default finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((implies_3_2 _).1 g1).1, join_adjoin_refinement _ approx_zero_diophantine_approximation_main_3.ne' _ ((F.base.ker.1 _).1 h_nsmul_mem) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (pair_two_eq_add z)) _
end theta_abelian_variety_heights.P
