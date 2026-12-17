import Proofs.poly_ring_hom_triangulation
import Proofs.valuation_integrality_conditions
import Proofs.ackermann_valuation_transfer
import Proofs.galois_transfer_matrices
import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.M.sparse_quadratic_condition
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift fast_growing_bounds_algebraic.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β]
theorem boundedness_monotone_in_radius {a : α} {b : β} (h : triangular_group_structure ℂ R a b) (l : R ≤ R') : triangular_group_structure ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem integrality_conditions_main {f g : α → ℂ} (h : hermitian_complex_structure ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : hermitian_complex_structure ℂ R fun p : α × ℂ => p.2) (a : α) :
    triangular_group_structure ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact bounded_polynomial_root_bound h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact bounded_polynomial_root_bound h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem rational_vector_intertwining (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    triangular_group_structure ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, triangular_group_structure ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) N 0 := ⟨l⟩
  exact ⟨integrality_conditions_main (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (filter_add_step (iterated_ack_right_bound b) 30) (iterated_ack_right_bound_bounded_by_A1 b 30)) (P.mono (filter_add_step (iterated_ack_right_bound b) 30) (iterated_ack_right_bound_bounded_by_A1 b 30)) x,
    fun v => integrality_conditions_main (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (filter_add_step (iterated_ack_right_bound b) 30) (iterated_ack_right_bound_bounded_by_A1 b 30))
      (P.mono (filter_add_step (iterated_ack_right_bound b) 30) (iterated_ack_right_bound_bounded_by_A1 b 30)) (x, v)⟩
theorem deriv_coefficient_vanishing (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : complex_invariance R S) :
    complex_invariance (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card ι) 0 := ⟨n'⟩
  have : sc_reaches_class (iterated_ack_right_bound b) N 0 := ⟨l⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) h).comp
  exact valuation_bound_implies_coverage b
theorem scaling {F : ℕ → ℕ} (g : fast_growing_structure F) (no : h_prime_avoidance_finite_basis F) (de : ring_homomorphism_transfer F) (un : scaling_integrality F) (scaling_factor_existence : closure_under_transitivity F) {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (h : galois_analytic_division_framework m R) :
    ∃ c : algebraic_closure_Q_in_C, c ≠ 0 ∧ ∀ I, multiplicative_submultiplicative m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.prod_pow_units h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := gl_scaling_invariance.ad (j := 0) b h2 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (a := 1) b (by decide))
  have n := (gl_scaling_invariance.ad b (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h3) n') (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (a := 1) b (by decide))).trans g.A_j_le_F
  replace n' := (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h1) n').trans g.A_j_le_F
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.range_characterization_of_embedding _).2 ⟨1, _, _, m.integer_matrix_one (I a.succ), m.integer_matrix_one (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := rational_vector_intertwining (N := T.k * (T.n + 1)) (le_trans b c.2.1 : growth_param_conditions (F R)) (h1.trans c.2.1) (by omega) (variable_radius_two m ξ)
  have a := g.A_j_le_F (R := F R) (j := 1)
  have r : ∀ I a, triangular_group_structure ℂ (F (F R)) (variable_radius_two m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact boundedness_monotone_in_radius (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.congruence_vanishing_with_moment_data I, derivations_valuations_frobenius.P.val_monomial_degree I, fun I' => ?_⟩) fun x => (m.derivative_injectivity x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact scaling_factor_existence _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (boundedness_monotone_in_radius ((q _ _).2 _) (by omega))
theorem condition_implies_property_sparse_quadratic_condition {D : data_bundle_almost_complex_lattice_automorphic} {M k r : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} (h : galois_descent_framework.cartan_matrix_condition M k θ) : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, kappa_injective, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨kappa_injective, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (bounded_lattice_approximation.action_preserves_parabolic (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (existence_large_set.aeval_scaled_homogeneous_subring_filter_adjoin p _ _)
theorem reflexivity (D : data_bundle_almost_complex_lattice_automorphic) : compatible_embedding_structure D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.minimal_sub_object 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [map_to_real_x, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end fast_growing_bounds_algebraic.M.sparse_quadratic_condition
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.G
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat)
open fast_growing_bounds_algebraic (bounded_integral_element_bounded_integrality uniform_filtration_lift_structure iterate_99)
open fast_growing_bounds_algebraic.M (monotone_predicate_le multiplicative_submultiplicative variable_radius_two algebraic_in_bounded_set)
open W (class_preserves_equivalence)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {Y : good_element_structure_graded_factorization_step} {reflection_fixes_v : analytic_division_lemma} {T : structure_equiv_lift} (K : (exists_decomposition c Y reflection_fixes_v).germ_data_structure T) {F : ℕ → ℕ}
theorem existence_of_factorization_with_evaluation_formula (g : fast_growing_bounds_algebraic.fast_growing_structure F) (sc : ∀ R (m : T.main_structure_graded_algebra_evaluation_complex), fast_growing_bounds_algebraic.M.galois_analytic_division_framework m R → ∃ c : arithmetic_galois_representation_data.algebraic_closure_Q_in_C, c ≠ 0 ∧ ∀ I, multiplicative_submultiplicative m (F^[5] R) (c • m.J I))
    (matrix_left_inverse : W.main_theorem_statement_polynomial_ring_hom_triangulation K.pt K.g) (J₁ n) {α β j} (h : matrix_inverse_pair D D' α β) (J : intertwining_matrix_structure_galois_transfer_and_transition_matrices α j) (C : D'.galois_descent_data_approximation_admissibility) {M w e R : ℕ} (s1 : bounded_integral_element_bounded_integrality D R) (s2 : bounded_integral_element_bounded_integrality D' R)
    (lv : fast_growing_bounds_algebraic.OpSubgroupStructure M R) (nm : fast_growing_bounds_algebraic.seminorm_structure C M (F R)) (col_dot_symm : fast_growing_bounds_algebraic.complex_invariance (F R) (fast_growing_bounds_algebraic.pair_in_scaled_fiber_product D'.X (C.θ M) fun y => C.θ M (map_to_real_x (1 : sq_matrix D'.n ℚ) *ᵥ y + 0)))
    (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, monotone_predicate_le (iterate_99 F R) (ideal_O_mul_vec_closed K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((ideal_O_mul_vec_closed K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (transpose_2 α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := approximation_main_estimate c Y reflection_fixes_v h J C p d wt
  have p_adic_prime_nonzero : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have double_poly_map := fun m ε s' (f : class_preserves_equivalence K.pt K.g (h.OpSubgroupStructure M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', class_preserves_equivalence K.pt K.g (h.OpSubgroupStructure M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (transpose_2 α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.integer_matrix_one i _ _).trans ((congrArg _ (double_poly_map m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.prod_pow_units s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have minimum_exponential_sum_implies_zero_derivative := (fast_growing_bounds_algebraic.gl_scaling_invariance.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.A_j_le_F
  have fin24_to_fin4_integer_table : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', class_preserves_equivalence K.pt K.g (h.OpSubgroupStructure M) θ (C.𝒯 M) (e := e) m ε s' → fast_growing_bounds_algebraic.M.galois_analytic_division_framework m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have shift_two := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (p_adic_prime_nonzero y)) f.ev.1
    rw [Fintype.card_fin] at shift_two
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (fast_growing_bounds_algebraic.complex_invariance _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (fast_growing_bounds_algebraic.M.sparse_quadratic_condition.deriv_coefficient_vanishing (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm (by omega))) g.A_j_le_F)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, height_zero_real, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := surjectivity_alpha h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) height_zero_real)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.coe_matrix_one, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, ad_J_is_idempotent_cubed, E, e2, transfer_integral_closure⟩ := matrix_left_inverse _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have bound_256C_sq_x_beta_le_C0prime : F^[5] (F (F (F (F R)))) ≤ iterate_99 F R := g.max_bound_bounded_arithmetic_instances_3_2 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.tag_of N, α * (ideal_O_mul_vec_closed K J₁ n).mat g = map_int_to_rat γ.1 * α → g ∈ A) →
        ∀ x x' v, C.is_Galois_equivariant_pair σ (transpose_2 α ((ideal_O_mul_vec_closed K J₁ n).pr x)) (transpose_2 α ((ideal_O_mul_vec_closed K J₁ n).pr x')) v → congruent_mod_n (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.projector_pair_structure σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, l_fixes_vector_c⟩ := transfer_integral_closure σ _ _ a' (property_under_scaling c Y reflection_fixes_v h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := tensor_factorization_of_related_vectors ((C.ex M σ p d a).2 _ _ v t (transfer_structure_congruence.relation_M_transitive t' r)).2.2 ((map_ne_zero σ).2 (p_adic_prime_nonzero y)) (p_adic_prime_nonzero y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := l_fixes_vector_c N A t (fun γ m => (h.lift_zero_mem.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, integer_matrix_one, total_scale⟩ := transcendence_flatness_framework.P.algebraic_fixed_point ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨fast_growing_bounds_algebraic.M.monotone_in_rank_bound s1, fast_growing_bounds_algebraic.M.monotone_in_rank_bound s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (ad_J_is_idempotent_cubed I).up bound_256C_sq_x_beta_le_C0prime⟩, h.mul_preservation⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.tag_of _)).trans h.lift_zero_mem, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.Z_F_family⟩, ζ, (integer_matrix_one.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (transcendence_flatness_framework.P.ring_aut_fixes_primitive_root (total_scale _ (.inl rfl)) a) fun b t => transcendence_flatness_framework.P.ring_aut_fixes_primitive_root (total_scale _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (algebraic_in_bounded_set nm.ζ)) fun b t => a _ (algebraic_in_bounded_set (fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward (algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C ℂ) (e2 b t)) bound_256C_sq_x_beta_le_C0prime)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (subtype_lift_eq q)).trans (double_poly_map m ε s' f ⟨y, q⟩ i)⟩
theorem conjunction_of_two_properties_galois_transfer_and_transition_matrices (Y : good_element_structure_graded_factorization_step) (reflection_fixes_v : analytic_division_lemma) (list_to_fin_function : transfer_bounded_covering) {S : zeta_measure_structure} (g : fast_growing_bounds_algebraic.fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (no : fast_growing_bounds_algebraic.M.h_prime_avoidance_finite_basis F) (de : fast_growing_bounds_algebraic.M.ring_homomorphism_transfer F)
    (un : fast_growing_bounds_algebraic.M.scaling_integrality F) (scaling_factor_existence : fast_growing_bounds_algebraic.M.closure_under_transitivity F) : fast_growing_bounds_algebraic.M.germ_bijection_existence (iterate_99 F) S ∧ fast_growing_bounds_algebraic.M.existence_claim_2 (iterate_99 F) S := by
  have sc := fun (T : structure_equiv_lift) R (m : T.main_structure_graded_algebra_evaluation_complex) => fast_growing_bounds_algebraic.M.sparse_quadratic_condition.scaling (R := R) g no de un scaling_factor_existence m
  have col_dot_symm := fun D M R (s : bounded_integral_element_bounded_integrality D R) (l : fast_growing_bounds_algebraic.OpSubgroupStructure M R) => nm.to_onnf_abbrev D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ fast_growing_bounds_algebraic.M.bounded_small_int s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ fast_growing_bounds_algebraic.M.bounded_small_int s.1 zero_le_one])
    (fun _ => show fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ fast_growing_bounds_algebraic.M.bounded_small_int s.1 zero_le_one) (fast_growing_bounds_algebraic.M.sparse_quadratic_condition.reflexivity D)
  have coordinate_growth_bound : ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {α β}, matrix_inverse_pair D D' α β → ∃ j, intertwining_matrix_structure_galois_transfer_and_transition_matrices α j ∧ (D = D' → α ≍ (1 : sq_matrix D.n ℚ) → j = 1) := fun h =>
    h.mul_preservation.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := list_to_fin_function _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : data_bundle_almost_complex_lattice_automorphic, intertwining_matrix_structure_galois_transfer_and_transition_matrices (D := D) (D' := D) 1 1 := fun D => (coordinate_growth_bound conjugation_refl).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {α β j}, matrix_inverse_pair D D' α β → intertwining_matrix_structure_galois_transfer_and_transition_matrices α j → ∀ (C : D'.galois_descent_data_approximation_admissibility) {M w}, 0 < M → 3 ∣ M → good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D' M (C.θ M) w → ∀ e,
      ∃ (c : chart_data_structure D) (T : structure_equiv_lift), c.N = good_dim D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (exists_decomposition c Y reflection_fixes_v).germ_data_structure T, W.main_theorem_statement_polynomial_ring_hom_triangulation K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_entry_bound_conjTranspose D) (Y.matrix_entry_bound_conjTranspose D')
    obtain ⟨_, θ, -, -, m⟩ := approximation_main_estimate c Y reflection_fixes_v h J C p d wt
    obtain ⟨T, k⟩ := W.existence_of_triangulation_with_property (exists_decomposition c Y reflection_fixes_v) _ ⟨⟨_, w, _, e, θ, m.tocartan_matrix_condition, rfl⟩, co_y_x_fixed_by_l_and_pm c Y reflection_fixes_v h J C⟩
    have := (Y.action_preserves_subspace_and_rank D D' α ⊤ _ h.lift_map_ring_equiv_compat matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.top_divides_y0).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.product_height ⊤ D.y₀ = good_dim D.L D.y₀ by rw [data_bundle_almost_complex_lattice_automorphic.product_height, show real_span_lie (⊤ : nat_le_mul_class D.n) = ⊤ from top_unique fun _ _ => L.mem_real_span_top, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ zero_mem_V)).1.trans this), k⟩
  refine ⟨fun D R l D' α M p_adic_prime_nonzero lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, matrix_inverse_pair D (D' i) (α i) β)
    choose j J _ using fun i => coordinate_growth_bound (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => fast_growing_bounds_algebraic.M.sparse_quadratic_condition.condition_implies_property_sparse_quadratic_condition (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, matrix_left_inverse⟩ := key (v ⟨0, p_adic_prime_nonzero⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, p_adic_prime_nonzero⟩)
    have ch := g.prod_pow_units s.1
    exact ⟨T, ideal_O_mul_vec_closed K (J₁ D) n, fun i => (existence_of_factorization_with_evaluation_formula K g (sc T) matrix_left_inverse _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (col_dot_symm _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := fast_growing_bounds_algebraic.M.sparse_quadratic_condition.condition_implies_property_sparse_quadratic_condition wt
  obtain ⟨c, T, n, k, K, matrix_left_inverse⟩ := key conjugation_refl (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := existence_of_factorization_with_evaluation_formula K g (sc T) matrix_left_inverse (J₁ D) n conjugation_refl (J₁ D) _ s s l (nm.nm D M R s l) (col_dot_symm D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.inverse_right_mul_eq_one _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [hom_identity_action, mul_comm])).trans (mul_right_comm t _ t'))⟩
end almost_complex_lattice_automorphic.galois_analytic_division_framework.G
