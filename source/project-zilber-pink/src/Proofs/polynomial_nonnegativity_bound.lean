import Proofs.diophantine_approximation_bounds_6
import Proofs.diophantine_approximation_bounds_10
import Proofs.integrality_algebraic_independence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.eigendecomposition_data
open Matrix MvPolynomial almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar structure_ambient_group_axioms is_good_basis is_zariski_dense_subset)
theorem bound_rho_single {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {g a b : ℕ} (_ : g ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : a ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : b ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have pow_four_le_two_pow : ∀ j, fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A j normalized_valuation_ratio_diophantine_approximation_and_valuation) fun _ => 4 := fun j => fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound (a := 4) (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact pow_four_le_two_pow _ | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
theorem polynomial_bound_composition (commutator_x : m_def_5) {n c₁ c₃ c : ℕ} (li : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.auxiliary_linear_relation => h n) c₁) {c₂ : ℕ → ℕ} (nat_literal_bound : ∀ e, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.definable_lattice_transfer => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.lift_property_through_extension => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ bounded_of_succ h_witness_87 E k k' m m' r' a b u S B e_base_sequence kappa_injective n_drop_first_var l_degree property_embedding_monotone_in_R fa fb valuation_prime_not_dvd sp it ⟨I, ib⟩ index_three hS => ?_
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, ch⟩ := ex commutator_x hβ
  have M0 := E.pos.2.1
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.derivation_as_end D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans bounded_of_succ
  replace cl := cl _ en
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.derivation_as_end D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left bounded_of_succ 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize 1 + n ^ 2 + 2 * n = g at hc one_point_weighted_sum_probabilistic_independence_bounds
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have real_part : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_pow_le_mul : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 real_part h_pow_le_mul ⊢
  have spec_condition_a : 0 ≤ T := e_base_sequence.trans h_pow_le_mul
  have complex_test_function : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have ceil_t_pow : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have triple_y_one_one_y_inv : ∀ l, D.symplectic_change_of_basis M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_sum_cube_bound : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 triple_y_one_one_y_inv valuation_prime_not_dvd).trans (one_point_weighted_sum_probabilistic_independence_bounds _ ceil_t_pow))).trans complex_test_function
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.symplectic_change_of_basis M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, nonvanishing_up_to_scalar B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, bounded_integral_element_conjecture_hypothesis_coercions ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ bounded_of_succ h_witness_87 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨property_embedding_monotone_in_R.1, fun j v => property_embedding_monotone_in_R.2 j (by omega)⟩ triple_y_one_one_y_inv valuation_prime_not_dvd (fun j => ⟨e ▸ power_of_bounded_function_q_submodule_and_formal_series (fa j) k₂, (sp _).1 (e ▸ power_of_bounded_function_q_submodule_and_formal_series (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, y0_in_domain_X, n _ y0_in_domain_X⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.matrix_determinant_and_nullspace.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.matrix_determinant_and_nullspace.mono (mul_pow s _ _ ▸ W.matrix_determinant_and_nullspace.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_pow_le_mul e_base_sequence spec_condition_a)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le ceil_t_pow)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.matrix_determinant_and_nullspace.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, p_adic_prime_nonzero, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb index_three fun y v => (hS y v).2.1
  obtain ⟨l', α, h_l_exists_4, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => index_three y v (funext fun j => (pow_eq_zero_iff'.1
    (wint_vanishing (wint_linear_combination (fun i => (it i).1) p_adic_prime_nonzero fun y v => eγ y v j) n_drop_first_var v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_rho_3⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) n_drop_first_var
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_rho_3]; field_simp
  have ia := fun i => wint_scalar_multiple (it i).1 (ρ := ρ) fun z => div_ne_zero h_l_exists_4 p_adic_prime_nonzero (by rw [← h_rho_3, z, zero_pow n_drop_first_var.ne'])
  have fa : ∀ i, D.symplectic_change_of_basis M k fun y => (ρ • a y) i := fun i => bounded_fn_smul ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have unit_factor_two : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.symplectic_change_of_basis M (k' * k) f →
      (∀ j, D.symplectic_change_of_basis M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.derivation_as_end D + 1) → _, is_good_basis D.X fun y => b y ∘ I) →
      (∀ i, bounded_integral_element_conjecture_hypothesis_coercions V (α i)) → (∀ j i, bounded_integral_element_conjecture_hypothesis_coercions V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ structure_ambient_group_axioms D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ kappa_injective n_drop_first_var l_degree d_dx2 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_finrank_nonneg_2, h, h'⟩ := nat_literal_bound _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.submatrix_2 E M0 n_drop_first_var (by
      rintro (_ | o); exacts [d_dx2, (mul_one k').symm ▸ fb o]) property_embedding_monotone_in_R (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, etale_and_subring⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) kappa_injective
      have q : ∀ x α, (∀ i, bounded_integral_element_conjecture_hypothesis_coercions V (α i)) → l * x = α ⬝ᵥ u y → bounded_integral_element_conjecture_hypothesis_coercions (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [etale_and_subring, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact lifting_condition_integrality_embedding_bounded.dot_product h hs
      refine ⟨t, fun z => mul_ne_zero s0 p_adic_prime_nonzero (by rw [← etale_and_subring, z, zero_pow kappa_injective.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (property_embedding_monotone_in_R.1 v)), lifting_condition_integrality_embedding_bounded.factorization_exponent_stability_result kappa_injective (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (property_embedding_monotone_in_R.1 v) o))])
      (one_point_weighted_sum_probabilistic_independence_bounds _ (by nlinarith))) ib (wint_linear_combination it p_adic_prime_nonzero eα)
    have l_degree : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast l_degree
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.derivation_as_end D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_finrank_nonneg_2, W.matrix_determinant_and_nullspace.mono h le, dim_monotone_in_subspace h' le⟩
  choose d n1 h2 h3 using fun i => unit_factor_two k k' m' _ b _ γ kappa_injective n_drop_first_var (by omega) (power_of_bounded_function_q_submodule_and_formal_series (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have frobenius_lift_degree_bound_result : ∀ o, D.symplectic_change_of_basis M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, power_of_bounded_function_q_submodule_and_formal_series (fb _) k]
  choose d' shift_two h4 h5 using fun j => unit_factor_two k' k m _ (fun y => ρ • a y) _ α n_drop_first_var kappa_injective (by omega) (power_of_bounded_function_q_submodule_and_formal_series (fb j) k) fa ia (lift_equiv kappa_injective n_drop_first_var ⟨_, y0_in_domain_X⟩
    (fun j j' P P' p p' e => ch.minimal_primes_degree_bound (bounded_fn_weighted_homogeneous_eval frobenius_lift_degree_bound_result p).1.1 (bounded_fn_weighted_homogeneous_eval frobenius_lift_degree_bound_result p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => wint_linear_combination ia p_adic_prime_nonzero fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have upper_sub : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have l_degree : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @scaling _ κ D.X k a f _ _ _ (Sum.elim d d') _ T upper_sub (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, shift_two o]), W.matrix_determinant_and_nullspace.mono (sc _ 0 b 0).1 (by linarith),
    fun i => dim_monotone_in_subspace ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => dim_monotone_in_subspace ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩
theorem existence_bounded_degree_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (commutator_x : m_def_5) {n : ℕ} (h : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 18 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.lift_property_through_extension => h n) c := by
  obtain ⟨c₁, a, li⟩ := existence_bound_A5_smoothness_elimination_density f_preserves_bound commutator_x h
  have g : 1 + n ^ 2 + 2 * n ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation := by clear a li; repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
  exact (fast_growing_bounds_algebraic.polynomial_growth_bound.shifted_value (j := 13) (k := 5) (fast_growing_bounds_algebraic.polynomial_growth_bound.growth_bound_extraction (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) (bound_rho_single (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) g a le_rfl))).imp fun c p => ⟨p.1, polynomial_bound_composition commutator_x li W.weighted_homogeneous_constructions.inductive_step_bound_weighted_homogeneous_constructions
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) p.2⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.eigendecomposition_data
