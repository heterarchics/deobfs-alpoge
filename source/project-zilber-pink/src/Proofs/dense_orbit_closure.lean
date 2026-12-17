import Proofs.lie_algebra_orthogonal_complement
import Proofs.fixing_subgroup_galois
import Proofs.algebraic_ratio_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Top (complex_structure_matrix good_subspace_with_prime_rank)
variable {D D' D'' : data_bundle_almost_complex_lattice_automorphic} {U V W Z : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {N N' : ℕ} {t : vec_2 D.n ℤ}

theorem equiv_extension_preserves_injectivity {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem linear_map_commutes_with_scalar (a : vec_2 D.n ℤ) : cast_vec_int_to_rat (N • a) = (N : ℚ) • cast_vec_int_to_rat a := funext fun i => by simp [cast_vec_int_to_rat]
theorem den_cocycle_identity (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (p : 0 < N') : D.valuation_divisibility_property_bounded_integer_matrix_constructions U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, linear_map_commutes_with_scalar b ▸ U.smul_mem _ u.1, fun x v => by
    rw [linear_map_commutes_with_scalar, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem divisibility_join (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (h' : D.valuation_divisibility_property_bounded_integer_matrix_constructions V N) (d : D.shift_deriv U = U) (c : V ≤ D.exists_commute U) : D.valuation_divisibility_property_bounded_integer_matrix_constructions (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ transpose_relation D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((bounded_lattice_approximation.dot_prod_coe_commute u v).symm.trans
    (adjoint_kernel_and_exponential_coordinate_bounds.bilinear_form_vanishes_on_ker d _ (coe_mem_real_span p) _ (coe_mem_real_span (c q))))
  have e : cast_vec_int_to_rat (b + b') = cast_vec_int_to_rat b + cast_vec_int_to_rat b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup bound_iterated c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := dot_product_symmetry (L := D.L) u (cast_vec_int_to_rat b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at k_leq_R_bound c2 ⊢
  linarith [k_leq_R_bound u p, c2 v q, o _ bound_iterated v q, o u p _ c1]⟩
theorem annihilator_extension_simple_lie_algebra_realization {ω : sq_matrix D.n ℚ} (h : ω ∈ compose_single D.L ℚ) {a z : vec_2 D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem central_element_is_zero (h : U ≤ D.exists_commute V) : closure_transfer_across_spans D U ≤ D.exists_commute V := span_le_of_mem.2 fun _ u _ v => mem_iff_ad_zero.2 fun b w => annihilator_extension_simple_lie_algebra_realization u (mem_iff_ad_zero.1 (h v) b w)
theorem orthogonality_in_dual_space : D.exists_commute (closure_transfer_across_spans D U) = D.exists_commute U := le_antisymm (order_reversal (U_subset_extended_module.trans (order_reversal le_rfl))) (order_reversal (central_element_is_zero (order_reversal le_rfl)))
theorem closure_eq_bottom_closure : commutator_set D U ⊥ = D.exists_commute U := rfl
theorem annihilator_le_closure_of_intersection (f : complex_structure_matrix D W) (o : D.compatible_tau_lie W x) (o' : D.compatible_tau_lie Z x) {A : Set (vec_2 D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ closure_transfer_across_spans D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ compose_single D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => annihilator_extension_simple_lie_algebra_realization u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := orthogonal_complement_projection _ (fun _ => bounded_lattice_approximation.lie_module_property (preserved_by_extension_simple_lie_algebra_realization_2 (inter_simultaneous_diagonalization_lie o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((span_le_of_mem (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (bounded_lattice_approximation.lie_module_property (adjoint_kernel_and_exponential_coordinate_bounds.top_contains_X o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (transpose_relation D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 u
  obtain ⟨r, r1, r2⟩ := orthogonal_complement_projection W (fun _ => bounded_lattice_approximation.lie_module_property o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := bounded_lattice_approximation.lie_module_property (inter_simultaneous_diagonalization_lie o' o) ⟨(z r).2 fun a m => bounded_lattice_approximation.lie_module_property o (o.2.1 a (l m) r r1) fun d n => by
    rw [ad_skew_orthogonality, ← r2 _ (o.2.1 a (l m) d n), ← ad_skew_orthogonality, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, centralizer_bilinear_form_symmetry u, v2 _ (extended_module_closed_under_scalar u d (U_subset_extended_module n))]
  exact (toBilin'_apply' _ _ _).trans ((centralizer_bilinear_form_symmetry u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem closure_membership_transfer_simple_lie_algebra_realization (d : D.shift_deriv U = U) (l : U ≤ D.minimal_sub_object y) (hy : y ∈ D.X) (o : D.compatible_tau_lie (D.exists_commute U) x) (w : x - y ∈ real_span_lie (D.exists_commute U))
    (p : transfer_structure_congruence.root_data_structure D (D.exists_commute U) t x) (g : ∀ a ∈ complex_analytic_bound D U t, ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.minimal_sub_object x := by
  have m := projection_satisfies_relation o.1
  have n := fun a u => mem_annihilator_iff_mul_vec.1 (point_stabilizer_le_submodule (mem_V_implies_mem_annihilator_pair o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ complex_analytic_bound D U t, u - c ∈ D.minimal_sub_object x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (point_stabilizer_le_submodule (V := D.minimal_sub_object x ⊔ D.exists_commute U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ real_span_sup.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := mem_iff_ad_zero.1 p.1 _ v
    rwa [ad_additive_adjoint_structure_constants, add_mulVec, mem_iff_ad_zero.1 ((p_adic_density_averaging.membership_iff_algebraic_bounds_and_galois_orbit_estimates o.1).2 (bounded_approximation_properties.computable_snd_snd_triple p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', abs_le_one_cases, main_result_step_three⟩ := k u' v'
  have := m.2.1 _ c2 _ main_result_step_three
  rwa [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub, mulVec_sub, mem_iff_ad_zero.1 abs_le_one_cases.1 u v, ad_antisymmetric_simultaneous_diagonalization_lie c u', mem_iff_ad_zero.1 c1.1 u' v', g c c1 c' abs_le_one_cases.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem bounded_annihilator_existence (h : x ∈ D.X) {X : ℕ} (s : bounded_rational_submodule W X) (k : ∀ a ∈ W, spectral_sl2_analytic D x a) : ∃ t : vec_2 D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    cast_vec_int_to_rat t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ cast_vec_int_to_rat t = 0 → ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = cast_vec_int_to_rat a ∧ ∀ i, |a i| ≤ X}
  haveI := card_le_two_pow_T.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (k_leq_R_bound.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (bound_iterated v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, cast_vec_int_to_rat])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (card_le_two_pow_T.fintype_card_le_finrank.trans_eq (by simp))
theorem main_approximation_theorem_simple_lie_algebra_realization (monomial_inverse_map : def_integral_approximation_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (submatrix_2 : Ab_condition_def) (p0 : exists_norm_bounding_vector) (t1 : analytic_diophantine_approximation) (D : data_bundle_almost_complex_lattice_automorphic) (P : gl_int D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.approximable_by_witness P c y → y ∈ real_span_lie W → complex_structure_matrix D W → U ≤ W → valuation_det_bounds D U y → (∃ N ≤ B, D.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D U) N) →
      (∃ N ≤ B, D.valuation_divisibility_property_bounded_integer_matrix_constructions W N) → ∃ t x, x ∈ D.shifted_set (D.exists_commute U) y ∧ x ∈ real_span_lie W ∧ height_growth_structure D x U t (B ^ k) ∧ |transfer_structure_congruence.fixed_subfield_def D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P hc
  obtain ⟨a, submatrix_2⟩ := submatrix_2 D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := p_adic_density_averaging.monotone_cyclotomic_field_height_bounds D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, bounded_rational_submodule A X → bounded_rational_submodule V X → bounded_rational_submodule (D.exists_commute A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((submatrix_2 _ _ (integral_lift_result.mono
    ((submatrix_2 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (integral_lift_result.mono h' le_add_self)).1
  obtain ⟨c₁, bound_iterated⟩ : rho_structure fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, k_leq_R_bound⟩ : rho_structure fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, card_le_two_pow_T⟩ : rho_structure fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, block_matrix_assembly⟩ : rho_structure fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, shift_two⟩ ⟨N', degree_triple, square_cubic_bound⟩ => ?_⟩
  have one_le_I_one := strong_implies_weak_condition (U := W) ⟨r.1, f.1, m⟩
  have one_le_two_pow_nat := (le_H_plus_one_times_pi D U y ex.1.1).2.2.2.1
  have positive_definite_preserved_by := inter_simultaneous_diagonalization_lie one_le_two_pow_nat one_le_I_one
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have cancellation_mod_three : bounded_rational_submodule (D.exists_commute U ⊓ W) (B ^ c₁) := integral_lift_result.mono (orthogonality_in_dual_space (U := U) ▸ s2 (integral_lift_result.mono (hC _ y N r (preserved_by_extension_simple_lie_algebra_realization_2 ex.1.1) shift_two).1 (sq n1))
    (integral_lift_result.mono (hC _ y N' r one_le_I_one square_cubic_bound).1 (sq degree_triple))) (bound_iterated B b)
  obtain ⟨M, m1, double_poly_map⟩ := (submatrix_2 _ _ cancellation_mod_three).1 y positive_definite_preserved_by
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r positive_definite_preserved_by double_poly_map
  obtain ⟨x, x1, c0_prime_bound⟩ := t1 D t₀ _ y M v p0 positive_definite_preserved_by v1
  have existence_bound_nat_param : bounded_rational_submodule (.span ℚ {cast_vec_int_to_rat (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (p_adic_density_averaging.dot_product_bound_derivation_property_equivalence (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (k_leq_R_bound B b)))⟩)
  have h1 : ∀ a ∈ D.exists_commute (.span ℚ {cast_vec_int_to_rat (v *ᵥ t₀)}) ⊓ (D.exists_commute U ⊓ W), spectral_sl2_analytic D x a := fun a u => c0_prime_bound.2 a u.2 (p_adic_density_averaging.span_orthogonality_characterization.1 u.1)
  obtain ⟨t, g1, g2, eta2_over_eta3_cubed⟩ := bounded_annihilator_existence x1.1 (s2 existence_bound_nat_param (integral_lift_result.mono cancellation_mod_three (le_add_self.trans (k_leq_R_bound B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (card_le_two_pow_T B b))
  have n0_times_c0_cubed_bound : x ∈ D.shifted_set (D.exists_commute U) y := ⟨x1.1, (real_span_inf.le x1.2).1⟩
  have delta_le_v0_times_two_pow_T : x ∈ real_span_lie W := sub_add_cancel x y ▸ add_mem (real_span_inf.le x1.2).2 m
  have n_is_positive_choice_cardinality_bounds := adjoint_kernel_and_exponential_coordinate_bounds.dual_annihilation_implies_ad_kernel_membership (h1 _ g2)
  have al : ∀ {a b : vec_2 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 h)
  have analytic_zeta_polynomial_dependence_result : complex_analytic_bound D U t ≤ D.exists_commute (LinearMap.ker (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin) := (annihilator_le_closure_of_intersection f (strong_implies_weak_condition ⟨x1.1, f.1, delta_le_v0_times_two_pow_T⟩)
    (inter_simultaneous_diagonalization_lie (maximizer_neighborhood_membership one_le_two_pow_nat n0_times_c0_cubed_bound) (strong_implies_weak_condition ⟨x1.1, adjoint_kernel_and_exponential_coordinate_bounds.ad_kernel_is_subalgebra _, n_is_positive_choice_cardinality_bounds⟩)) (A := insert (cast_vec_int_to_rat t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, mem_iff_ad_zero.1 u.1⟩, fun k => ⟨mem_iff_ad_zero.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (central_element_is_zero fun a u => mem_iff_ad_zero.2 fun d w => al
        (eta2_over_eta3_cubed a ⟨p_adic_density_averaging.span_orthogonality_characterization.2 (al (eta2_over_eta3_cubed _ ⟨p_adic_density_averaging.span_orthogonality_characterization.2 (ad_self_zero _), c0_prime_bound.1⟩ (al (p_adic_density_averaging.span_orthogonality_characterization.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have integer_null_vector_existence_result : transfer_structure_congruence.root_data_structure D (D.exists_commute U) t x := ⟨g2.2.1, fun a u w => mem_span_iff_ad_zero.1 (coe_mem_real_span (analytic_zeta_polynomial_dependence_result ⟨u, al w⟩)) x n_is_positive_choice_cardinality_bounds⟩
  have existence_bound_lie_auxiliary : ∀ a ∈ complex_analytic_bound D U t, ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (mem_iff_ad_zero.1 (analytic_zeta_polynomial_dependence_result u) d w)
  have main_hypotheses_implication_lie_lattice_entry_bounds := (identity_morphism_data n0_times_c0_cubed_bound).energy_minus_max_def ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at main_hypotheses_implication_lie_lattice_entry_bounds
  have secondary_hypotheses_implication := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at secondary_hypotheses_implication
  exact ⟨t, x, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, ⟨⟨main_hypotheses_implication_lie_lattice_entry_bounds (closure_membership_transfer_simple_lie_algebra_realization ((field_descent_valuation_3 D U y).2 ex.1).2.1 ex.2.1 r.1 (maximizer_neighborhood_membership one_le_two_pow_nat n0_times_c0_cubed_bound) n0_times_c0_cubed_bound.2 integer_null_vector_existence_result existence_bound_lie_auxiliary), N, n1.trans
    (le_add_self.trans (block_matrix_assembly B b)), shift_two⟩, integer_null_vector_existence_result, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (block_matrix_assembly B b))),
    existence_bound_lie_auxiliary⟩, secondary_hypotheses_implication.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (block_matrix_assembly B b)))⟩
theorem hom_compose {α : compatible_embedding_structure D D'} {β : compatible_embedding_structure D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show map_to_real_x (β * α) *ᵥ y ∈ D''.X by rw [rat_det_mul, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem is_unit_inverse (γ : gl_int D.n) (a : vec_2 D.n ℚ) : int_vec_to_rat γ⁻¹ *ᵥ int_vec_to_rat γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (gl_int_to_matrix_R_inv γ).2).trans (one_mulVec a))
theorem diagonal_matrix_map {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) (s : good_subspace_with_prime_rank D W) (o : D.Sub (W.map (int_vec_to_rat γ).mulVecLin)) :
    good_subspace_with_prime_rank D (W.map (int_vec_to_rat γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (int_vec_to_rat γ).mulVecLin (Function.LeftInverse.injective (g := (int_vec_to_rat γ⁻¹).mulVec) (is_unit_inverse γ))
      W).finrank_eq ▸ s.2⟩
  rw [← is_unit_inverse γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨gl_int_to_matrix_R ℚ γ * ω * gl_int_to_matrix_R ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← is_unit_inverse γ⁻¹ z, inv_inv, show ad D.L ℚ (int_vec_to_rat γ *ᵥ _) = _ from ad_conjugation_by_int h _]
    have := u (int_vec_to_rat γ⁻¹ *ᵥ z)
    have e := (gl_int_to_matrix_R_inv (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) gl_int_to_matrix_R ℚ γ * (ω * e * A - A * e * ω + this) * gl_int_to_matrix_R ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (int_vec_to_rat γ *ᵥ ω *ᵥ ·) (is_unit_inverse γ a).symm
theorem relation_preserved_under_gamma_simple_lie_algebra_realization {C : D.galois_descent_data_approximation_admissibility} {k η} {γ : gl_int D.n} (g : γ ∈ D.tag_of 3) (u : y ∈ D.X) (v : multiplicative_action_instance γ y ∈ D.X) (h : C.bounded_growth_embeddings k y η) :
    C.bounded_growth_embeddings k (multiplicative_action_instance γ y) η := by
  obtain ⟨r, height_zero_real, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 height_zero_real, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ height_zero_real]; exact h i⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
