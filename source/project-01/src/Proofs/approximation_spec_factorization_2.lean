import Proofs.torsion_fixed_by_psi
import Proofs.lifted_homomorphism_factorization

namespace galois_stabilizer_arithmetic.approximation_spec_factorization

open CategoryTheory AlgebraicGeometry MonObj Filter padic_norm_roots_of_unity Algebra.TensorProduct
open scoped TensorProduct
variable {M : field_structure_def} [NumberField M] {A : proper_integral_group_object_galois_stabilizer_arithmetic M} (C : refined_local_solution_data A.X.hom) {C₀ : refined_local_solution_data A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = card_product_bound_T ε ≫ C₀.ι) {o : C₀.R →ₐ[M] algebraic_closure_Q_galois_stabilizer_arithmetic} (h1 : homogeneous_eval_membership_relation C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic (ε a))
include hε h2

theorem diagram_data_existence : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, eventually_all_primes fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', homogeneous_eval_membership_relation C P w → homogeneous_eval_membership_relation C P' w' → approx_pair_approximation_spec_factorization C.x e r w w' → ∃ u, homogeneous_eval_membership_relation C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := product_map_division_property C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((tensor_approx_bound C.x C.gen f).holds_for_and (eventually_all_primes.all fun l => tensor_approx_bound C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r poly_f r1 P P' w w' nat_index_eq pair_two_eq_add pair_three_eq_mul => ?_⟩
  have h5 := (h.1 r poly_f _ _ _ _ (pair_three_eq_mul.Le_refl poly_f) pair_three_eq_mul.symm).2.1
  obtain ⟨u, reduction_coordinate_height_dichotomy, h7⟩ := h4 P P' w w' nat_index_eq pair_two_eq_add fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, reduction_coordinate_height_dichotomy, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r poly_f _ _ _ _ (pair_three_eq_mul.Le_refl poly_f) pair_three_eq_mul.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem quotient_approximation_transfer : eventually_all_primes fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', homogeneous_eval_membership_relation C P w → homogeneous_eval_membership_relation C P' w' →
    approx_pair_approximation_spec_factorization C.x e r w w' → ∃ u, homogeneous_eval_membership_relation C₀ (P / P') u ∧ approx_pair_approximation_spec_factorization C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := diagram_data_existence C hε h2
  refine (h3.holds_for_and ((eventually_all_primes.all fun l => tensor_approx_bound C.x C.gen (H l)).holds_for_and
    (eventually_all_primes.all fun l => integral_element_norm_le_one_approximation_spec_factorization (ε (C₀.x l))))).mono fun p _ e h r poly_f r1 P P' w w' nat_index_eq pair_two_eq_add pair_three_eq_mul => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r poly_f r1 P P' w w' nat_index_eq pair_two_eq_add pair_three_eq_mul
  obtain ⟨u', reduction_coordinate_height_dichotomy, h7⟩ := h.1 r poly_f r1 P P w w nat_index_eq nat_index_eq (pair_three_eq_mul.Le_refl poly_f)
  obtain rfl := h1.unique_2 (div_self' P ▸ reduction_coordinate_height_dichotomy)
  have z_sub_x_ne_zero : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have pair_four_eq_neg := (h.2.1 l r poly_f _ _ _ _ (pair_three_eq_mul.Le_refl poly_f) pair_three_eq_mul.symm).2.1
    have pair_five_eq_inv : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [norm_eq_of_norm_sub_lt (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, pair_five_eq_inv,
      _root_.mul_one] at pair_four_eq_neg
  have h_sub_ne_zero : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using norm_add_le_of_le_padic_norm_bounds_and_embeddings ((z_sub_x_ne_zero l).trans r1.le) (h_sub_ne_zero l), h_sub_ne_zero, z_sub_x_ne_zero⟩

omit C in
theorem quadratic_error_bound_approximation_spec_factorization : eventually_all_primes fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, homogeneous_eval_membership_relation C₀ P w →
    homogeneous_eval_membership_relation C₀ P' w' → homogeneous_eval_membership_relation C₀ (P / P') u → approx_pair_approximation_spec_factorization C₀.x e r w o → approx_pair_approximation_spec_factorization C₀.x e r w' o →
    approx_pair_approximation_spec_factorization C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := diagram_data_existence C₀ hε h2
  refine (h3.holds_for_and (eventually_all_primes.all fun l => tensor_approx_bound C₀.x C₀.gen (H l))).mono
    fun p _ e h r poly_f r1 P P' w w' u nat_index_eq pair_two_eq_add pair_three_eq_mul pair_four_eq_neg pair_five_eq_inv bounded_isotropic_set_cardinality l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r poly_f r1 P P' w w' nat_index_eq pair_two_eq_add (pair_four_eq_neg.trans pair_five_eq_inv.symm)
  obtain ⟨_, box_power, box_scalar_multiple⟩ := h.1 r poly_f r1 P 1 w o nat_index_eq h1 pair_four_eq_neg
  obtain ⟨_, c1, c2⟩ := h.1 r poly_f r1 P' 1 w' o pair_two_eq_add h1 pair_five_eq_inv
  obtain ⟨_, d1, d2⟩ := h.1 r poly_f r1 P' P' w' w' pair_two_eq_add pair_two_eq_add (pair_five_eq_inv.Le_refl poly_f)
  obtain rfl := pair_three_eq_mul.unique_2 a1
  obtain rfl := nat_index_eq.unique_2 (div_one P ▸ box_power)
  obtain rfl := pair_two_eq_add.unique_2 (div_one P' ▸ c1)
  obtain rfl := h1.unique_2 (div_self' P' ▸ d1)
  have s1 := (h.2 l r poly_f _ _ _ _ pair_four_eq_neg pair_five_eq_inv).2.2
  have s2 := (h.2 l r poly_f _ _ _ _ pair_five_eq_inv pair_five_eq_inv).2.2
  convert norm_sub_le_of_le_padic_norm_bounds_and_embeddings (norm_add_le_of_le_padic_norm_bounds_and_embeddings (norm_sub_le_of_le_padic_norm_bounds_and_embeddings (norm_sub_le_of_le_padic_norm_bounds_and_embeddings s1 s2) (mul_le' (bounded_isotropic_set_cardinality.sub l) (a2 l).1))
    (mul_le' (pair_four_eq_neg.sub l) (box_scalar_multiple l).1)) (mul_le' (pair_five_eq_inv.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (box_scalar_multiple l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem coprime_power_triviality : eventually_all_primes fun p _ e => ∀ Q u, homogeneous_eval_membership_relation C₀ Q u → ∀ r < 1, approx_pair_approximation_spec_factorization C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((quotient_approximation_transfer C₀ hε h1 h2).holds_for_and (quadratic_error_bound_approximation_spec_factorization hε h1 h2)).mono
    fun p hp e h Q u nat_index_eq r₀ r1 pair_two_eq_add N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have poly_f : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (pair_two_eq_add.sub l).trans_lt r1
  have pair_three_eq_mul : approx_pair_approximation_spec_factorization C₀.x e r u o := ⟨pair_two_eq_add.left, pair_two_eq_add.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, homogeneous_eval_membership_relation C₀ (Q⁻¹ ^ n) v ∧ approx_pair_approximation_spec_factorization C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, pair_three_eq_mul.symm.Le_refl poly_f, fun l => by simpa using mul_nonneg poly_f poly_f⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', box_power, box_scalar_multiple⟩ := h.1 r poly_f r2 _ _ _ _ a1 nat_index_eq (a2.trans pair_three_eq_mul.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], box_scalar_multiple, fun l => ?_⟩
      convert norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.2 r poly_f r2 _ _ _ _ _ a1 nat_index_eq box_power a2 pair_three_eq_mul box_scalar_multiple l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.unique_2 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (norm_nat_lt_one_iff_dvd.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg poly_f poly_f)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact nat_index_eq.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ pair_three_eq_mul.sub l)))

omit C hε h1 h2 in
theorem uniform_torsion_fixed_property_approximation_spec_factorization : uniform_torsion_fixed_property_galois_stabilizer_arithmetic_2 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := exists_nonempty_level A.X.hom
  obtain ⟨j₀, ε, hε⟩ := exists_factorization_through_cover C hC
  obtain ⟨o, h1, h2⟩ := rep_one_eventually hε
  obtain ⟨m, hm⟩ := ((bounded_lifted_homomorphisms_on_cover C hC).holds_for_and ((eventually_all_primes.all fun j => quotient_approximation_transfer (C j) hε h1 h2).holds_for_and
    (coprime_power_triviality hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := nat_index_eq P
  obtain ⟨w', box_power, box_scalar_multiple⟩ := a1.H_det_one ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [box_scalar_multiple] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := pair_two_eq_add j _ (norm_nonneg _) c2 _ _ _ _ box_power a1
    ⟨fun l => by simpa using norm_add_le_of_le_padic_norm_bounds_and_embeddings (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (over_category_morphism_construction.relation_iff_composition_eq ⟨ψ, hψ⟩).2 (div_eq_one.1 (pair_three_eq_mul _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end galois_stabilizer_arithmetic.approximation_spec_factorization
