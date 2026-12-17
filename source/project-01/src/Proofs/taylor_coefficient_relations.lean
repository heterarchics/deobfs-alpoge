import Proofs.empty_module_29
import Proofs.theta_quadratic_scaling
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.antisymmetric_bilinear_lattice
import Proofs.eigenvalue_quotient_action

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : pair_of_rational_vectors n → k} {a a' b b' : pair_of_rational_vectors n}
open vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice

theorem taylor_coefficient_factorization (E : ℚ → k) {β : pair_of_rational_vectors n} (h : 4 • β ∈ growth_condition_transcendence_degree_bounds_6 n) : ∃ (i : extended_index_type_sieve_bilinear_intersection_axioms n 4) (t : ℚ),
    ∀ θ, theta_function_axiomatization 2 E θ → ∀ A, T E θ A β = E t * T E θ A (project_to_tail i) := by
  obtain ⟨z, hz⟩ := membership_via_pair_embedding.1 h
  obtain ⟨i, hl, -⟩ := exists_b_mod_submodule four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = project_to_tail i + l := ⟨β - project_to_tail i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + cross_term_matrix (project_to_tail i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.affine_transform _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [bilinear_form_equals_definition, map_add, LinearMap.add_apply, bilinear_form_antisymmetric_antisymmetric_bilinear_lattice l A]
  congr 2
  ring

theorem double_beta_in_set_implies_quadruple {β : pair_of_rational_vectors n} (h : 2 • β ∈ growth_condition_transcendence_degree_bounds_6 n) : 4 • β ∈ growth_condition_transcendence_degree_bounds_6 n := sos_in_witt_class h

theorem taylor_scalar_proportionality (h : theta_function_axiomatization 2 E θ) (h' : theta_function_axiomatization 2 E θ') {c : k} (p : theta_term_vanishing_ideal_cone_geometry 4 E θ a = c • theta_term_vanishing_ideal_cone_geometry 4 E θ' a')
    {β : pair_of_rational_vectors n} (m : 4 • β ∈ growth_condition_transcendence_degree_bounds_6 n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := taylor_coefficient_factorization E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (project_to_tail i) = c * T E θ' (4 • a') (project_to_tail i) from congrFun p i]
  ring

theorem denominator_set_closure (d : dyadic_divisibility a) (d' : dyadic_divisibility b) : dyadic_divisibility (a + b) ∧ dyadic_divisibility (a - b) ∧ dyadic_divisibility (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ growth_condition_transcendence_degree_bounds_6 n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ growth_condition_transcendence_degree_bounds_6 n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem nonzero_taylor_coefficient_exists (h : theta_function_axiomatization 2 E θ) (s : multiplicative_submultiplicative θ) (d : dyadic_divisibility a) : ∃ i, theta_term_vanishing_ideal_cone_geometry 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (denominator_set_closure d d).2.2
  obtain ⟨i, t, e⟩ := taylor_coefficient_factorization E (double_beta_in_set_implies_quadruple b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (e_ne_zero_x h _) b₂))⟩

theorem taylor_product_expansion (E : ℚ → k) (β : Fin 4 → pair_of_rational_vectors n) (h₁ : ∀ j, 4 • β j ∈ growth_condition_transcendence_degree_bounds_6 n) (h₂ : 2 • ∑ j, β j ∈ growth_condition_transcendence_degree_bounds_6 n) :
    ∃ (κ : extended_index_type_sieve_bilinear_intersection_axioms n 2 → k) (ι : extended_index_type_sieve_bilinear_intersection_axioms n 2 → Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms n 4), ∀ θ, quadratic_fourier_condition E θ → ∀ (A : Fin 4 → pair_of_rational_vectors n) (B : pair_of_rational_vectors n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (project_to_tail (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : extended_index_type_sieve_bilinear_intersection_axioms n 2) j => taylor_coefficient_factorization E (β := β j - δ + project_to_tail b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (double_beta_in_set_implies_quadruple (smul_representative_mem two_ne_zero b)))
  refine ⟨fun b => E (-cross_term_matrix (project_to_tail b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.left_mult_conjugation
  have s1 : ∀ (A : Fin 4 → pair_of_rational_vectors n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.differentiable_division_holds fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phi_preserves_sum_condition := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at phi_preserves_sum_condition
  simp only [← add_assoc, add_sub_assoc'] at phi_preserves_sum_condition ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← phi_preserves_sum_condition]
  have bounded_rational_projection_from_linear_map : ∑ j, cross_term_matrix (β j) (A j) + cross_term_matrix (project_to_tail b) (-(2 • (B + δ))) =
      -cross_term_matrix (project_to_tail b) (2 • δ) + ∑ j, cross_term_matrix (β j - δ + project_to_tail b) (A j - B) := by
    simp only [bilinear_form_equals_definition, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [e_product_to_sum_antisymmetric_bilinear_lattice h, e_product_to_sum_antisymmetric_bilinear_lattice h, ← mul_assoc, ← h.add, bounded_rational_projection_from_linear_map, h.add]
  ring

variable (h : quadratic_fourier_condition E θ) (h' : quadratic_fourier_condition E θ') (t : (2 : k) ≠ 0) (s : multiplicative_submultiplicative θ) (s' : multiplicative_submultiplicative θ') (o : homogeneous_prime_annihilator E θ θ' 0 0)
include h h'

theorem homogeneous_prime_annihilator.int_neg_primrec (p : homogeneous_prime_annihilator E θ θ' a a') : homogeneous_prime_annihilator E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (project_to_tail i) = c * T E θ' (4 • -a') (project_to_tail i)
  rw [smul_neg, smul_neg, ← neg_neg (project_to_tail i), T_neg_symmetry h.left_mult_conjugation, T_neg_symmetry h'.left_mult_conjugation]
  exact taylor_scalar_proportionality h.left_mult_conjugation h'.left_mult_conjugation p (smul_neg 4 (project_to_tail i) ▸ neg_mem (smul_representative_mem four_ne_zero i))

theorem homogeneous_prime_annihilator.affine_transform (p : homogeneous_prime_annihilator E θ θ' a a') (l : b - a ∈ growth_condition_transcendence_degree_bounds_6 n) (l' : b' - a' ∈ growth_condition_transcendence_degree_bounds_6 n) : homogeneous_prime_annihilator E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := quadratic_form_scaling_identity_algebraic_lattice_fourier_analysis h.left_mult_conjugation a l
  have e' := quadratic_form_scaling_identity_algebraic_lattice_fourier_analysis h'.left_mult_conjugation a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (e_ne_zero_x h.left_mult_conjugation _) c₀) (inv_ne_zero (e_ne_zero_x h.left_mult_conjugation _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (e_ne_zero_x h.left_mult_conjugation _) _).symm⟩

include t s s' o

theorem homogeneous_prime_annihilator.add (d : dyadic_divisibility a) (d' : dyadic_divisibility b) (p : homogeneous_prime_annihilator E θ θ' a a') (q : homogeneous_prime_annihilator E θ θ' b b') :
    homogeneous_prime_annihilator E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.int_neg_primrec h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.int_neg_primrec h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := nonzero_taylor_coefficient_exists h.left_mult_conjugation s (denominator_set_closure d d').2.1
  obtain ⟨i₀, hi⟩ := nonzero_taylor_coefficient_exists h.left_mult_conjugation s (denominator_set_closure d d').1
  have m := fun i : extended_index_type_sieve_bilinear_intersection_axioms n 4 => smul_representative_mem four_ne_zero i
  have key : ∀ i, theta_term_vanishing_ideal_cone_geometry 4 E θ (a + b) i * (c₀ ^ 2 * theta_term_vanishing_ideal_cone_geometry 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * theta_term_vanishing_ideal_cone_geometry 4 E θ' (a' - b') j * theta_term_vanishing_ideal_cone_geometry 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have h_scaled_pair_in_alt : 4 • -(project_to_tail i + project_to_tail j) ∈ growth_condition_transcendence_degree_bounds_6 n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(project_to_tail i + project_to_tail j)) ⟨2, h_scaled_pair_in_alt⟩
    rw [zero_add] at x₂
    have my : 4 • (-(project_to_tail i + project_to_tail j) + y) ∈ growth_condition_transcendence_degree_bounds_6 n := smul_add 4 _ y ▸ add_mem h_scaled_pair_in_alt (double_beta_in_set_implies_quadruple y₁)
    obtain ⟨κ, ι, H⟩ := taylor_product_expansion E ![project_to_tail i, project_to_tail j, -(project_to_tail i + project_to_tail j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, double_beta_in_set_implies_quadruple x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, quadratic_fourier_condition E θ → ∀ a b : pair_of_rational_vectors n, 2 ^ Fintype.card n * (theta_term_vanishing_ideal_cone_geometry 4 E θ (a + b) i *
        theta_term_vanishing_ideal_cone_geometry 4 E θ (a - b) j * T E θ (4 • 0) (-(project_to_tail i + project_to_tail j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (theta_term_vanishing_ideal_cone_geometry 4 E θ b (ι l 0) * theta_term_vanishing_ideal_cone_geometry 4 E θ (-b) (ι l 1) * theta_term_vanishing_ideal_cone_geometry 4 E θ (-a) (ι l 2) *
          theta_term_vanishing_ideal_cone_geometry 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : pair_of_rational_vectors n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := taylor_scalar_proportionality h.left_mult_conjugation h'.left_mult_conjugation p₀ my
    have z₂ := taylor_scalar_proportionality h.left_mult_conjugation h'.left_mult_conjugation p₀ (double_beta_in_set_implies_quadruple x₁)
    have w₁ : T E θ' (4 • 0) (-(project_to_tail i + project_to_tail j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, T_zero_left h.left_mult_conjugation]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, T_zero_left h.left_mult_conjugation]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * theta_term_vanishing_ideal_cone_geometry 4 E θ' (a' - b') j / (c₀ ^ 2 * theta_term_vanishing_ideal_cone_geometry 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end lattice_reindexing_linear_maps.K

end
