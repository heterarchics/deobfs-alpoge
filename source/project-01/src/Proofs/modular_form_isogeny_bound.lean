import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.proportional_stability_cover
import Proofs.standard_etale_chart
import Proofs.exponential_object_data
import Proofs.theta_factorization_lattice
import Proofs.cone_homogeneous_expansion

namespace divisibility_constraints_full.H

open NumberField galois_stabilizer_arithmetic axiom_bundle Matrix Complex
open ring_automorphism_lifting.K (V extended_index_type_sieve_bilinear_intersection_axioms symmetric_positive_definite_imaginary relation_data_fast_growing_bounds_algebraic sqrt_eight_lambda_eta scaled_y0 lattice_span sym affine_transform Cone to_int_finsupp ex structure_differentiable_at_zero)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem vanishing_modular_form_modular_forms_cones_isogenies (s : symmetric_positive_definite_imaginary Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : structure_differentiable_at_zero Ω (2 * k : ℕ) F) (h₃ : ∀ l, sqrt_eight_lambda_eta (2 * k : ℕ) (lattice_span l) F = F)
    (h₄ : ∀ a, conjugate_ring_condition m a → F a = 0) : F = 0 :=
  vanishing_class_function s h₀ h₁ h₂ h₃ h₄

theorem cone_properties_of_level_set (s : symmetric_positive_definite_imaginary Ω) : Cone Set.univ (ring_automorphism_lifting.K.discrete_gaussian_lattice 2 Ω) ∧
    vanishing_ideal_cone_geometry.is_orthonormal_triangular Set.univ (fun _ : Unit => ring_automorphism_lifting.K.discrete_gaussian_lattice 2 Ω) ∧ minimal_prime_property Set.univ (ring_automorphism_lifting.K.discrete_gaussian_lattice 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, analytic_on_univ_modular_forms_cones_isogenies s, fun u _ => nonvanishing_modular_forms_cones_isogenies s u, (compact_fundamental_domain_modular_forms_cones_isogenies s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (proportional_iff_lattice_translate s).2 m.2⟩⟩,
    fun u _ t c => s.level2_theta_derivative_injective⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (proportional_iff_lattice_translate s).1 (h ())
    filter_upwards [(continuous_sub_right (affine_transform Ω (lattice_span l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (proportional_iff_lattice_translate s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.vector_x_one_ne_zero even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.lift_equiv_from_images
  have f := fun a' => homogeneous_poly_class_function s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.prime_ideal_dim_bound (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => structure_differentiable_at_zero.mul_T_ne_zero s (homogeneous_poly_class_function s m).1
    (homogeneous_poly_class_function s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := proportional_to s y
  have := symmetric_positive_definite_imaginary.eval_smul_homogeneous_height_chain_conjectures m c (to_int_finsupp 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem existence_of_isogeny_map (s : symmetric_positive_definite_imaginary Ω) (s' : symmetric_positive_definite_imaginary Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), to_int_finsupp 2 Ω a = x • to_int_finsupp 2 Ω' a')
    (h₀ : ∃ x : ℂ, to_int_finsupp 2 Ω 0 = x • to_int_finsupp 2 Ω' 0) :
    ∃ T u, lattice_structure 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, to_int_finsupp 2 Ω a = x • to_int_finsupp 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := s'.lift_equiv_from_images
  have v : ∀ a a', (∃ x : ℂ, to_int_finsupp 2 Ω a = x • to_int_finsupp 2 Ω' a') ↔
      ∃ x : ℂ, ring_automorphism_lifting.K.discrete_gaussian_lattice 2 Ω (P a) = x • ring_automorphism_lifting.K.discrete_gaussian_lattice 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := proportional_to s a
    obtain ⟨c', p', q'⟩ := proportional_to s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := theta_ratio_is_continuous_linear s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, to_int_finsupp 2 Ω a = x • to_int_finsupp 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.vector_x_one_ne_zero even_two two_ne_zero
  have n' := s'.vector_x_one_ne_zero even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (lattice_span l) = lattice_span l' := fun l => by
    have := s.gaussian_even_power_shift even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.theta_level2_proportional_lattice this
  have embed_real_vector : ∀ {W : Matrix ν ν ℂ}, symmetric_positive_definite_imaginary W → ∀ b, Continuous (to_int_finsupp 2 W · b) := fun w b =>
    (w.c_prime_is_valid.sqrt_eight_lambda_eta w _).continuous_2.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((embed_real_vector s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((embed_real_vector s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry]; ring)
    (fun _ _ _ => by simp only [map_smul, ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry]; ring)
    (fun _ _ _ => by simp only [map_smul, ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + lattice_span l) = exp (Real.pi * I * 4 * β a (lattice_span l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.gaussian_even_power_shift even_two a l
    rw [hx, hx a, map_add, e, s'.gaussian_even_power_shift even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.exp_complex_nonzero _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (lattice_span l) (lattice_span l') = 0 := fun l l' => by
    have := bilinear_form_symmetry_modular_forms_cones_isogenies c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (lattice_span l'), ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (T (lattice_span l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (ring_automorphism_lifting.K.linear_form_vanishes_on_embedding (N := β.flip b) fun l =>
      LinearMap.congr_fun (ring_automorphism_lifting.K.linear_form_vanishes_on_embedding (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem uniform_boundedness_result : ∃ Φ, computable_monotone_unbounded_modular_forms_cones_isogenies Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → symmetric_positive_definite_imaginary Ω → symmetric_positive_definite_imaginary Ω' →
    (∀ b : extended_index_type_sieve_bilinear_intersection_axioms ν m, ∃ x : ℂ, to_int_finsupp 2 Ω (scaled_y0 b) = x • to_int_finsupp 2 Ω' (scaled_y0 b)) →
      ∃ T u, lattice_structure 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := shifted_n
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.vector_x_one_ne_zero even_two two_ne_zero
  have k' : ∀ a, conjugate_ring_condition m a → ∃ x : ℂ, to_int_finsupp 2 Ω a = x • to_int_finsupp 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.subgroup_map (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.up (0 : extended_index_type_sieve_bilinear_intersection_axioms ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = scaled_y0 r + lattice_span l' := by
      rw [ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.eq_scaled_up, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.isogeny_addition_formula,
        ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.embed_int_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.gaussian_even_power_shift even_two, s'.gaussian_even_power_shift even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.lift_equiv_from_images
  obtain ⟨T, u, r, t⟩ := existence_of_isogeny_map s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : extended_index_type_sieve_bilinear_intersection_axioms ν 2 × extended_index_type_sieve_bilinear_intersection_axioms ν 2 =>
      MvPolynomial.C (to_int_finsupp 2 Ω a p.1) * .X p.2 - .C (to_int_finsupp 2 Ω a p.2) * .X p.1) (by simp; omega)
      (cone_properties_of_level_set s').1 (fun k r P a b => ((cone_properties_of_level_set s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (scalar_multiple_iff_proportional (x := to_int_finsupp 2 Ω a) (nonvanishing_modular_forms_cones_isogenies s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := proportional_to s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (vanishing_modular_form_modular_forms_cones_isogenies s m0 d (homogeneous_poly_class_function s m).1 (homogeneous_poly_class_function s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.gaussian_power_formula, smul_smul, symmetric_positive_definite_imaginary.eval_smul_homogeneous_height_chain_conjectures m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (to_int_finsupp 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • lattice_span l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • lattice_span l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.theta_level2_proportional_lattice (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end divisibility_constraints_full.H
