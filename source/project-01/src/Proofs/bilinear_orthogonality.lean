import Proofs.abelian_variety_heights
import Proofs.bounded_degree_submodule_2
set_option autoImplicit false

open Matrix theta_abelian_variety_heights.P.gl_poly_matrix in
theorem theta_abelian_variety_heights.P.opaque_theorem_10 (subgroup_closure_from_finite_rank : theta_abelian_variety_heights.derivation_submodule_filter_derivation_approximation_framework) : theta_abelian_variety_heights.bilinear_orthogonality_extension := by
  intro ι κ T _ _ _ x y L L' e e' p S cast_to_complex cayley_transform_cayley_transform_exponential h
  obtain ⟨U, fd, rk, hU⟩ := box (K := Q) (fun i a => x a i) (fun j a => y a j) (2 * e) (2 * e')
  refine subgroup_closure_from_finite_rank T U {a | p ⬝ᵥ to_function (product_powers e (x a)) (product_powers e' (y a)) = 0} S _ fd rk (fun b => ?_) h
  refine ⟨Set.range fun q : ι × κ => fun a => ∑ w, p w * ((∏ s, ad_equiv_t_scalar_action L (x a) (x b) (w.1 s, q.1)) *
    ∏ s, ad_equiv_t_scalar_action L' (y a) (y b) (w.2 s, q.2)), ?_, fun a => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact eval_2 U p (fun l a => ad_equiv_t_scalar_action L (x a) (x b) (l, q.1)) (fun l a => ad_equiv_t_scalar_action L' (y a) (y b) (l, q.2)) fun w =>
      hU _ (product_of_degree_d_elements e _ fun s => product_upper_set x (L (w.1 s, q.1)) (product_powers 2 (x b))) _
        (product_of_degree_d_elements e' _ fun s => product_upper_set y (L' (w.2 s, q.2)) (product_powers 2 (y b)))
  · obtain ⟨c, c0, hc⟩ := cast_to_complex.add a b
    obtain ⟨c', h_obtained_3, hc'⟩ := cayley_transform_cayley_transform_exponential.add a b
    have e1 : ∀ l i, ad_equiv_t_scalar_action L (x a) (x b) (l, i) = c * x (a - b) i * x (a + b) l := fun l i => by
      rw [hc]
      show c * (x (a + b) l * x (a - b) i) = _
      ring
    have e2 : ∀ l i, ad_equiv_t_scalar_action L' (y a) (y b) (l, i) = c' * y (a - b) i * y (a + b) l := fun l i => by
      rw [hc']
      show c' * (y (a + b) l * y (a - b) i) = _
      ring
    have v : ∀ q : ι × κ, ∑ w, p w * ((∏ s, ad_equiv_t_scalar_action L (x a) (x b) (w.1 s, q.1)) * ∏ s, ad_equiv_t_scalar_action L' (y a) (y b) (w.2 s, q.2)) =
        (c * x (a - b) q.1) ^ e * (c' * y (a - b) q.2) ^ e' * p ⬝ᵥ to_function (product_powers e (x (a + b))) (product_powers e' (y (a + b))) := fun q => by
      simp only [e1, e2]
      exact val p _ _ _ _
    constructor
    · rintro z _ ⟨q, rfl⟩
      exact (v q).trans (mul_eq_zero_of_right _ z)
    · intro z
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (cast_to_complex.ne (a - b))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (cayley_transform_cayley_transform_exponential.ne (a - b))
      exact (mul_eq_zero.1 ((v (i, j)).symm.trans (z _ ⟨(i, j), rfl⟩))).resolve_left
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero c0 hi)) (pow_ne_zero _ (mul_ne_zero h_obtained_3 hj)))
