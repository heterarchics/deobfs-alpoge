import Proofs.theta_abelian_heights
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.weighted_homogeneous_det_transform_bounded
open ring_automorphism_lifting.K
open Matrix hiding vec
theorem four_element_fin_vector (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem int_neg_primrec {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : symmetric_positive_definite_imaginary W) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4) :
    ∃ (b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4) (t : ℚ), ∀ a, to_int_finsupp 4 W (-a) b = ex t * to_int_finsupp 4 W a b' := by
  choose y z c using four_element_fin_vector
  let b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -scaled_y0 b = scaled_y0 b' + lattice_span l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (lattice_span l) (scaled_y0 b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (vanishing_ideal_cone_geometry.project_to_tail b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (vanishing_ideal_cone_geometry.project_to_tail b').1, by simp [sym, lattice_span, scaled_y0, vanishing_ideal_cone_geometry.project_to_tail, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (gaussian_shift_composition 1 (scaled_y0 b') (lattice_span l) (ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic W)) (((4 : ℕ) : ℝ) • a)
  rw [s.gaussian_shift_on_base, ← q, ht] at k
  have e1 : to_int_finsupp 4 W (-a) b = sqrt_eight_lambda_eta 1 (-scaled_y0 b) (ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (scaled_y0 b) (-(((4 : ℕ) : ℝ) • a)) = sym (-scaled_y0 b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold to_int_finsupp sqrt_eight_lambda_eta
    rw [smul_neg, this, ← gaussian_even_symmetry, neg_add, neg_neg]
  refine mul_left_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, complex_exp_integer_pi]
  refine k.symm.trans ?_
  simp only [to_int_finsupp, sqrt_eight_lambda_eta, Pi.smul_apply, smul_eq_mul]
  ring
theorem index_type_constructor : holds_for_all_fields fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, sieve_parameter_conditions (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ ex_mem_degree_sum T _ x τ ρ P
  choose σ t ht using weighted_homogeneous_det_transform_bounded.int_neg_primrec ex_mem_degree_sum.sg
  let J : Matrix (extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4) (extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have left_kernel_of_one_minus_eps : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, to_int_finsupp 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), to_int_finsupp 4 W v = s • (e ∘ x a) → ∀ b, to_int_finsupp 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, left_kernel_of_one_minus_eps, map_mul, ex_mem_degree_sum.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, ratio_le_sum_cross⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v ratio_le_sum_cross.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← ratio_le_sum_cross]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, index_three⟩ := Function.ne_iff.1 (ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) (by norm_num) (-v))
    have box_power : s' * e (x (-a) b) ≠ 0 := fun z => index_three ((congrFun k' b).trans z)
    have box_scalar_multiple : (J *ᵥ x a) b ≠ 0 := fun z => box_power (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => box_power (by rw [z, map_zero, mul_zero])) box_scalar_multiple, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 box_scalar_multiple)]
  · have m : v + v ∈ group_action_lifting.T.fiber_structure h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, ratio_le_sum_cross, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, lattice_span l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [lattice_span]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [lattice_span]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [lattice_span]⟩) m
    have w := ex_mem_degree_sum.sg.gaussian_even_power_shift (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, complex_exp_at_zero_equals_one, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end theta_abelian_variety_heights.P.weighted_homogeneous_det_transform_bounded
