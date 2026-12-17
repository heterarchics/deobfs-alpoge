import Proofs.galois_bounded_approximation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

namespace unit_equation_main_theorem

variable {v : AbsoluteValue dual_algebraic_closure_Q ℝ}

theorem norm_sum_le_sup (frame_derivative_formula : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → dual_algebraic_closure_Q) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (frame_derivative_formula _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem finite_place_sum_lt_one (frame_derivative_formula : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → dual_algebraic_closure_Q)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (frame_derivative_formula _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def good_function_structure_probabilistic_independence_bounds (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (f : Polynomial dual_algebraic_closure_Q) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem integral_polynomial_mul (frame_derivative_formula : IsNonarchimedean v) {f g : Polynomial dual_algebraic_closure_Q} (hf : good_function_structure_probabilistic_independence_bounds v f)
    (hg : good_function_structure_probabilistic_independence_bounds v g) : good_function_structure_probabilistic_independence_bounds v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact norm_sum_le_sup frame_derivative_formula _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem integral_polynomial_one : good_function_structure_probabilistic_independence_bounds v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem integral_lagrange_basis_divisor (frame_derivative_formula : IsNonarchimedean v) {x y : dual_algebraic_closure_Q} (hy : v y = 1)
    (hxy : v (x - y) = 1) : good_function_structure_probabilistic_independence_bounds v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (frame_derivative_formula _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem integral_lagrange_interpolation (frame_derivative_formula : IsNonarchimedean v) {s : ℕ} {b : Fin s → dual_algebraic_closure_Q} (hb : distinct_unit_valuations v b)
    (w : Fin s → dual_algebraic_closure_Q) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine finite_place_sum_lt_one frame_derivative_formula _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (good_function_structure_probabilistic_independence_bounds v) (fun _ _ => integral_polynomial_mul frame_derivative_formula) integral_polynomial_one fun j hj => ?_
    exact integral_lagrange_basis_divisor frame_derivative_formula (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (cone_satisfaction n)).trans_lt (hw i)

end unit_equation_main_theorem

open unit_equation_main_theorem in
theorem unit_equation_main_theorem : unit_equation_implication := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨frame_derivative_formula, t, ht, v_eval_ratio_eq⟩ := hab
  have h_last_bound : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : dual_algebraic_closure_Q) < 1 := by
    have h := v_eval_ratio_eq ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (h_last_bound _) (P.lt l) ht
  have hS := hu.fin v frame_derivative_formula (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k).coeff n := by
    intro γ n
    have is_unit_preserved_under_ring_map : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k).map
        (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.upper_range_set_is_closed γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.r_equivariance_under_sl2z γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) is_unit_preserved_under_ring_map
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := integral_lagrange_interpolation frame_derivative_formula hunit _ hw n
    rw [← hc, v_eval_ratio_eq] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [v_eval_ratio_eq]
    exact Real.rpow_le_rpow (h_last_bound _) (P.top l c hc1) ht.le
  have complex_sign_to_zmod2 : v (((P.p l : ℕ) : dual_algebraic_closure_Q) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : dual_algebraic_closure_Q) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine norm_sum_le_sup frame_derivative_formula _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : dual_algebraic_closure_Q) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact complex_sign_to_zmod2

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
