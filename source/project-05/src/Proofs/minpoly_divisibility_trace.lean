module
public import Proofs.primitive_element_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial IntermediateField
namespace minpoly_divisibility_and_trace_expansion

variable {s : ℕ}

theorem zero_bounded_growth_and_height_estimates (X b : ℕ) : bounded_growth_embeddings X b (0 : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem valuation_bound_of_one {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : bounded_growth_embeddings X b (1 : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem sum_range_2 (hH : height_axiom_system_algebraic_height_and_house_bound) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → integral_closure_of_poly_in_alg_closure s)
    (hf : ∀ i < n, bounded_growth_embeddings X h (f i)) : bounded_growth_embeddings X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using zero_bounded_growth_and_height_estimates X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem pow_polynomial_evaluation_and_degree_bounds (hH : height_axiom_system_algebraic_height_and_house_bound) {X b : ℕ} (hX : 2 ≤ X) {y : integral_closure_of_poly_in_alg_closure s} (hy : bounded_growth_embeddings X b y) (k : ℕ) :
    bounded_growth_embeddings X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using valuation_bound_of_one (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem minpoly_div_coeff_divisibility (hH : height_axiom_system_algebraic_height_and_house_bound) {X a b : ℕ} (hX : 2 ≤ X) {Θ : integral_closure_of_poly_in_alg_closure s}
    (hΘ : bounded_growth_embeddings X b Θ) (hw : ∀ k, choice_admissibility X a ((minpoly (mv_poly_over_int s) Θ).coeff k)) (i : ℕ) :
    bounded_growth_embeddings X ((minpoly (mv_poly_over_int s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (mv_poly_over_int s) Θ).coeff i) := by
  have hint : IsIntegral (mv_poly_over_int s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (mv_poly_over_int s) Θ).natDegree ≤ i + k →
      bounded_growth_embeddings X (k * (a + b + 1)) ((minpolyDiv (mv_poly_over_int s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact zero_bounded_growth_and_height_estimates X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem minpoly_div_map_injective {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem power_basis_trace_expansion {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev root_element (Θ : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s := (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)

theorem minpoly_div_coeff_coeq (Θ : integral_closure_of_poly_in_alg_closure s) (i : ℕ) :
    (((minpolyDiv (mv_poly_over_int s) Θ).coeff i : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      (((minpolyDiv (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ))).coeff i : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯) :
        algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (minpoly_div_map_injective (integral_closure_of_poly_in_alg_closure s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (minpoly_div_map_injective ((fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (mv_poly_over_int s) (root_element Θ) = minpolyDiv (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem minpoly_derivative_aeval_coeq (Θ : integral_closure_of_poly_in_alg_closure s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mv_poly_over_int s) Θ)) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      ((Polynomial.aeval (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ))
        (Polynomial.derivative (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ)))) :
          (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
  have e1 := Polynomial.aeval_algHom_apply (integral_closure_of_poly_in_alg_closure s).val Θ (Polynomial.derivative (minpoly (mv_poly_over_int s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯).val (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ))
    (Polynomial.derivative (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (mv_poly_over_int s) Θ = minpoly (mv_poly_over_int s) (root_element Θ) :=
    (minpoly.algHom_eq (integral_closure_of_poly_in_alg_closure s).val Subtype.val_injective Θ).symm
  have double_poly_map : minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ)) = minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ) :=
    (minpoly.algHom_eq ((fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, double_poly_map, minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem trace_derivative_power_basis_identity {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (power_basis_trace_expansion pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem lifted_element_is_integral (Θ : integral_closure_of_poly_in_alg_closure s) : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ) :=
  (Θ.2 : IsIntegral (mv_poly_over_int s) (root_element Θ)).tower_top

theorem minpoly_degree_preserved_minpoly_divisibility_and_trace_expansion (Θ : integral_closure_of_poly_in_alg_closure s) :
    (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ)).natDegree = (minpoly (mv_poly_over_int s) Θ).natDegree := by
  have int : IsIntegral (mv_poly_over_int s) (root_element Θ) := Θ.2
  have m : minpoly (mv_poly_over_int s) Θ = minpoly (mv_poly_over_int s) (root_element Θ) :=
    (minpoly.algHom_eq (integral_closure_of_poly_in_alg_closure s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) int, (minpoly.monic int).natDegree_map]

theorem adjoin_submodule_closure {Θ x y : integral_closure_of_poly_in_alg_closure s} (hx : (x : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯)
    (hy : (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (mv_poly_over_int s) Θ).coeff i * y : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ := by
  have hb : (((minpolyDiv (mv_poly_over_int s) Θ).coeff i : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ := by
    rw [minpoly_div_coeff_coeq]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem trace_expansion_in_adjoin {Θ x y : integral_closure_of_poly_in_alg_closure s} (hx : (x : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯)
    (hy : (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯) {P : ℕ → mv_poly_over_int s}
    (hP : ∀ i, algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (P i) =
      Algebra.trace (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ ⟨_, adjoin_submodule_closure hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (mv_poly_over_int s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) Θ).natDegree, poly_to_integral_closure_map (P i) * Θ ^ i := by
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ := adjoin.finiteDimensional (lifted_element_is_integral Θ)
  have h := trace_derivative_power_basis_identity (adjoin.powerBasis (lifted_element_is_integral Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (adjoin.powerBasis (lifted_element_is_integral Θ)).gen).coeff i * ⟨y, hy⟩ :
      (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯) = ⟨_, adjoin_submodule_closure hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s => (x : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * t * y) (minpoly_div_coeff_coeq Θ i).symm)
  have dim : (adjoin.powerBasis (lifted_element_is_integral Θ)).dim = (minpoly (mv_poly_over_int s) Θ).natDegree :=
    minpoly_degree_preserved_minpoly_divisibility_and_trace_expansion Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s => t * y * x) (minpoly_derivative_aeval_coeq Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (integral_closure_of_poly_in_alg_closure s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : choice_admissibility X a P) (hab : a ≤ b) :
    choice_admissibility X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def aux_poly_b (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def aux_double_poly_b (b : ℕ) : ℕ := 2 * (b * (aux_poly_b b + b * b + b) + b)

def aux_total_bound_b (b : ℕ) : ℕ := (b + 1) * (b + aux_poly_b b + aux_double_poly_b b + b)

theorem growth_bound_from_aux (hH : height_axiom_system_algebraic_height_and_house_bound) (hC : height_coefficient_bound_algebraic_height_bounds_5) (hM : number_field_height_bounds_algebraic_height_bounds_5) {G : ℕ → ℕ}
    (hG : ∀ b, aux_total_bound_b b ≤ G b) : separable_discriminant_bound G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ := adjoin.finiteDimensional (lifted_element_is_integral Θ)
  have rank : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ ≤ b := by
    rw [adjoin.finrank (lifted_element_is_integral Θ), minpoly_degree_preserved_minpoly_divisibility_and_trace_expansion]
    exact hn
  have mono : ∀ {a c : ℕ} {y : integral_closure_of_poly_in_alg_closure s}, bounded_growth_embeddings X a y → a ≤ c → bounded_growth_embeddings X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s}, bounded_growth_embeddings X a y → bounded_growth_embeddings X c y' → bounded_growth_embeddings X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, bounded_growth_embeddings X (aux_poly_b b) ((minpolyDiv (mv_poly_over_int s) Θ).coeff i) := fun i => by
    refine mono (minpoly_div_coeff_divisibility hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ)) hX rank hΘ).1.2 i) ?_
    rw [aux_poly_b]
    gcongr
  have deriv : bounded_growth_embeddings X (aux_poly_b b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (mv_poly_over_int s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact sum_range_2 hH hX b _ fun i hi =>
      mul (quot i) (mono (pow_polynomial_evaluation_and_degree_bounds hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mv_poly_over_int s) Θ)) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈
      (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ := by
    rw [minpoly_derivative_aeval_coeq]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (mv_poly_over_int s) Θ)) ≠ 0 := fun h0 => by
    have h := minpoly_derivative_aeval_coeq Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (root_element Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, h_nonneg_6, derivation_w, h_sym_replace⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : integral_closure_of_poly_in_alg_closure s) (h : ℕ), (x : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮root_element Θ⟯ → bounded_growth_embeddings X h x →
      ∃ e : Polynomial (mv_poly_over_int s), poly_of_mv_poly_bounded_algebraic_height_bounds_5 X ((b + 1) * (h + aux_poly_b b + aux_double_poly_b b + b)) e ∧
        poly_to_integral_closure_map ν * x = Polynomial.aeval Θ e := fun x h hx sum_x_coords => by
    choose P hP subtype_s_mem_T using fun i =>
      (hM X _ b s _ _ (adjoin_submodule_closure hx hy' i) hX rank (mul (mul sum_x_coords (quot i)) h_sym_replace)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (mv_poly_over_int s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + aux_poly_b b + aux_double_poly_b b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 hX (hC X _ s (P k) hX (subtype_s_mem_T k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]⟩
    · rw [hν, trace_expansion_in_adjoin hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, h_nonneg_6 ne, bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 hX (hC X _ s ν hX derivation_w).2.2 (le_trans ?_ (hG b)), ?_, fun y hy cross_term_matrix => ?_⟩
  · change aux_double_poly_b b + s * aux_double_poly_b b ≤ _
    rw [aux_total_bound_b, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' h_sym_replace
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-poly_to_integral_closure_map ν) * hν
  · obtain ⟨e, pointwise_eq_of_set_family, he⟩ := expand y b hy cross_term_matrix
    exact ⟨e, ⟨pointwise_eq_of_set_family.1.trans (hG b), fun k => bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 hX (pointwise_eq_of_set_family.2 k) (hG b)⟩, he⟩

end minpoly_divisibility_and_trace_expansion

theorem main_result_52 : auxiliary_chain_implies_main := fun hH _ hC hM =>
  ⟨minpoly_divisibility_and_trace_expansion.aux_total_bound_b, fun _ _ hG => minpoly_divisibility_and_trace_expansion.growth_bound_from_aux hH hC hM hG⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
