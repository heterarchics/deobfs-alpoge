import Proofs.valuation_transcendence_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem one_le_two_pow_nat (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem bounded_by_m.add {x y : ℝ} {a : ℕ} (h : bounded_by_m x a) (h' : bounded_by_m y a) : bounded_by_m (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem bounded_by_m.mono {x : ℝ} {a b : ℕ} (h : bounded_by_m x a) (l : a ≤ b) : bounded_by_m x b := ⟨h.1, h.le l⟩
theorem bounded_by_m.of_le_pow_two {m Y : ℕ} (h : m ≤ 2 ^ Y) : bounded_by_m m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem mem_of_int_mul {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ integral_closure_with_rationals T) : a ∈ integral_closure_with_rationals T := by
  have := mul_mem (mem_adjoin_of_ratCast T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem mem_of_nat_mul {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ integral_closure_with_rationals T) : a ∈ integral_closure_with_rationals T :=
  mem_of_int_mul (N := N) (by omega) (by simpa using h)

theorem valuation_span_power_bound_generic_point_valuation {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [valuation_val_mul φ (natCast_mem _ N) ha, val_nat, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem loc_scale {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, lattice_reindexing_linear_maps T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : graded_submodule_family (integral_closure_with_rationals T) b a D B) : lattice_reindexing_linear_maps T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ over_element_in_subring T := mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (valuation_nat_le_one_transcendence_valuation_bounds _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (valuation_span_power_bound_generic_point_valuation φ hN (mem_of_nat_mul hN (hb i).val_in_ring_of_int)).trans ((hb i).2 φ ρ r1 r2)
  rw [valuation_val_mul φ (natCast_mem _ _) (mem_of_nat_mul (pow_pos hN D) (subset_transcendence_valuation_bounds ha)), val_nat, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem root_estimate {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, lattice_reindexing_linear_maps T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : lattice_reindexing_linear_maps T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ over_element_in_subring T := mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases kernel_vanishes_on_range_complement : V = 0
    · simp [kernel_vanishes_on_range_complement]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m kernel_vanishes_on_range_complement)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hc k).1 O hO) (pow_mem l _))
  have hV := mem_of_int_mul hν (subset_transcendence_valuation_bounds h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [val_zero_eq_zero_cost_monotonicity_and_valuation_properties, valuation_additive_height_bound_algebraic_independence φ (sum_mem fun k _ => mul_mem (hc k).val_in_ring_of_int (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    val_phi_finset_sum φ _ fun k _ => mul_mem (hc k).val_in_ring_of_int (pow_mem hV k), valuation_val_mul φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [valuation_val_mul φ (hc _).val_in_ring_of_int (pow_mem hV _), val_map_pow φ hV, val_int] at this
  have hb := root_norm_bound_transcendence_composite_result (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [valuation_val_mul φ (natCast_mem _ _) hV, val_nat, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem shear_eval_commute {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (eval_ring_hom_transcendence_valuation_bounds_3 b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem hensel_derivative_val_one_factorization (p1 : poly_q) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, lattice_reindexing_linear_maps T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, T_structure (Q.coeff k) X (2 ^ X)) (hz : lattice_reindexing_linear_maps T z X (2 ^ X)) (e : Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, lattice_reindexing_linear_maps T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have off_diag_param : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := bounded_by_m.of_le_pow_two hN'
  have pairing_with_nu : bounded_by_m ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, lattice_reindexing_linear_maps T ((N ^ X : ℕ) * eval_ring_hom_transcendence_valuation_bounds_3 b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (loc_scale hN (one_le_two_pow_nat X) hb (fun O γ g1 g2 => multivar_poly_valuation_bound g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [adjoin_aeval_eq, val_phi_aeval φ fun i => mem_of_nat_mul hN (hb i).val_in_ring_of_int]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((bounded_by_m.prod_type_decidable X).mul ((bounded_by_m.prod_type_decidable X).pow le_rfl))).le (by omega))
  have s2 : lattice_reindexing_linear_maps T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((lattice_reindexing_linear_maps.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (bounded_by_m.prod_type_decidable X)).le (by omega))
  have main_theorem_chain_2_main_implication_chains := root_estimate (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * eval_ring_hom_transcendence_valuation_bounds_3 b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (one_le_two_pow_nat (3 * (X * X) + 1))
    (fun k => ((s1 k).sub_2 (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, lattice_reindexing_linear_maps.zero_2 (by positivity)])).mono le_rfl
      ((bounded_by_m.prod_type_decidable _).add (bounded_by_m.prod_type_decidable _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have ball_norm_equivalence : bounded_by_m n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact pairing_with_nu.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (ball_norm_equivalence.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((lattice_reindexing_linear_maps.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((lattice_reindexing_linear_maps.natCast N).mul (lattice_reindexing_linear_maps.natCast (c i))).mul main_theorem_chain_2_main_implication_chains)).mono (D' := 8 * (X * X)) (by omega)
    ((((ball_norm_equivalence.mul (bounded_by_m.prod_type_decidable X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (bounded_by_m.padic_alg_cl_nat_cast (hc i))).mul
      (ball_norm_equivalence.mul ((bounded_by_m.padic_alg_cl_nat_cast dX).mul (bounded_by_m.prod_type_decidable _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem adjoin_finrank_eq_relfinrank {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ kernel_sub ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (kernel_sub ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem alg_indep_rank_monotone {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ kernel_sub ξ) {V : L} (hV : V ∈ kernel_sub ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (kernel_sub ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem le_of_T_in_A {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : kernel_sub T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem equivariant_map_lift {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((int_independent_of_index (algebraMap B L)).2 fun O hO =>
    (int_independent_of_index (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (int_independent_of_index (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem shift_y [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ integral_closure_with_rationals T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (kernel_sub T') L := equivariant_map_lift (A := kernel_sub T) (le_of_T_in_A fun i => mem_algebraicClosure_iff'.2
    ((int_independent_of_index (algebraMap (kernel_sub T') L)).2 fun O hO => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (h i) O (fun i => hO ⟨_, mem_adjoin_range_T T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem main_theorem_assembly_transcendence_valuation_bounds (p1 : poly_q) (sh : univariate_substitution_height_bound) (h3 : ideal_generation_bounds) (reduction_coordinate_height_dichotomy : height_bounds_and_monotonicity) (bound_integral_scaling : specialization_to_transcendence_basis) : nonvanishing_or_specialization_dichotomy := by
  intro m C
  let theta_composed_with_alpha : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let spec_inclusion_to_invertible_subalgebra : ℕ → ℕ := fun X => 8 * (theta_composed_with_alpha X * theta_composed_with_alpha X)
  obtain ⟨c, hc⟩ : polynomially_bounded_transcendence_valuation_bounds fun X => 4 * (spec_inclusion_to_invertible_subalgebra X * X) + 4 * (X * theta_composed_with_alpha X) + 4 * theta_composed_with_alpha X := by
    have off_diag_param := polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.mul polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
    have A_j_is_valid_bound : polynomially_bounded_transcendence_valuation_bounds theta_composed_with_alpha := (((((off_diag_param.add (polynomially_bounded_transcendence_valuation_bounds.const 2)).mul off_diag_param).add ((polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.add (polynomially_bounded_transcendence_valuation_bounds.const 1)).mul polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth)).add off_diag_param).add
      polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth).add (polynomially_bounded_transcendence_valuation_bounds.const 3)
    exact (((polynomially_bounded_transcendence_valuation_bounds.const 4).mul (((polynomially_bounded_transcendence_valuation_bounds.const 8).mul (A_j_is_valid_bound.mul A_j_is_valid_bound)).mul polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth)).add ((polynomially_bounded_transcendence_valuation_bounds.const 4).mul (polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.mul A_j_is_valid_bound))).add
      ((polynomially_bounded_transcendence_valuation_bounds.const 4).mul A_j_is_valid_bound)
  obtain ⟨C', bound_integral_scaling⟩ := bound_integral_scaling m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, multiplication_is_invariant, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, M⟩ := bound_integral_scaling F S P hP
  have hc : 4 * (spec_inclusion_to_invertible_subalgebra X * X) + 4 * (X * theta_composed_with_alpha X) + 4 * theta_composed_with_alpha X ≤ X ^ c := hc X (by omega)
  have x2 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds c
  have hA : theta_composed_with_alpha X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : spec_inclusion_to_invertible_subalgebra X = 8 * (theta_composed_with_alpha X * theta_composed_with_alpha X) := rfl
  generalize theta_composed_with_alpha X = A at *
  have := M.basis.isAlgebraic_field
  choose ValuationDivisibilityCondition sc_from_growth gb_result using M.poly
  have xi_in_closure : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => mem_of_nat_mul M.pos (M.hs i).val_in_ring_of_int
  have : FiniteDimensional (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : degree_2 T (N * ξ i₀) ≤ X := (minpoly_degree_bounded_by_finrank_transcendence_valuation_bounds (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (kernel_sub T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, perm_cond_apply, substitution_hom⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have substitution_hom : ∀ k, T_structure (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (substitution_hom X _ (one_le_two_pow_nat X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((bounded_by_m.computable_binary_composition_computable_function_closure_5 X).pow dg).2
  have germ_at_zero : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) perm_cond_apply
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.ev_eq_z, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), val_zero_eq_zero_cost_monotonicity_and_valuation_properties])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval ValuationDivisibilityCondition f) = eval_ring_hom_transcendence_valuation_bounds_3 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [gb_result]; rfl
  have bN := bounded_by_m.of_le_pow_two M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, modular_e4⟩ : ∃ Q, T_structure Q (X ^ c) (2 ^ X ^ c) ∧ eval_ring_hom_transcendence_valuation_bounds_3 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have scaled_partial_sum_probabilistic_independence_bounds_2 : ∀ n : ℤ, n.natAbs = N → T_structure (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (T_structure.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval ValuationDivisibilityCondition (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((scaled_partial_sum_probabilistic_independence_bounds_2 _ (by simp)).mul (T_structure.G_sum _ fun k hk =>
        ((substitution_hom (k + 1)).comp (one_le_two_pow_nat X) sc_from_growth).mul ((((scaled_partial_sum_probabilistic_independence_bounds_2 _ (by simp)).mul (T_structure.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((bounded_by_m.prod_type_decidable X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((bounded_by_m.prod_type_decidable X).mul ((bounded_by_m.padic_alg_cl_nat_cast (Finset.card_range X).le).mul (((bounded_by_m.prod_type_decidable _).mul ((bounded_by_m.prod_type_decidable X).pow le_rfl)).mul
        (bounded_by_m.prod_type_decidable _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (N * ξ i₀) = 0 := by rw [← eval_map, perm_cond_apply, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have frame_at_zero_iff := substitution_hom 0
  generalize p.coeff 0 = G at germ_at_zero modular_e4 frame_at_zero_iff
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => germ_at_zero (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ frame_at_zero_iff : T_structure (MvPolynomial.C g) _ _).mono le_rfl ((bounded_by_m.prod_type_decidable _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) modular_e4
      rw [hg, valuation_val_mul ev (xi_in_closure _) (aeval_in_over_ring _ xi_in_closure Q), val_phi_aeval ev xi_in_closure] at this
      simpa [M.ev_eq_z] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, weight_bound_mul, he, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := sh _ G germ_at_zero
  have polynomial_evaluation_pairing := (p1 _ _ _ _ frame_at_zero_iff).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have twisted_eval_teichmuller_eval_continuity : ∀ j, T_structure (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), T_structure (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((T_structure.C _).mul (T_structure.X k)).mono (by omega) (by simpa using (bounded_by_m.padic_alg_cl_nat_cast ((he i).2.trans (Nat.succ_le_succ polynomial_evaluation_pairing))).2)
    exact Fin.cases (frame_at_zero_iff.mono (by omega) ((bounded_by_m.prod_type_decidable _).le (by omega))) fun j =>
      ((this _ _).sub_2 (this _ _)).mono le_rfl (((bounded_by_m.prod_type_decidable _).add (bounded_by_m.prod_type_decidable _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => eval_ring_hom_transcendence_valuation_bounds_3 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have eval_at_point_derivation_wronskian_galois_invariance := shear_eval_commute e G b (T 0 / e 0)
  simp only [← eT] at eval_at_point_derivation_wronskian_galois_invariance
  change _ = T' 0 at eval_at_point_derivation_wronskian_galois_invariance
  obtain ⟨N', n0, n1, real_combined_power_bound⟩ := hensel_derivative_val_one_factorization (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using lattice_reindexing_linear_maps.zero_2 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (lattice_reindexing_linear_maps.G_base_variable (T := T') j.succ).mono (by omega) (one_le_two_pow_nat A))
    (fun i => (he i).2.trans (by omega)) weight_bound_mul (Nat.pos_of_ne_zero d0) (by omega) field_extension_valuation_closure existence_of_t_and_pi (fun k => (ev_negation_identity _ _ frame_at_zero_iff k).mono
      (by omega) (by
        have := (((bounded_by_m.padic_alg_cl_nat_cast (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (bounded_by_m.prod_type_decidable ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((lattice_reindexing_linear_maps.G_base_variable 0).mono (by omega) (one_le_two_pow_nat A)) eval_at_point_derivation_wronskian_galois_invariance
  simp only [← eT, ← hB] at n1 real_combined_power_bound
  have bounded_growth_subalgebra : ∀ i, T i ∈ integral_closure_with_rationals T' := fun i => mem_of_nat_mul n0 (real_combined_power_bound i).val_in_ring_of_int
  have eA : integral_closure_with_rationals T' = integral_closure_with_rationals T := le_antisymm
    (fun a ha => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 ha O (fun j => aeval_in_over_ring O h1 _) h2)
    fun a ha => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 ha O (fun j => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (bounded_growth_subalgebra j) O h1 h2) h2
  have bs := shift_y M.basis bounded_growth_subalgebra
  obtain ⟨eval2_vanishing_specialized, aeval_homogeneous_scaling_independence_valuation⟩ : ∃ eval2_vanishing_specialized : integral_closure_with_rationals T' →+* F, ∀ a, val eval2_vanishing_specialized a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have nat_index_eq : kernel_sub T' ≤ kernel_sub T := le_of_T_in_A fun j => aeval_in_over_ring _ (mem_adjoin_range_T T) _
  have pair_two_eq_add : kernel_sub T ≤ kernel_sub ξ := le_of_T_in_A fun j => gb_result j ▸ aeval_in_over_ring _ (mem_adjoin_range_T ξ) _
  have witt_frobenius_correction_poly : ∀ i, b i ∈ kernel_sub T' := Fin.cases (zero_mem _) fun j => div_mem (mem_adjoin_range_T T' _) (natCast_mem _ _)
  have bN' := bounded_by_m.of_le_pow_two n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, eval2_vanishing_specialized, N' ^ X * N, multiplication_is_invariant, by omega, x2, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (aeval_homogeneous_scaling_independence_valuation _).trans (M.ev_eq_z i), fun j => ⟨_, ((twisted_eval_teichmuller_eval_continuity j).comp (one_le_two_pow_nat X) sc_from_growth).mono (by omega)
      (((bounded_by_m.prod_type_decidable A).mul ((bounded_by_m.prod_type_decidable X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, modular_e4⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (loc_scale n0 (one_le_two_pow_nat _) real_combined_power_bound ((reduction_coordinate_height_dichotomy _ L T M.basis _ X _ (one_le_two_pow_nat X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((bounded_by_m.prod_type_decidable X).mul ((bounded_by_m.prod_type_decidable _).pow le_rfl))).le (by omega))
  · have r1 := alg_indep_rank_monotone nat_index_eq (div_mem (mem_adjoin_range_T T 0) (natCast_mem _ (e 0))) witt_frobenius_correction_poly eT (p := map (eval_ring_hom_transcendence_valuation_bounds_3 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, existence_of_t_and_pi, coeff_C_of_ne_zero d0] at this
        simp [weight_bound_mul] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_in_over_ring _ witt_frobenius_correction_poly _) (by split_ifs; exacts [mem_adjoin_range_T T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans eval_at_point_derivation_wronskian_galois_invariance).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [adjoin_finrank_eq_relfinrank pair_two_eq_add] at r2
    rw [adjoin_finrank_eq_relfinrank (nat_index_eq.trans pair_two_eq_add), ← IntermediateField.relfinrank_mul_relfinrank nat_index_eq pair_two_eq_add, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (field_extension_valuation_closure.trans_le polynomial_evaluation_pairing)))).trans (by omega)
  · have term_one_x : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at term_one_x
    have := M.indep _ ((sf.comp (one_le_two_pow_nat A) twisted_eval_teichmuller_eval_continuity).mono (by omega) (((bounded_by_m.prod_type_decidable _).mul ((bounded_by_m.prod_type_decidable A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [aeval_homogeneous_scaling_independence_valuation]
      simp only [T', adjoin_aeval_eq, val_phi_aeval ev (mem_adjoin_of_mem_transcendence_valuation_bounds T)])
    refine alg_indep_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
