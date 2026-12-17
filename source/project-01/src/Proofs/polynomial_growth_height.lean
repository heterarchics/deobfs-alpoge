import Proofs.bounded_coeff_degree_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
open MvPolynomial

def polynomially_bounded_transcendence_valuation_bounds (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace polynomially_bounded_transcendence_valuation_bounds
variable {f f' : ℕ → ℕ}
theorem const (a : ℕ) : polynomially_bounded_transcendence_valuation_bounds fun _ => a :=
  ⟨a, fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)⟩
theorem identity_is_polynomial_growth : polynomially_bounded_transcendence_valuation_bounds fun X => X := ⟨1, fun X _ => by simp⟩
theorem mul (h : polynomially_bounded_transcendence_valuation_bounds f) (h' : polynomially_bounded_transcendence_valuation_bounds f') : polynomially_bounded_transcendence_valuation_bounds fun X => f X * f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun X hX => by rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)⟩
theorem add (h : polynomially_bounded_transcendence_valuation_bounds f) (h' : polynomially_bounded_transcendence_valuation_bounds f') : polynomially_bounded_transcendence_valuation_bounds fun X => f X + f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun X hX => ?_⟩
  have a : f X ≤ X ^ (c + c') := (h X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : f' X ≤ X ^ (c + c') := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := Nat.mul_le_mul_left (X ^ (c + c')) hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
end polynomially_bounded_transcendence_valuation_bounds

abbrev monomial_product_eval_multilinear_expansion_and_weighted_bounds {τ : Type} (f : MvPolynomial τ ℤ) (Y : ℕ) : Prop := T_structure f Y (2 ^ Y)
abbrev field_elem_height_bound_at_power_of_two {σ L : Type} [Field L] (T : σ → L) (a : L) (Y : ℕ) : Prop := lattice_reindexing_linear_maps T a Y (2 ^ Y)
theorem linear_le_two_pow {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h
theorem one_le_pow_two (a : ℕ) : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
theorem nat_cast_le_pow_two {n a : ℕ} (h : n ≤ 2 ^ a) : (n : ℝ) ≤ 2 ^ a := by exact_mod_cast h

section
variable {τ : Type} {f f' : MvPolynomial τ ℤ} {Y Y' : ℕ}
theorem mv_poly_height_bound_mono (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y) (hY : Y ≤ Y') : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y' := h.mono hY (linear_le_two_pow hY)
theorem mv_poly_height_bound_mul (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y) (h' : monomial_product_eval_multilinear_expansion_and_weighted_bounds f' Y') : monomial_product_eval_multilinear_expansion_and_weighted_bounds (f * f') (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem mv_poly_height_bound_sub (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y) (h' : monomial_product_eval_multilinear_expansion_and_weighted_bounds f' Y) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (f - f') (Y + 1) :=
  (h.sub_2 h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem mv_poly_const_height_bound {n : ℕ} (h : n ≤ 2 ^ Y) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (C (n : ℤ) : MvPolynomial τ ℤ) Y :=
  (T_structure.C (n : ℤ)).mono (Nat.zero_le Y) (by simpa using nat_cast_le_pow_two h)
theorem mv_poly_var_height_bound (i : τ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (X i : MvPolynomial τ ℤ) 1 := (T_structure.X i).mono le_rfl (by norm_num)
theorem mv_poly_height_bound_pow (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y) (n : ℕ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (f ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem mv_poly_height_bound_aeval {τ' : Type} {x : τ → MvPolynomial τ' ℤ} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y) (hx : ∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds (x i) Y') :
    monomial_product_eval_multilinear_expansion_and_weighted_bounds (aeval x f) (Y + Y' * Y) :=
  (h.comp (one_le_pow_two Y') hx).mono (Nat.le_add_left _ _) (by rw [← pow_mul, ← pow_add])
theorem mv_poly_const_height_bound_iff {n : ℤ} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds (C n : MvPolynomial τ ℤ) Y) : n.natAbs ≤ 2 ^ Y := by
  have := h 0 1 le_rfl (by simp)
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, one_pow, mul_one] at this
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this
theorem mv_poly_binomial_height_bound {a b : ℕ} (ha : a ≤ 2 ^ Y) (hb : b ≤ 2 ^ Y) (i j : τ) :
    monomial_product_eval_multilinear_expansion_and_weighted_bounds (C (a : ℤ) * X i - C (b : ℤ) * X j : MvPolynomial τ ℤ) (Y + 1 + 1) :=
  mv_poly_height_bound_sub (mv_poly_height_bound_mul (mv_poly_const_height_bound ha) (mv_poly_var_height_bound i)) (mv_poly_height_bound_mul (mv_poly_const_height_bound hb) (mv_poly_var_height_bound j))
theorem indep_decrease_index {F : Type} [Field F] {t : τ → F} (h : Indep t Y') (hY : Y ≤ Y') : Indep t Y :=
  fun f hf => h f (mv_poly_height_bound_mono hf hY)
end

section
variable {σ L : Type} [Field L] {T : σ → L} {a b : L} {Y Y' : ℕ}
theorem height_monotone_in_index (h : field_elem_height_bound_at_power_of_two T a Y) (hY : Y ≤ Y') : field_elem_height_bound_at_power_of_two T a Y' := h.mono hY (linear_le_two_pow hY)
theorem height_mul_le_sum (h : field_elem_height_bound_at_power_of_two T a Y) (h' : field_elem_height_bound_at_power_of_two T b Y') : field_elem_height_bound_at_power_of_two T (a * b) (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem height_add_le_max_plus_one_polynomial_height_bounds_8 (h : field_elem_height_bound_at_power_of_two T a Y) (h' : field_elem_height_bound_at_power_of_two T b Y) : field_elem_height_bound_at_power_of_two T (a + b) (Y + 1) :=
  (h.add h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem nat_height_bound_polynomial_height_bounds_8 {n : ℕ} (h : n ≤ 2 ^ Y) : field_elem_height_bound_at_power_of_two T (n : L) Y := (lattice_reindexing_linear_maps.natCast n).mono (Nat.zero_le Y) (nat_cast_le_pow_two h)
theorem height_pow_le_mul_polynomial_height_bounds_8 (h : field_elem_height_bound_at_power_of_two T a Y) (n : ℕ) : field_elem_height_bound_at_power_of_two T (a ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem height_zero_polynomial_height_bounds_8 : field_elem_height_bound_at_power_of_two T 0 Y := by simpa using nat_height_bound_polynomial_height_bounds_8 (T := T) (Nat.zero_le (2 ^ Y))
theorem ev_coeff_expand {τ S : Type} [SetLike S L] [SubringClass S L] (A : S) {w : τ → L} (hw : ∀ i, w i ∈ A)
    (q : Polynomial (MvPolynomial τ ℤ)) (k : ℕ) : (q.map (eval_ring_hom_transcendence_valuation_bounds_3 w)).coeff k ∈ A := by
  rw [Polynomial.coeff_map]; exact aeval_in_over_ring A hw _
theorem aeval_map_eval_commute {τ : Type} (w : τ → L) (c : τ → ℕ) (t : L) (f : MvPolynomial τ ℤ) :
    ((aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) f :
      Polynomial (MvPolynomial τ ℤ)).map (eval_ring_hom_transcendence_valuation_bounds_3 w)).eval t = aeval (fun i => w i + c i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; simp
variable [CharZero L]
theorem torsion_free_integral_domain {n : ℕ} (n0 : 0 < n) (h : (n : L) * a ∈ integral_closure_with_rationals T) : a ∈ integral_closure_with_rationals T := by
  have := mul_mem (mem_adjoin_of_ratCast T (n : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0.ne')] at this

theorem height_aeval_bound_polynomial_height_bounds_8 (h1 : poly_q) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {w : τ → L} {ν : ℕ} (hf : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y)
    (weight_bound_mul : 0 < ν) (hν : ν ≤ 2 ^ Y) (hw : ∀ i, field_elem_height_bound_at_power_of_two T (ν * w i) Y) : field_elem_height_bound_at_power_of_two T (ν ^ Y * aeval w f) (2 * Y * Y + Y) := by
  have theta_power_homogeneous_poly : ∀ i, w i ∈ integral_closure_with_rationals T := fun i => torsion_free_integral_domain weight_bound_mul (hw i).val_in_ring_of_int
  refine ⟨?_, fun φ ρ hρ hT => ?_⟩
  · rw [f.as_sum, map_sum, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    have hd : ∑ i, μ i ≤ Y := by
      have := (le_totalDegree hμ).trans (h1 τ f _ _ hf).1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
    have e : (ν : L) ^ Y * aeval w (monomial μ (f.coeff μ)) =
        ((f.coeff μ : ℤ) : L) * ν ^ r * ∏ i, (ν * w i) ^ μ i := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hr]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, algebraMap_int_eq, eq_intCast]
      ring
    rw [e]
    exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (prod_mem fun i _ => pow_mem (hw i).1 _)
  · have b : ∀ i, ‖val φ (w i)‖ ≤ 2 ^ Y * ρ ^ Y := fun i => by
      have := (hw i).2 φ ρ hρ hT
      rw [valuation_val_mul φ (natCast_mem _ _) (theta_power_homogeneous_poly i), val_nat, norm_mul, Complex.norm_natCast] at this
      exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 weight_bound_mul)).trans this
    have c := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow_two Y) (one_le_pow₀ hρ)) b
    rw [valuation_val_mul φ (pow_mem (natCast_mem _ _) _) (aeval_in_over_ring _ theta_power_homogeneous_poly f), val_map_pow φ (natCast_mem _ _), val_nat,
      val_phi_aeval φ theta_power_homogeneous_poly, norm_mul, norm_pow, Complex.norm_natCast]
    have d := nat_cast_le_pow_two hν
    calc _ ≤ ((2 : ℝ) ^ Y) ^ Y * (2 ^ Y * (2 ^ Y * ρ ^ Y) ^ Y) := by gcongr
      _ = 2 ^ (2 * Y * Y + Y) * ρ ^ (Y * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by nlinarith)) (by positivity)

def root_of_mapped_polynomial (Y : ℕ) : ℕ := 2 * Y * Y + Y + 1 + Y * (Y * Y + Y) + Y

theorem height_root_of_poly_eval (h1 : poly_q) (h4 : bounded_degree_and_evaluation_matrix) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {τ : Type} [Fintype τ]
    {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d ν : ℕ} {w : τ → L} {s t : L} (hd : q.natDegree = d) (imaginary_part_det : d ≤ Y)
    (lc : q.coeff d = C N) (theta_nonvanishing_bound : N ≠ 0) (hq : ∀ k, monomial_product_eval_multilinear_expansion_and_weighted_bounds (q.coeff k) Y) (weight_bound_mul : 0 < ν) (hν : ν ≤ 2 ^ Y)
    (hw : ∀ i, field_elem_height_bound_at_power_of_two T (ν * w i) Y) (hs : field_elem_height_bound_at_power_of_two T s Y) (s0 : (Polynomial.C s).coeff d = 0)
    (e : (q.map (eval_ring_hom_transcendence_valuation_bounds_3 w)).eval t = s) : field_elem_height_bound_at_power_of_two T ((ν ^ Y * N.natAbs : ℕ) * t) (root_of_mapped_polynomial Y) := by
  have hN : field_elem_height_bound_at_power_of_two T (N : L) Y := (lattice_reindexing_linear_maps.int_cast_mem N).mono (Nat.zero_le Y) (by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast mv_poly_const_height_bound_iff (lc ▸ hq d))
  have hp := height_pow_le_mul_polynomial_height_bounds_8 (nat_height_bound_polynomial_height_bounds_8 (T := T) hν) Y
  obtain ⟨p, hp'⟩ : ∃ p, p = Polynomial.C ((ν : L) ^ Y) * (q.map (eval_ring_hom_transcendence_valuation_bounds_3 w) - Polynomial.C s) := ⟨_, rfl⟩
  have co : ∀ k, p.coeff k = ν ^ Y * aeval w (q.coeff k) + -(ν ^ Y * (Polynomial.C s).coeff k) := fun k => by
    rw [hp', Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, adjoin_aeval_eq]; ring
  have cd : p.coeff d = ν ^ Y * N := by rw [co, s0, lc]; simp
  have c0 : p.coeff d ≠ 0 := by
    rw [cd]; exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 weight_bound_mul.ne')) (Int.cast_ne_zero.2 theta_nonvanishing_bound)
  have nd : p.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    rw [hp']
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le) c0
  have ld : p.leadingCoeff = ν ^ Y * N := by rw [Polynomial.leadingCoeff, nd, cd]
  have hc : ∀ k, field_elem_height_bound_at_power_of_two T (p.coeff k) (2 * Y * Y + Y + 1) := fun k => by
    rw [co]
    refine height_add_le_max_plus_one_polynomial_height_bounds_8 (height_aeval_bound_polynomial_height_bounds_8 h1 (hq k) weight_bound_mul hν hw) (height_monotone_in_index (height_mul_le_sum hp (?_ : field_elem_height_bound_at_power_of_two T _ Y)).int_neg_primrec (by nlinarith))
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hs, height_zero_polynomial_height_bounds_8]
  have bounded_field_operations_property_holds : p.eval₂ (RingHom.id L) t = 0 := by
    rw [Polynomial.eval₂_id, hp', Polynomial.eval_mul, Polynomial.eval_sub, e, Polynomial.eval_C (a := s), sub_self,
      mul_zero]
  have key := (h4 σ L T hT (ν ^ Y * N * t) (2 * Y * Y + Y + 1 + Y * (Y * Y + Y)) _ (one_le_pow_two _)).2.1
    p.integralNormalization (Polynomial.monic_integralNormalization (by rintro rfl; exact c0 rfl))
    (ld ▸ Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) bounded_field_operations_property_holds fun _ h => h) fun k hk => by
      rw [Polynomial.natDegree_integralNormalization] at hk ⊢
      rw [Polynomial.integralNormalization_coeff_ne_natDegree hk.ne, ld]
      exact (height_monotone_in_index (height_mul_le_sum (hc k) (height_pow_le_mul_polynomial_height_bounds_8 (height_mul_le_sum hp hN) _)) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)).mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  have F_a_relation : field_elem_height_bound_at_power_of_two T (ν ^ Y * N * t) (root_of_mapped_polynomial Y) := key.mono (Nat.le_add_right _ _) (by
    rw [Polynomial.natDegree_integralNormalization, nd, root_of_mapped_polynomial, pow_add _ _ Y, mul_comm]
    exact mul_le_mul_of_nonneg_left (nat_cast_le_pow_two (imaginary_part_det.trans Nat.lt_two_pow_self.le)) (by positivity))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · simpa using F_a_relation
  · simpa using F_a_relation.int_neg_primrec
end

def finite_gen_and_algebraic_trivial {L : Type} [Field L] (K E : Set L) (n : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  Fintype.card ι ≤ n ∧ ∀ x ∈ E, ∃ c : ι → L, (∀ i, c i ∈ K) ∧ x = ∑ i, c i * b i
section
variable {L : Type} [Field L]
theorem finite_gen_and_algebraic_trivial.mono {K K' E E' : Set L} {n n' : ℕ} (h : finite_gen_and_algebraic_trivial K E n) (hK : K ⊆ K') (hE : E' ⊆ E) (hn : n ≤ n') :
    finite_gen_and_algebraic_trivial K' E' n' := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  exact ⟨ι, _, b, h1.trans hn, fun x hx => (h2 x (hE hx)).imp fun c hc => ⟨fun i => hK (hc.1 i), hc.2⟩⟩
theorem finite_gen_and_algebraic_trivial.trans {K E E' : Set L} {n n' : ℕ} (h : finite_gen_and_algebraic_trivial K E n) (h' : finite_gen_and_algebraic_trivial E E' n') : finite_gen_and_algebraic_trivial K E' (n' * n) := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  obtain ⟨ι', _, b', h_coeff_eq_13, h2'⟩ := h'
  refine ⟨ι' × ι, inferInstance, fun p => b p.2 * b' p.1, by rw [Fintype.card_prod]; exact Nat.mul_le_mul h_coeff_eq_13 h1,
    fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h2' x hx
  choose d hd e using fun j => h2 (c j) (hc j)
  refine ⟨fun p => d p.1 p.2, fun p => hd _ _, ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [e j, Finset.sum_mul]; simp only [mul_assoc]
variable {K : Type} [Field K] [Algebra K L]
theorem adjoin_single_is_finite_dimensional (E : IntermediateField K L) [FiniteDimensional K E] :
    finite_gen_and_algebraic_trivial (Set.range (algebraMap K L)) (E : Set L) (Module.finrank K E) := by
  refine ⟨Fin (Module.finrank K E), inferInstance, fun i => Module.finBasis K E i, by simp, fun x hx =>
    ⟨fun i => algebraMap K L ((Module.finBasis K E).repr ⟨x, hx⟩ i), fun i => ⟨_, rfl⟩, ?_⟩⟩
  have := congrArg E.val ((Module.finBasis K E).sum_repr ⟨x, hx⟩)
  rw [map_sum] at this
  simp only [map_smul] at this
  simp only [Algebra.smul_def] at this
  exact this.symm
theorem alg_indep_rank_monotone (E : IntermediateField K L) {n : ℕ} (h : finite_gen_and_algebraic_trivial (Set.range (algebraMap K L)) (E : Set L) n) :
    FiniteDimensional K E ∧ Module.finrank K E ≤ n := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  have le : Subalgebra.toSubmodule E.toSubalgebra ≤ Submodule.span K (Set.range b) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := h2 x hx
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hc i
    rw [← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := FiniteDimensional.span_of_finite K (Set.finite_range b)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card b).trans h1)⟩
theorem adjoin_single_finite_dim_le_degree {p : Polynomial L} (p0 : p ≠ 0) (hc : ∀ k, p.coeff k ∈ Set.range (algebraMap K L)) {t : L}
    (ht : p.eval t = 0) :
    finite_gen_and_algebraic_trivial (Set.range (algebraMap K L)) (IntermediateField.adjoin K {t} : Set L) p.natDegree := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 hc)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [Polynomial.eval_map_algebraMap] at ht
  have hi : IsIntegral K t := IsAlgebraic.isIntegral ⟨q, q0, ht⟩
  have := IntermediateField.adjoin.finiteDimensional hi
  refine (adjoin_single_is_finite_dimensional _).mono subset_rfl subset_rfl ?_
  rw [IntermediateField.adjoin.finrank hi, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t q0 ht)
theorem range_subset_of_mem_range (E : IntermediateField K L) : Set.range (algebraMap E L) = (E : Set L) := Subtype.range_coe
theorem adjoin_subset_of_subfield {E : Subfield L} {s : Set L} (hK : ∀ a, algebraMap K L a ∈ E) (hs : s ⊆ E) :
    (IntermediateField.adjoin K s : Set L) ⊆ E :=
  IntermediateField.adjoin_le_iff (T := E.toIntermediateField hK).2 hs
theorem adjoin_finite_algebraic_is_finite_dim [Algebra.IsAlgebraic K L] {ι : Type} [Finite ι] (x : ι → L) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
end
end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
