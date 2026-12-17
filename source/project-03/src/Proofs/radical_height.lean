module
public import Proofs.iterated_derivation_integrality
public import Proofs.absval_determinant_bounds
public import Proofs.valuation_height_properties
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.radical_height_bounds
open NumberField Module Polynomial bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds UniqueFactorizationMonoid

section Radical
variable {F : Type} [Field F] [DecidableEq F]

theorem radical_is_monic_radical_height_bounds (a : F[X]) : (radical a).Monic := by
  unfold radical
  refine monic_prod_of_monic _ _ fun p hp => ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (prime_of_normalized_factor p hp).ne_zero

theorem polynomial_divides_radical_power :
    ∀ (n : ℕ) (a : F[X]), a ≠ 0 → a.natDegree = n → a ∣ radical a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha h
  by_cases hu : IsUnit a
  · exact hu.dvd
  have hr : ¬ IsUnit (radical a) := by
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_unit ((dvd_radical_iff_of_irreducible hp ha).2 hpa) h')
  have moller_character_formula : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have total_coeff_degree : (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree = n := by
    rw [← h, ← natDegree_mul radical_ne_zero moller_character_formula, EuclideanDomain.radical_mul_divRadical]
  have hpos : 0 < (radical a).natDegree := by
    rcases Nat.eq_zero_or_pos (radical a).natDegree with h0 | h0
    · exact absurd ((eq_one_of_monic_natDegree_zero (radical_is_monic_radical_height_bounds a) h0) ▸ isUnit_one) hr
    · exact h0
  have h1 := ih _ (by omega) _ moller_character_formula rfl
  have h2 : radical (EuclideanDomain.divRadical a) ∣ radical a :=
    radical_dvd_radical (EuclideanDomain.divRadical_dvd_self a) ha
  calc a = radical a * EuclideanDomain.divRadical a :=
        EuclideanDomain.radical_mul_divRadical.symm
    _ ∣ radical a * radical a ^ (EuclideanDomain.divRadical a).natDegree :=
        mul_dvd_mul_left _ (h1.trans (pow_dvd_pow_of_dvd h2 _))
    _ = radical a ^ ((EuclideanDomain.divRadical a).natDegree + 1) := by ring
    _ ∣ radical a ^ n := pow_dvd_pow _ (by omega)

theorem radical_divides_cofactor_of_derivative_relation [CharZero F] (a : F[X]) :
    ∀ r q : F[X], r * derivative a = q * a → radical a ∣ r := by
  induction a using induction_on_coprime with
  | h0 => intro r q _; simp
  | @h1 x hx => intro r q _; simp [radical_of_isUnit hx]
  | @hpr p i hp =>
    intro r q hrq
    cases i with
    | zero => simp
    | succ j =>
      rw [radical_pow_of_prime hp j.succ_ne_zero, normalize_dvd_iff]
      rw [derivative_pow_succ] at hrq
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h' : r * (C ((j : F) + 1) * derivative p) = q * p := by
        apply mul_right_cancel₀ hpj
        linear_combination hrq
      have hdvd : p ∣ r * (C ((j : F) + 1) * derivative p) := h' ▸ dvd_mul_left p q
      rcases hp.dvd_or_dvd hdvd with h | h
      · exact h
      rcases hp.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _
          (Nat.cast_add_one_ne_zero j)))) hp.not_isUnit
      · exfalso
        have total_coeff_degree : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)
        have moller_character_formula : derivative p ≠ 0 := fun h0 =>
          total_coeff_degree.ne' (derivative_eq_zero.mp h0)
        exact absurd (natDegree_le_of_dvd h moller_character_formula) (not_le.mpr (natDegree_derivative_lt total_coeff_degree.ne'))
  | @hcp x y hpxy hx hy =>
    intro r q hrq
    have hc : IsCoprime x y := isRelPrime_iff_isCoprime.mp hpxy
    rw [derivative_mul] at hrq
    rw [radical_mul hpxy]
    have hrx : radical x ∣ r := by
      have := hx (r * y) (q * y - r * derivative y) (by linear_combination hrq)
      exact (hc.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    have hhy_2 : radical y ∣ r := by
      have := hy (r * x) (q * x - r * derivative x) (by linear_combination hrq)
      exact (hc.symm.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    exact ((hc.of_isCoprime_of_dvd_left radical_dvd_self).of_isCoprime_of_dvd_right
      radical_dvd_self).mul_dvd hrx hhy_2

end Radical

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

theorem height_of_element_le_max_height {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ht (x i) ≤ hensel_lift_transcendence.log_height_with_unit x := by
  unfold hensel_lift_transcendence.log_height_with_unit ht
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : ![x i, 1] = (Fin.cons (α := fun _ => F) 1 x) ∘ ![i.succ, 0] := by
    ext j; fin_cases j <;> simp
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem aeval_height_bound_radical_height_bounds {κ : Type} [Fintype κ] {b : ℕ} {Q : MvPolynomial κ ℤ}
    (hQ : main_estimates_and_descent b Q) (z : κ → F) :
    ht (MvPolynomial.aeval z Q) ≤ absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 b * (∑ c, ht (z c) + 1) := by
  have hpos : 0 ≤ (absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 b : ℝ) * (∑ c, ht (z c) + 1) := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => ht_nonneg_valuation_height_bounds_5 (z c)
    positivity
  by_cases h0 : MvPolynomial.aeval z Q = 0
  · rw [h0, ht_zero_valuation_height_bounds_5]; exact hpos
  have key := absolute_value_height_bounds.solution_height_bound_absolute_value_height_bounds_2 F 1 b κ (fun _ _ => Q) (fun _ _ => hQ) z
    (fun _ => (MvPolynomial.aeval z Q)⁻¹) (by simp [Matrix.det_unique, h0])
    (fun l => by fin_cases l; simp [h0])
  calc ht (MvPolynomial.aeval z Q) = ht ((MvPolynomial.aeval z Q)⁻¹) := (ht_inv_valuation_height_bounds_5 _).symm
    _ ≤ hensel_lift_transcendence.log_height_with_unit (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) :=
        height_of_element_le_max_height (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) 0
    _ ≤ _ := by simpa only [ht] using key

end measure_minkowski_constructions


section cramer_rule_determinant
variable {F : Type} [Field F] [NumberField F]

theorem bounded_zero_and_one_polynomials {κ : Type} (b : ℕ) :
    main_estimates_and_descent b (0 : MvPolynomial κ ℤ) ∧ main_estimates_and_descent b (1 : MvPolynomial κ ℤ) := by
  obtain ⟨-, h0, -, hC, -⟩ := bounded_poly_closure_properties_holds κ κ b b 0 0
  refine ⟨h0, ?_⟩
  have := hC 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem unique_solution_height_bound {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Finite ρ]
    {b : ℕ} (A : ρ → ι → MvPolynomial κ ℤ) (hA : ∀ l i, main_estimates_and_descent b (A l i)) (z : κ → F)
    (v : ι → F) (i₀ : ι) (hv₀ : v i₀ = 1)
    (boolean_component_weight : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0)
    (huniq : ∀ x : ι → F, (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0)
    (i : ι) :
    ht (v i) ≤ absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (Fintype.card ι) b * (∑ c, ht (z c) + 1) := by
  classical
  set N := Fintype.card ι with card_def_2
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let A' : Option ρ → ι → MvPolynomial κ ℤ := fun l i =>
    l.elim (if i = i₀ then 1 else 0) (fun l => A l i)
  have hA' : ∀ l i, main_estimates_and_descent b (A' l i) := by
    intro l i
    cases l with
    | none =>
      simp only [A', Option.elim_none]
      split_ifs
      exacts [(bounded_zero_and_one_polynomials b).2, (bounded_zero_and_one_polynomials b).1]
    | some l => exact hA l i
  let M : Matrix (Option ρ) ι F := fun l i => MvPolynomial.aeval z (A' l i)
  have map_row_eq_g : ∀ x : ι → F, (Matrix.mulVec M x) none = x i₀ := by
    intro x; simp [M, A', Matrix.mulVec, dotProduct]
  have h_m_eq_r : ∀ (x : ι → F) l,
      (Matrix.mulVec M x) (some l) = ∑ i, MvPolynomial.aeval z (A l i) * x i := by
    intro x l; simp [M, A', Matrix.mulVec, dotProduct]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, (Matrix.mulVec M x) l = 0 := fun l => congrFun hx l
    exact huniq x (fun l => (h_m_eq_r x l).symm.trans (hx' (some l)))
      ((map_row_eq_g x).symm.trans (hx' none))
  have h_deformation : Submodule.span F (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj] at h1
    exact h1.symm
  obtain ⟨s, b_mem_m, hsspan, h_s_bound_2⟩ := exists_linearIndependent F (Set.range M)
  let B := Basis.mk h_s_bound_2 (by rw [Subtype.range_coe, hsspan, h_deformation])
  have : Fintype s := ((Set.finite_range M).subset b_mem_m).fintype
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let matrix_dim : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let if_then_pick : Fin N → Option ρ := fun j => (b_mem_m (matrix_dim j).2).choose
  have generic_point_eq : ∀ j, M (if_then_pick j) = matrix_dim j := fun j => (b_mem_m (matrix_dim j).2).choose_spec
  have hrows : LinearIndependent F (fun j => M (if_then_pick j)) := by
    have := h_s_bound_2.comp matrix_dim matrix_dim.injective
    convert this using 1
    ext j : 1
    simp [generic_point_eq]
  have matrix_injective_x : Function.Injective if_then_pick := fun j j' h =>
    matrix_dim.injective (Subtype.ext (by rw [← generic_point_eq, ← generic_point_eq, h]))
  let M' : Matrix (Fin N) (Fin N) F := fun j i => M (if_then_pick j) (e.symm i)
  have linear_indep_result : LinearIndependent F (fun j => M' j) := by
    have := hrows.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j i
    rfl
  have hdet' : M'.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp linear_indep_result)).ne_zero
  have hsum : ∀ q, ∑ i : Fin N, MvPolynomial.aeval z (A' q (e.symm i)) * v (e.symm i) =
      ∑ i, MvPolynomial.aeval z (A' q i) * v i := fun q =>
    Equiv.sum_comp e.symm (fun i => MvPolynomial.aeval z (A' q i) * v i)
  obtain ⟨p, hp⟩ : ∃ p, if_then_pick p = none := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    apply hdet'
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => v (e.symm i), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (e i₀)
      simp [hv₀] at this
    · ext j
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (kernel_nonzero j)
      simp only [Matrix.mulVec, dotProduct, M', M, Pi.zero_apply]
      rw [hsum, hl]
      exact boolean_component_weight l
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let o : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap o p
  let Pm : Fin N → Fin N → MvPolynomial κ ℤ := fun l i => A' (if_then_pick (σ l)) (e.symm i)
  let t : Fin N → F := fun i => v (e.symm i)
  have det_bound_divisibility : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)).det ≠ 0 := by
    have : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)) = M'.submatrix σ id := by
      ext l i; rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hdet'
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have heq : ∀ l, ∑ i, MvPolynomial.aeval z (Pm l i) * t i = if (l : ℕ) = 0 then 1 else 0 := by
    intro l
    simp only [Pm, t]
    rw [hsum]
    by_cases hl : (l : ℕ) = 0
    · have hlo : l = o := Fin.ext hl
      simp only [hl, ite_true]
      rw [hlo, show σ o = p from Equiv.swap_apply_left o p, hp]
      simp [A', hv₀]
    · simp only [hl, ite_false]
      have hσ : σ l ≠ p := by
        intro h
        apply hl
        have : l = o := σ.injective (h.trans (Equiv.swap_apply_left o p).symm)
        rw [this]
      obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp fun h => hσ (matrix_injective_x (h.trans hp.symm))
      rw [hl']
      exact boolean_component_weight l'
  have key := absolute_value_height_bounds.solution_height_bound_absolute_value_height_bounds_2 F N b κ Pm (fun _ _ => hA' _ _) z t det_bound_divisibility heq
  calc ht (v i) = ht (t (e i)) := by simp [t]
    _ ≤ hensel_lift_transcendence.log_height_with_unit t := height_of_element_le_max_height  t (e i)
    _ ≤ _ := by simpa only [ht] using key

end cramer_rule_determinant

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

theorem variable_has_bounded_coeff (i : σ) : main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem int_coeff_bounded {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) :
    main_estimates_and_descent g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m h

theorem neg_ball_containment_algebraic_dependence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pow_ball_containment_algebraic_dependence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (k : ℕ) :
    main_estimates_and_descent (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem order_bound_sum {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem matrix_det_height {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, main_estimates_and_descent g (M i j)) :
    main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem optionEquivLeft_coeff_bounded {g : ℕ} (R : MvPolynomial (Option σ) ℤ) (h : main_estimates_and_descent g R)
    (k : ℕ) :
    main_estimates_and_descent g ((MvPolynomial.optionEquivLeft ℤ σ R).coeff k) :=
  ((bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 k

end approximation_condition_weighted_triple_approximation

section section_start_24
variable {F : Type} [Field F]

def reconstruct_mv_polynomial_from_coeffs {m : ℕ} (c : Fin m → F) : F[X] := ∑ a : Fin m, C (c a) * X ^ (a : ℕ)

theorem monomial_expansion_inverse {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (reconstruct_mv_polynomial_from_coeffs c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  simp only [reconstruct_mv_polynomial_from_coeffs, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      simp only [ite_eq_right_iff]; intro hj; exact absurd (Fin.ext hj.symm) hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by
      have := b.isLt; simp only [ite_eq_right_iff]; intro hj; omega

theorem poly_from_coeffs_natDegree_bound_radical_height_bounds {m : ℕ} (c : Fin m → F) : (reconstruct_mv_polynomial_from_coeffs c).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)

theorem coeff_finvec_eq_of_degree_lt (p : F[X]) {m : ℕ} (h : p = 0 ∨ p.natDegree < m) :
    reconstruct_mv_polynomial_from_coeffs (fun a : Fin m => p.coeff a) = p := by
  ext j
  rw [monomial_expansion_inverse]
  split_ifs with hj
  · rfl
  · rcases h with rfl | h
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem coeff_poly_mul_deriv_minus_poly {k m : ℕ} (Δ : F[X]) (x : Fin k → F) (y : Fin m → F) (l : ℕ) :
    (reconstruct_mv_polynomial_from_coeffs x * derivative Δ - reconstruct_mv_polynomial_from_coeffs y * Δ).coeff l =
      ∑ a : Fin k, x a *
        (if (a : ℕ) ≤ l then Δ.coeff (l - a + 1) * (((l - a : ℕ) : F) + 1) else 0) -
      ∑ b : Fin m, y b * (if (b : ℕ) ≤ l then Δ.coeff (l - b) else 0) := by
  simp only [reconstruct_mv_polynomial_from_coeffs, coeff_sub, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]

variable [NumberField F] [DecidableEq F] [CharZero F]

theorem binomial_monotone_radical_height_bounds {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds n b ≤ absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds n' b' := by
  unfold absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds
  have := Nat.mul_le_mul hn hb
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem radical_coeff_bound (Δ : F[X]) (hΔ : Δ ≠ 0) {D : ℕ} (hD : Δ.natDegree ≤ D) {B : ℝ}
    (hB : ∀ j, ht (Δ.coeff j) ≤ B) (j : ℕ) :
    ht ((radical Δ).coeff j) ≤
      absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * D + 1) (2 * D + 1) * ((D + 1) * B + 1) := by
  set norm_quotient_bound := Δ.natDegree with hD0
  set r := radical Δ with hr
  set k := r.natDegree with hk
  have h_degree_eq_5 : k ≤ norm_quotient_bound := natDegree_radical_le
  have hB0 : 0 ≤ B := (ht_nonneg_valuation_height_bounds_5 _).trans (hB 0)
  obtain ⟨w, hw⟩ := divRadical_dvd_derivative Δ
  have hrs : r * derivative Δ = w * Δ := by
    rw [hw]
    conv_rhs => rw [← EuclideanDomain.radical_mul_divRadical (a := Δ)]
    ring
  have h_nat_degree_eq_5 : w = 0 ∨ w.natDegree < k := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    have moller_character_formula : derivative Δ ≠ 0 := fun h => hw0 (by
      rw [h, mul_zero] at hrs
      exact (mul_eq_zero.mp hrs.symm).resolve_right hΔ)
    have hD1 : norm_quotient_bound ≠ 0 := fun h => moller_character_formula (derivative_of_natDegree_zero h)
    have h1 : k + (derivative Δ).natDegree = w.natDegree + norm_quotient_bound := by
      have := congrArg natDegree hrs
      rwa [natDegree_mul radical_ne_zero moller_character_formula, natDegree_mul hw0 hΔ] at this
    have h2 : (derivative Δ).natDegree ≤ norm_quotient_bound - 1 := natDegree_derivative_le Δ
    omega
  let z : Fin (norm_quotient_bound + 1) → F := fun c => Δ.coeff c
  let countable_polynomial : ℕ → MvPolynomial (Fin (norm_quotient_bound + 1)) ℤ := fun j =>
    if h : j ≤ norm_quotient_bound then MvPolynomial.X ⟨j, by omega⟩ else 0
  have next_witness : ∀ j, MvPolynomial.aeval z (countable_polynomial j) = Δ.coeff j := by
    intro j
    by_cases h : j ≤ norm_quotient_bound
    · simp [countable_polynomial, h, z]
    · simp only [countable_polynomial, h, dite_false, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have bounded_height_field : ∀ j, main_estimates_and_descent 1 (countable_polynomial j) := by
    intro j
    by_cases h : j ≤ norm_quotient_bound
    · simp only [countable_polynomial, h, dite_true]; exact variable_has_bounded_coeff _
    · simp only [countable_polynomial, h, dite_false]; exact coeff_bound_zero_coefficient_bound_shift _
  let A : Fin (k + norm_quotient_bound) → Fin (k + 1) ⊕ Fin k → MvPolynomial (Fin (norm_quotient_bound + 1)) ℤ := fun l i =>
    Sum.elim (fun a : Fin (k + 1) => if (a : ℕ) ≤ l then
        countable_polynomial (l - a + 1) * MvPolynomial.C (((l - a : ℕ) : ℤ) + 1) else 0)
      (fun b : Fin k => if (b : ℕ) ≤ l then -countable_polynomial (l - b) else 0) i
  have prod_in_weight_submodule : ∀ l i, main_estimates_and_descent (k + norm_quotient_bound + 1) (A l i) := by
    intro l i
    cases i with
    | inl a =>
      simp only [A, Sum.elim_inl]
      split_ifs with h
      · have habs : (((l - a : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ (k + norm_quotient_bound) := by
          have : (((l - a : ℕ) : ℤ) + 1).natAbs = l - a + 1 := by omega
          rw [this]
          exact (show (l : ℕ) - a + 1 ≤ k + norm_quotient_bound by omega).trans Nat.lt_two_pow_self.le
        exact poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_mul_coefficient_bound_shift (bounded_height_field _) (int_coeff_bounded _ habs))
      · exact coeff_bound_zero_coefficient_bound_shift _
    | inr b =>
      simp only [A, Sum.elim_inr]
      split_ifs
      · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (neg_ball_containment_algebraic_dependence (bounded_height_field _))
      · exact coeff_bound_zero_coefficient_bound_shift _
  have h_aeval_eq_zero : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : Fin (k + norm_quotient_bound)),
      ∑ i, MvPolynomial.aeval z (A l i) * x i =
        (reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a)) * derivative Δ -
          reconstruct_mv_polynomial_from_coeffs (fun b => x (Sum.inr b)) * Δ).coeff l := by
    intro x l
    rw [coeff_poly_mul_deriv_minus_poly, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
    · simp only [A, Sum.elim_inl]
      split_ifs
      · simp [next_witness, mul_comm]
      · simp
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simp [next_witness, mul_comm]
      · simp
  have h_homogeneous_in_set : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : ℕ), k + norm_quotient_bound ≤ l →
      (reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a)) * derivative Δ -
          reconstruct_mv_polynomial_from_coeffs (fun b => x (Sum.inr b)) * Δ).coeff l = 0 := by
    intro x l hl
    rw [coeff_poly_mul_deriv_minus_poly]
    rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
    · have := b.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · have := a.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let i₀ : Fin (k + 1) ⊕ Fin k := Sum.inl (Fin.last k)
  let v : Fin (k + 1) ⊕ Fin k → F := Sum.elim (fun a => r.coeff a) (fun b => w.coeff b)
  have hv₀ : v i₀ = 1 := (radical_is_monic_radical_height_bounds Δ).coeff_natDegree
  have boolean_component_weight : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0 := by
    intro l
    rw [h_aeval_eq_zero]
    have e1 : reconstruct_mv_polynomial_from_coeffs (fun a : Fin (k + 1) => v (Sum.inl a)) = r :=
      coeff_finvec_eq_of_degree_lt r (Or.inr (by omega))
    have e2 : reconstruct_mv_polynomial_from_coeffs (fun b : Fin k => v (Sum.inr b)) = w := coeff_finvec_eq_of_degree_lt w h_nat_degree_eq_5
    rw [e1, e2, hrs, sub_self, coeff_zero]
  have huniq : ∀ x : Fin (k + 1) ⊕ Fin k → F,
      (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0 := by
    intro x hx hx0
    have coefficients_realizable_as_mvpolynomials : reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a)) * derivative Δ =
        reconstruct_mv_polynomial_from_coeffs (fun b => x (Sum.inr b)) * Δ := by
      rw [← sub_eq_zero]
      ext l
      rw [coeff_zero]
      by_cases hl : l < k + norm_quotient_bound
      · rw [show l = ((⟨l, hl⟩ : Fin (k + norm_quotient_bound)) : ℕ) from rfl, ← h_aeval_eq_zero x ⟨l, hl⟩]
        exact hx ⟨l, hl⟩
      · exact h_homogeneous_in_set x l (by omega)
    have hdvd := radical_divides_cofactor_of_derivative_relation Δ _ _ coefficients_realizable_as_mvpolynomials
    have hr0 : reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a)) = 0 := by
      by_contra kernel_nonzero
      have h1 : k ≤ (reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a))).natDegree := natDegree_le_of_dvd hdvd kernel_nonzero
      have h2 : (reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a))).natDegree ≤ k + 1 - 1 :=
        poly_from_coeffs_natDegree_bound_radical_height_bounds (fun a => x (Sum.inl a))
      have h3 : (reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a))).coeff k = 0 := by
        rw [monomial_expansion_inverse]
        simp only [show k < k + 1 by omega, ↓reduceDIte]
        exact hx0
      have h4 : (reconstruct_mv_polynomial_from_coeffs (fun a => x (Sum.inl a))).natDegree = k := by omega
      exact kernel_nonzero (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h4, h3]))
    have zero_character_bounded_denominator : reconstruct_mv_polynomial_from_coeffs (fun b => x (Sum.inr b)) = 0 := by
      rw [hr0, zero_mul] at coefficients_realizable_as_mvpolynomials
      exact (mul_eq_zero.mp coefficients_realizable_as_mvpolynomials.symm).resolve_right hΔ
    funext i
    cases i with
    | inl a =>
      have := congrArg (fun p => p.coeff a) hr0
      simpa [monomial_expansion_inverse, a.isLt] using this
    | inr b =>
      have := congrArg (fun p => p.coeff b) zero_character_bounded_denominator
      simpa [monomial_expansion_inverse, b.isLt] using this
  have hsum : ∑ c, ht (z c) ≤ (D + 1) * B := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin (norm_quotient_bound + 1), B := Finset.sum_le_sum fun c _ => hB _
      _ = (norm_quotient_bound + 1 : ℕ) * B := by simp
      _ ≤ (D + 1) * B := by gcongr; push_cast; exact_mod_cast (by omega : norm_quotient_bound + 1 ≤ D + 1)
  have hC : absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (Fintype.card (Fin (k + 1) ⊕ Fin k)) (k + norm_quotient_bound + 1) ≤
      absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * D + 1) (2 * D + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact binomial_monotone_radical_height_bounds (by omega) (by omega)
  have hpos : 0 ≤ (absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * D + 1) (2 * D + 1) : ℝ) * ((D + 1) * B + 1) := by
    positivity
  by_cases hj : j ≤ k
  · have key := unique_solution_height_bound A prod_in_weight_submodule z v i₀ hv₀ boolean_component_weight huniq (Sum.inl ⟨j, by omega⟩)
    calc ht (r.coeff j) = ht (v (Sum.inl ⟨j, by omega⟩)) := rfl
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul (by exact_mod_cast hC) (by linarith [hsum])
          (by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => ht_nonneg_valuation_height_bounds_5 (z c); linarith)
          (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ht_zero_valuation_height_bounds_5]
    exact hpos

end section_start_24

end valuation_height_bounds_3.heights_valuations_kahler.radical_height_bounds
