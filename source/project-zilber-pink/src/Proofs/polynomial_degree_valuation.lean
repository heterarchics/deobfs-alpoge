import Proofs.bounded_coeff_degree_bounds

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

section
variable {τ : Type} {f g : MvPolynomial τ ℤ} {D D' Y Y' : ℕ}
def bounded_degree_at_power (f : MvPolynomial τ ℤ) (D Y : ℕ) : Prop := integer_matrix_properties f D (2 ^ Y)
lemma bounded_degree_at_power.mono (h : bounded_degree_at_power f D Y) (h1 : D ≤ D') (h2 : Y ≤ Y') : bounded_degree_at_power f D' Y' :=
  integer_matrix_properties.mono h h1 (pow_le_pow_right₀ (by norm_num) h2)
lemma bounded_degree_at_power.mul (h : bounded_degree_at_power f D Y) (h' : bounded_degree_at_power g D' Y') : bounded_degree_at_power (f * g) (D + D') (Y + Y') := by
  rw [bounded_degree_at_power, pow_add]; exact integer_matrix_properties.mul h h'
lemma bounded_degree_at_power.sub_2 (h : bounded_degree_at_power f D Y) (h' : bounded_degree_at_power g D Y) : bounded_degree_at_power (f - g) D (Y + 1) := by
  rw [bounded_degree_at_power, pow_succ, mul_two]; exact integer_matrix_properties.sub_2 h h'
lemma bounded_degree_at_power.shift_deriv (H : gaussian_sum_period_domain) (h : bounded_degree_at_power f D Y) (i : τ) : bounded_degree_at_power (pderiv i f) D (D + Y) := by
  rw [bounded_degree_at_power, pow_add]; exact (H τ f D _ i).1 h
lemma bounded_degree_at_power.projection_2 (i : τ) : bounded_degree_at_power (X i : MvPolynomial τ ℤ) 1 0 := by simpa [bounded_degree_at_power] using integer_matrix_properties.X i
lemma bounded_degree_at_power.lift_compat_map_eq {n : ℕ} (h : n ≤ Y) : bounded_degree_at_power (C (n : ℤ) : MvPolynomial τ ℤ) 0 Y := (integer_matrix_properties.C _).mono le_rfl (by
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast h.trans Nat.lt_two_pow_self.le)
lemma bounded_degree_at_power.pow (i : τ) (k : ℕ) : bounded_degree_at_power (X i ^ k : MvPolynomial τ ℤ) k 0 := by simpa [bounded_degree_at_power] using (integer_matrix_properties.X i).pow k

def section_retraction_structure (a b : τ) (P g : MvPolynomial τ ℤ) : MvPolynomial τ ℤ :=
  pderiv a P * (X b * pderiv b g) - X b * pderiv b P * pderiv a g
def good_tuple_structure_polynomial_representation_and_determinant_solvers (a b : τ) (P : MvPolynomial τ ℤ) (m e k : ℕ) (g : MvPolynomial τ ℤ) : MvPolynomial τ ℤ :=
  C (e : ℤ) * (pderiv a P * section_retraction_structure a b P g - C (m : ℤ) * section_retraction_structure a b P (pderiv a P) * g) -
    C (k : ℤ) * (pderiv a P * pderiv a P * g)
lemma bounded_degree_at_power.coefficient_true_branch (H : gaussian_sum_period_domain) (a b : τ) {P : MvPolynomial τ ℤ} {s : ℕ} (hP : bounded_degree_at_power P s s) (h : bounded_degree_at_power g D Y) :
    bounded_degree_at_power (section_retraction_structure a b P g) (s + 1 + D) (2 * s + D + Y + 1) :=
  (((hP.shift_deriv H a).mul ((bounded_degree_at_power.projection_2 b).mul (h.shift_deriv H b))).mono (by omega) (by omega)).sub_2
    ((((bounded_degree_at_power.projection_2 b).mul (hP.shift_deriv H b)).mul (h.shift_deriv H a)).mono (by omega) (by omega))
lemma bounded_degree_at_power.approx_star (H : gaussian_sum_period_domain) (a b : τ) {P : MvPolynomial τ ℤ} {s m e k : ℕ} (hP : bounded_degree_at_power P s s) (s1 : 1 ≤ s) (hm : m ≤ 2 * s)
    (he : e ≤ s) (hk : k ≤ s) (h : bounded_degree_at_power g D Y) : bounded_degree_at_power (good_tuple_structure_polynomial_representation_and_determinant_solvers a b P m e k g) (D + 3 * s) (Y + D + 11 * s) := by
  have d := hP.shift_deriv H a
  have h1 : bounded_degree_at_power (pderiv a P * section_retraction_structure a b P g - C (m : ℤ) * section_retraction_structure a b P (pderiv a P) * g) (D + 3 * s) (7 * s + D + Y + 1 + 1) :=
    ((d.mul (bounded_degree_at_power.coefficient_true_branch H a b hP h)).mono (by omega) (by omega)).sub_2
      ((((bounded_degree_at_power.lift_compat_map_eq hm).mul (bounded_degree_at_power.coefficient_true_branch H a b hP d)).mul h).mono (by omega) (by omega))
  have h2 : bounded_degree_at_power (good_tuple_structure_polynomial_representation_and_determinant_solvers a b P m e k g) (D + 3 * s) (8 * s + D + Y + 2 + 1) :=
    (((bounded_degree_at_power.lift_compat_map_eq he).mul h1).mono (by omega) (by omega)).sub_2
      (((bounded_degree_at_power.lift_compat_map_eq hk).mul ((d.mul d).mul h)).mono (by omega) (by omega))
  exact h2.mono le_rfl (by omega)

variable {L : Type} [Field L] (δ : Derivation ℤ L L) (x : τ → L) {a b : τ}
lemma error_bound_for_injective_evaluation (hab : a ≠ b) (hb : δ (x b) = x b) (h0 : ∀ i, i ≠ a → i ≠ b → δ (x i) = 0) (g : MvPolynomial τ ℤ) :
    δ (aeval x g) = aeval x (pderiv a g) * δ (x a) + x b * aeval x (pderiv b g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C n => rw [algHom_C, Derivation.map_algebraMap, pderiv_C, pderiv_C]; simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp]
    by_cases h1 : i = a
    · subst h1
      rw [pderiv_X_self, pderiv_X_of_ne hab, map_one, map_zero]; ring
    · by_cases h2 : i = b
      · subst h2
        rw [pderiv_X_self, pderiv_X_of_ne h1, map_one, map_zero, hb]; ring
      · rw [pderiv_X_of_ne h1, pderiv_X_of_ne h2, map_zero, h0 i h1 h2]; ring
lemma approximate_function (hab : a ≠ b) (hb : δ (x b) = x b) (h0 : ∀ i, i ≠ a → i ≠ b → δ (x i) = 0) {P : MvPolynomial τ ℤ}
    (hP : aeval x P = 0) (m e k : ℕ) {y : L} (hy : aeval x (pderiv a P) ^ m * y = aeval x g) :
    aeval x (pderiv a P) ^ (m + 2) * (e * δ y - k * y) = aeval x (good_tuple_structure_polynomial_representation_and_determinant_solvers a b P m e k g) := by
  have c := error_bound_for_injective_evaluation δ x hab hb h0
  have c0 := c P
  rw [hP, map_zero] at c0
  have coefficient_true_branch : ∀ g, aeval x (section_retraction_structure a b P g) = aeval x (pderiv a P) * δ (aeval x g) := fun g => by
    simp only [section_retraction_structure, map_sub, map_mul, aeval_X, c g]
    linear_combination (aeval x (pderiv a g)) * c0
  simp only [good_tuple_structure_polynomial_representation_and_determinant_solvers, map_sub, map_mul, coefficient_true_branch, algHom_C, map_natCast]
  generalize aeval x (pderiv a P) = d at hy ⊢
  have nat_poly_bound_growth_bound_predicates : d * δ (d ^ m) = m * d ^ m * δ d := by
    clear hy
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination d * ih
  rw [← hy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (-(e : L) * d * y) * nat_poly_bound_growth_bound_predicates
end

def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition {σ : Type} : Polynomial (MvPolynomial σ ℤ) →+* MvPolynomial (Option σ) ℤ :=
  Polynomial.eval₂RingHom (rename some : MvPolynomial σ ℤ →ₐ[ℤ] _).toRingHom (X none)
lemma ring_hom_monomial {σ : Type} (n : ℕ) (f : MvPolynomial σ ℤ) : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (Polynomial.monomial n f) = rename some f * X none ^ n := by
  simp [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition]
lemma ring_hom_commutes_with_derivative {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) : pderiv none (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition p) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (Polynomial.derivative p) := by
  classical
  have z : ∀ f : MvPolynomial σ ℤ, pderiv none (rename some f) = 0 := fun f => by
    induction f using MvPolynomial.induction_on with
    | C n => rw [rename_C, pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X_of_ne (by simp), smul_zero, smul_zero, add_zero]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n f =>
    rw [Polynomial.derivative_monomial, ring_hom_monomial, ring_hom_monomial, Derivation.leibniz, z, Derivation.leibniz_pow, pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]; ring
lemma ring_hom_aeval_eval {σ L : Type} [Field L] (T : σ → L) (u : L) (p : Polynomial (MvPolynomial σ ℤ)) :
    aeval (fun o : Option σ => o.elim u T) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition p) = (p.map (eval_ring_hom_transcendence_valuation_bounds_3 T)).eval u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n f =>
    rw [ring_hom_monomial, Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow, aeval_X, aeval_rename]; rfl

theorem bounded_matrix_structure_from_iteration (H : gaussian_sum_period_domain) (h_ideal_bounds : ideal_generation_bounds) : derivation_height_bound_iteration := by
  refine ⟨18, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ span_of_pair hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := h_ideal_bounds σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul span_of_pair span_of_pair)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ span_of_pair
  have hP : bounded_degree_at_power (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have matrix_right_inverse := Finset.mem_range.1 hk
      have c : bounded_degree_at_power (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [ring_hom_monomial]
      exact (c.mul (bounded_degree_at_power.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition p) = 0 := by rw [ring_hom_aeval_eval, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition p)) = tau_difference_formula T u := by
    rw [ring_hom_commutes_with_derivative, ring_hom_aeval_eval, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, tau_difference_formula]
  have key : ∃ g, bounded_degree_at_power g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      tau_difference_formula T u ^ (2 * Λ.card) * avg_det δ Λ (aeval x q) = aeval x g := by
    have at_5 : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, bounded_degree_at_power.mono hq (by simp; omega) (by simp; omega), by simp [avg_det]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (bounded_degree_at_power.approx_star H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← approximate_function δ x (a := none) (b := some i₀) (y := avg_det δ Λ (aeval x q)) (by simp) h1 (fun i n1 shift_two => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => shift_two (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [avg_det, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [avg_det]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have implies_conjunction_of_properties : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left span_of_pair 6)
  have bound_iterated : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have k_leq_R_bound : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (lattice_reindexing_linear_maps.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (lattice_reindexing_linear_maps.projection_2 i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
