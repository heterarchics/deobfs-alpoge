import Mathlib
import Proofs.derivation_lift_frame_structure

set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix

section h_section_5
variable {M : Type} [AddCommGroup M]

theorem divisibility_by_three_trivial (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem iterate_T_mod_3 (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def sum_iterates_T (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem sum_iterates_telescope (m : ℕ) (x : M) : sum_iterates_T T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [sum_iterates_T]
  | succ m ih =>
    rw [sum_iterates_T, Finset.sum_range_succ, LinearMap.add_apply, ← sum_iterates_T, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem injectivity_sum_iterates (list_to_fin_function : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, sum_iterates_T T m x = 0 → x = 0 := by
  apply divisibility_by_three_trivial sep
  intro x hx
  choose y hy using iterate_T_mod_3 T hT
  have e : sum_iterates_T T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [sum_iterates_T, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have distance_bound_for_approximants_probabilistic_independence_bounds : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one distance_bound_for_approximants_probabilistic_independence_bounds.symm] at this
    exact_mod_cast this
  have auxiliary_existence_result := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at auxiliary_existence_result
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← auxiliary_existence_result]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply list_to_fin_function
  rw [← map_zsmul, ← hx', hx]

theorem injectivity_sum_three_iterates (list_to_fin_function : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, sum_iterates_T T 3 x = 0 → x = 0 := by
  apply divisibility_by_three_trivial sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : sum_iterates_T T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [sum_iterates_T, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := list_to_fin_function _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply list_to_fin_function
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem fixed_point_of_T (list_to_fin_function : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := injectivity_sum_iterates T hT list_to_fin_function sep m hm (T x - x) (by rw [sum_iterates_telescope, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have implies_chain_step := ih (T ^ 3) (iterate_T_mod_3 T hT 3) h3
    have := injectivity_sum_three_iterates T hT list_to_fin_function sep (T x - x) (by rw [sum_iterates_telescope, implies_chain_step, sub_self])
    exact sub_eq_zero.mp this

end h_section_5

section section_context_5
open MvPolynomial
variable {n : ℕ}

def matrix_aeval_alg_hom (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem map_commutes_with_matrix_action_frame_derivation_lift {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (matrix_aeval_alg_hom R g p) = matrix_aeval_alg_hom S g (map f p) := by
  have : (map f).comp (matrix_aeval_alg_hom R g).toRingHom = (matrix_aeval_alg_hom S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [matrix_aeval_alg_hom]
    · intro i; simp [matrix_aeval_alg_hom, map_sum]
  exact RingHom.congr_fun this p

theorem iterate_matrix_action_commutes_with_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((matrix_aeval_alg_hom R g)^[k] p) = (matrix_aeval_alg_hom S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_commutes_with_matrix_action_frame_derivation_lift]

theorem matrix_action_fixes_constants {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    matrix_aeval_alg_hom R g (C a) = C a := by simp [matrix_aeval_alg_hom]

theorem fixed_under_congruent_matrix_action_mod3 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (matrix_aeval_alg_hom ℤ γ)^[j] p = p) : matrix_aeval_alg_hom ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, matrix_aeval_alg_hom ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [matrix_aeval_alg_hom, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, matrix_aeval_alg_hom ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, matrix_aeval_alg_hom ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [matrix_action_fixes_constants]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have list_to_fin_function : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra kernel_nonzero
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr kernel_nonzero) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := fixed_point_of_T list_to_fin_function sep j hj (matrix_aeval_alg_hom ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem clear_denominations_rational_polynomial (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨height_bound_implications, h1, q_bracket_bound, e1⟩ := hp
    obtain ⟨N2, h2, pm_identity, e2⟩ := hq
    refine ⟨height_bound_implications * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * q_bracket_bound + C (height_bound_implications : ℤ) * pm_identity, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem fixed_under_congruent_matrix_action_mod3_rat (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (matrix_aeval_alg_hom ℚ γ)^[j] p = p) : matrix_aeval_alg_hom ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := clear_denominations_rational_polynomial p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (matrix_aeval_alg_hom ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (matrix_aeval_alg_hom ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, matrix_action_fixes_constants, ih]
  have hq' : (matrix_aeval_alg_hom ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [iterate_matrix_action_commutes_with_map, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (fixed_under_congruent_matrix_action_mod3 γ h3 j hj q hq')
  rw [map_commutes_with_matrix_action_frame_derivation_lift, hq, map_mul, matrix_action_fixes_constants] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def apply_dual_to_coeffs (p_adic_prime_nonzero : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange p_adic_prime_nonzero (map_zero p_adic_prime_nonzero) P.coeff)

theorem apply_dual_to_coeffs_coeff (p_adic_prime_nonzero : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (apply_dual_to_coeffs p_adic_prime_nonzero P).coeff m = p_adic_prime_nonzero (P.coeff m) := rfl

theorem apply_dual_to_coeffs_additive (p_adic_prime_nonzero : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    apply_dual_to_coeffs p_adic_prime_nonzero (P + Q) = apply_dual_to_coeffs p_adic_prime_nonzero P + apply_dual_to_coeffs p_adic_prime_nonzero Q := by
  ext m; rw [apply_dual_to_coeffs_coeff, MvPolynomial.coeff_add, MvPolynomial.coeff_add, apply_dual_to_coeffs_coeff, apply_dual_to_coeffs_coeff, map_add]

theorem apply_dual_to_coeffs_commutes_with_matrix_action (p_adic_prime_nonzero : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    apply_dual_to_coeffs p_adic_prime_nonzero (matrix_aeval_alg_hom ℂ γ P) = matrix_aeval_alg_hom ℚ γ (apply_dual_to_coeffs p_adic_prime_nonzero P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), matrix_aeval_alg_hom R γ (monomial u b) =
        C b * map (Int.castRingHom R) (matrix_aeval_alg_hom ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [map_commutes_with_matrix_action_frame_derivation_lift, map_monomial, map_one, ← matrix_action_fixes_constants γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : apply_dual_to_coeffs p_adic_prime_nonzero (monomial u a) = monomial u (p_adic_prime_nonzero a) := by
      ext m; rw [apply_dual_to_coeffs_coeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [apply_dual_to_coeffs_coeff, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, apply_dual_to_coeffs_additive, apply_dual_to_coeffs_additive, hp, hq, map_add]

theorem fixed_under_congruent_matrix_action_mod3_complex (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (matrix_aeval_alg_hom ℂ γ)^[j] P = P) : matrix_aeval_alg_hom ℂ γ P = P := by
  have hi : ∀ (p_adic_prime_nonzero : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      apply_dual_to_coeffs p_adic_prime_nonzero ((matrix_aeval_alg_hom ℂ γ)^[k] P) = (matrix_aeval_alg_hom ℚ γ)^[k] (apply_dual_to_coeffs p_adic_prime_nonzero P) := by
    intro p_adic_prime_nonzero k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, apply_dual_to_coeffs_commutes_with_matrix_action]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro p_adic_prime_nonzero
  have h1 := fixed_under_congruent_matrix_action_mod3_rat γ h3 j hj (apply_dual_to_coeffs p_adic_prime_nonzero P) (by rw [← hi, hP])
  rw [← apply_dual_to_coeffs_commutes_with_matrix_action] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [apply_dual_to_coeffs_coeff] at h2
  rw [map_sub, h2, sub_self]

end section_context_5

section section_name_63
open MvPolynomial
variable {n : ℕ}

def matrix_aeval_hom_frame_derivation_lift {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem matrix_aeval_compat_int_cast {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    block_extract_lower_right (Int.castRingHom ℂ) g Q = matrix_aeval_hom_frame_derivation_lift g (map (Int.castRingHom ℂ) Q) := by
  unfold block_extract_lower_right
  rw [matrix_aeval_hom_frame_derivation_lift, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem matrix_aeval_mul_composition {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : matrix_aeval_hom_frame_derivation_lift (g * h) p = matrix_aeval_hom_frame_derivation_lift h (matrix_aeval_hom_frame_derivation_lift g p) := by
  have : matrix_aeval_hom_frame_derivation_lift (g * h) = (matrix_aeval_hom_frame_derivation_lift h).comp (matrix_aeval_hom_frame_derivation_lift g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [matrix_aeval_hom_frame_derivation_lift, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem matrix_aeval_identity {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : matrix_aeval_hom_frame_derivation_lift (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : matrix_aeval_hom_frame_derivation_lift (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [matrix_aeval_hom_frame_derivation_lift, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem matrix_aeval_iterate_equals_power {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (matrix_aeval_hom_frame_derivation_lift A)^[j] p = matrix_aeval_hom_frame_derivation_lift (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, matrix_aeval_identity]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, matrix_aeval_mul_composition]

theorem eval_map_injective_frame_derivation_lift {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : matrix_aeval_hom_frame_derivation_lift M p = matrix_aeval_hom_frame_derivation_lift M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (matrix_aeval_hom_frame_derivation_lift M⁻¹) h
  rwa [← matrix_aeval_mul_composition, ← matrix_aeval_mul_composition, e, matrix_aeval_identity, matrix_aeval_identity] at this

theorem full_rank_right_inverse {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem ad_int_to_complex_commutes {m : ℕ} (L : structure_alt_jac m) (v : vec_2 m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [almost_complex_lattice_automorphic.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def ad_complex_linear_map {m : ℕ} (L : structure_alt_jac m) : vec_2 m ℂ →ₗ[ℂ] sq_matrix m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [almost_complex_lattice_automorphic.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [almost_complex_lattice_automorphic.ad, Finset.smul_sum, smul_smul]

theorem ad_int_intertining_complexified {m : ℕ} (L : structure_alt_jac m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : vec_2 m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (ad_complex_linear_map L) =
      (LinearMap.mulRight ℂ A).comp ((ad_complex_linear_map L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : vec_2 m ℂ) = fun k => ((Pi.single i (1 : ℤ) : vec_2 m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : vec_2 m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, ad_int_to_complex_commutes, ad_int_to_complex_commutes]
    have g_inverse_lipschitz : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← g_inverse_lipschitz, ← g_inverse_lipschitz, h]
  exact LinearMap.congr_fun key x

end section_name_63

section section_block_7
open MvPolynomial
open matrix_degree_bounded (CoefficientData Frame)

theorem multiplicative_frame_derivation_lift (D : data_bundle_almost_complex_lattice_automorphic) (g h : gl_int D.n) : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (g * h) = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D h := by
  ext i j; simp [matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level, Matrix.mul_apply]

theorem preserves_one_frame_derivation_lift (D : data_bundle_almost_complex_lattice_automorphic) : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level, Matrix.one_apply, h]

theorem equivariance_frame_derivation_lift (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (y : vec_2 D.n ℝ) : unit_conjugate (multiplicative_action_instance γ y) = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ *ᵥ unit_conjugate y := by
  funext i; simp [unit_conjugate, multiplicative_action_instance, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level, Matrix.mulVec, dotProduct]

theorem eval_map_fixed_by_gamma {D : data_bundle_almost_complex_lattice_automorphic} {s : CoefficientData} {l : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : structure_involution_properties H 𝒬) (h_extra_hypothesis_5 : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : gl_int D.n) (hA : preserves_structure D.L D.y₀ γ) (h3 : congruent_mod_n 3 γ.1 1) :
    matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) (matrix_aeval_hom_frame_derivation_lift E₀ (map (Int.castRingHom ℂ) Q)) = matrix_aeval_hom_frame_derivation_lift E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, homogeneous_submodule, existence_of_differentiable_determinant_function, -⟩ := h_extra_hypothesis_5
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := full_rank_right_inverse hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ with ha_def_2
  set A' := matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ⁻¹
  have h_le_a : A * A' = 1 := by rw [← multiplicative_frame_derivation_lift, mul_inv_cancel, preserves_one_frame_derivation_lift]
  have normalized_cross_term : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := ad_int_intertining_complexified D.L γ.1 hA.1
  have h_left_inverse_3 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have ring_hom_ker : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [existence_of_differentiable_determinant_function] at hx ⊢
    intro y' hy'
    have hm : y' ∈ multiplicative_action_instance γ '' affine_set D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', h_destructured_3, rfl⟩ := hm
    have e : ad D.L ℂ (unit_conjugate (multiplicative_action_instance γ y'')) * A = A * ad D.L ℂ (unit_conjugate y'') := by
      rw [equivariance_frame_derivation_lift]; exact (normalized_cross_term _).symm
    show ad D.L ℂ (unit_conjugate (multiplicative_action_instance γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' h_destructured_3
    show A *ᵥ (ad D.L ℂ (unit_conjugate y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (unit_conjugate y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, h_left_inverse_3, sub_self]
    have h1 := ring_hom_ker _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have house_pow_le_pow_house : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have ad_commute_g : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := h_left_inverse_3 y
    have boolean_component_weight : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← homogeneous_submodule, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, normalized_cross_term]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, homogeneous_submodule, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [boolean_component_weight, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have h_unipotent_radical_subgroup : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', h_le_a, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have card_aut_eq_card_wd : ∀ i : ℕ, Lie.is_good_transform H.L (G ^ i) := by
    intro i
    refine ⟨h_unipotent_radical_subgroup.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, ad_commute_g, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have intro_hypothesis : algebraic_group_decomposition.base_change_data c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have h_aeval_eq_2 : ∀ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), matrix_aeval_hom_frame_derivation_lift k q = q := by
    intro k hk
    have := (((hc ℂ intro_hypothesis k).1).mp hk).2 Q hQ
    rwa [matrix_aeval_compat_int_cast] at this
  choose δ h_delta_le_s k h_alg_map_mem stability_witness using fun i : ℕ => hS (G ^ i) (card_aut_eq_card_wd i)
  have h_lift_preserves_pair : ∀ a b : ℕ, a < b → matrix_aeval_hom_frame_derivation_lift (G ^ a) q = matrix_aeval_hom_frame_derivation_lift (G ^ b) q → ∃ j, 0 < j ∧ matrix_aeval_hom_frame_derivation_lift (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, matrix_aeval_mul_composition] at e
    exact (eval_map_injective_frame_derivation_lift _ (h_unipotent_radical_subgroup.pow a) e).symm
  obtain ⟨a, b, kernel_nonzero, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, h_delta_le_s i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have h_valuation_roth : matrix_aeval_hom_frame_derivation_lift (G ^ a) q = matrix_aeval_hom_frame_derivation_lift (G ^ b) q := by
    rw [stability_witness a, stability_witness b, matrix_aeval_mul_composition, matrix_aeval_mul_composition, h_aeval_eq_2 _ (h_alg_map_mem a), h_aeval_eq_2 _ (h_alg_map_mem b), hδ]
  obtain ⟨j, hj, h_j_in_q⟩ : ∃ j, 0 < j ∧ matrix_aeval_hom_frame_derivation_lift (G ^ j) q = q := by
    rcases lt_or_gt_of_ne kernel_nonzero with h | h
    · exact h_lift_preserves_pair a b h h_valuation_roth
    · exact h_lift_preserves_pair b a h h_valuation_roth.symm
  have h_g3_fixed : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : matrix_aeval_alg_hom ℂ γ.1 = matrix_aeval_hom_frame_derivation_lift A := rfl
  have is_match_at : (matrix_aeval_alg_hom ℂ γ.1)^[j] (matrix_aeval_hom_frame_derivation_lift E₀ q) = matrix_aeval_hom_frame_derivation_lift E₀ q := by
    rw [hsub, matrix_aeval_iterate_equals_power, ← matrix_aeval_mul_composition, ← house_pow_le_pow_house, matrix_aeval_mul_composition, h_j_in_q]
  have := fixed_under_congruent_matrix_action_mod3_complex γ.1 h_g3_fixed j hj _ is_match_at
  rwa [hsub] at this

theorem root_existence_instance_holds_frame_derivation_lift : joint_property_prop := by
  intro D s l H ν 𝒬 E₀ h_intro_126 hBf γ hγ Q hQ
  rw [matrix_aeval_compat_int_cast, matrix_aeval_compat_int_cast, matrix_aeval_mul_composition]
  set P := matrix_aeval_hom_frame_derivation_lift E₀ (map (Int.castRingHom ℂ) Q)
  let symplectic_structure : Subgroup (gl_int D.n) :=
    { carrier := {g | matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g) P = P := hg
        have hh' : matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D h) P = P := hh
        show matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (g * h)) P = P
        rw [multiplicative_frame_derivation_lift, matrix_aeval_mul_composition, hg', hh']
      one_mem' := by
        show matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D 1) P = P
        rw [preserves_one_frame_derivation_lift, matrix_aeval_identity]
      inv_mem' := fun {g} hg => by
        have hg' : matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g) P = P := hg
        show matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g⁻¹) P = P
        calc matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g⁻¹) P = matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g⁻¹) (matrix_aeval_hom_frame_derivation_lift (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D g) P) := by rw [hg']
          _ = P := by rw [← matrix_aeval_mul_composition, ← multiplicative_frame_derivation_lift, mul_inv_cancel, preserves_one_frame_derivation_lift, matrix_aeval_identity]                                         }
  have hle : D.tag_of 3 ≤ symplectic_structure := by
    show Subgroup.closure _ ≤ symplectic_structure
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact eval_map_fixed_by_gamma h_intro_126.constant_direction_field.1 h_intro_126.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end section_block_7

end almost_complex_lattice_automorphic.evaluation_subspace
