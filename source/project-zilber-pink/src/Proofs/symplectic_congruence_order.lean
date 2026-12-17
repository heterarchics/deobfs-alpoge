import Proofs.gauss_sum_multiplicativity_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence

theorem unit_matrix_order_mod_prime {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have g_inverse_lipschitz := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at g_inverse_lipschitz
  exact ⟨m, hm, g_inverse_lipschitz⟩

def automorphic_data_structure_automorphic_equivariance_bounds (K : ℕ) (h : matrix_over g ℤ) : Prop := approx_mod_integer K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def main_structure_valuation_subgroup_factorization (K : ℕ) (v : indexed_function g ℤ) (h : matrix_over g ℤ) : Prop :=
  ∀ A B, approx_mod_integer K (h * A) (B * h) → approx_mod_integer K (h * primrec_fst_of_tuple v A) (primrec_fst_of_tuple v B * h)

theorem symplectic_matrix_two_sided_inverse {K : ℕ} {h : matrix_over g ℤ} (s : automorphic_data_structure_automorphic_equivariance_bounds K h) : ∃ h', gamma_existence_2 K h' * gamma_existence_2 K h = 1 ∧ gamma_existence_2 K h * gamma_existence_2 K h' = 1 := by
  have : gamma_existence_2 K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * gamma_existence_2 K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, poly_q.equiv_mod_iff_map_eq.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem unit_power_preservation {K : ℕ} {h : matrix_over g ℤ} (s : automorphic_data_structure_automorphic_equivariance_bounds K h) (n : ℕ) : automorphic_data_structure_automorphic_equivariance_bounds K (h ^ n) := by
  induction n with
  | zero => simpa [automorphic_data_structure_automorphic_equivariance_bounds] using mod_equiv_refl K _
  | succ n ih =>
    have := mod_equiv_trans (matrix_congruence_mul_transitivity (matrix_congruence_mul_transitivity (mod_equiv_refl K hᵀ) ih) (mod_equiv_refl K h)) s
    rw [automorphic_data_structure_automorphic_equivariance_bounds, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem congruence_substitution {K : ℕ} {v : indexed_function g ℤ} {h h' : matrix_over g ℤ} (c : approx_mod_integer K h h') (m : main_structure_valuation_subgroup_factorization K v h) : main_structure_valuation_subgroup_factorization K v h' := by
  simp only [main_structure_valuation_subgroup_factorization, poly_q.equiv_mod_iff_map_eq, map_mul] at *
  rwa [← c]
theorem divisibility_power_preservation {K : ℕ} {v : indexed_function g ℤ} {h : matrix_over g ℤ} (s : automorphic_data_structure_automorphic_equivariance_bounds K h) (m : main_structure_valuation_subgroup_factorization K v h) (n : ℕ) : main_structure_valuation_subgroup_factorization K v (h ^ n) := by
  obtain ⟨h', i_two_ge_one, inv_gamma_mul_eq_one⟩ := symplectic_matrix_two_sided_inverse s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact congruence_preserved_under v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [poly_q.equiv_mod_iff_map_eq, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (gamma_existence_2 K h'), i_two_ge_one, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, inv_gamma_mul_eq_one, mul_one]
theorem lin_map_add (v : indexed_function g ℤ) (A B : matrix_over g ℤ) (e : ℤ) : primrec_fst_of_tuple v (A + e • B) = primrec_fst_of_tuple v A + e • primrec_fst_of_tuple v B := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem lin_map_commutator (x A : matrix_over g ℤ) : primrec_fst_of_tuple (commutator_kronecker x) A = x * A - A * x := by
  have k : ∀ a b : matrix_over g ℤ, primrec_fst_of_tuple (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [primrec_fst_of_tuple, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have matrix_right_inverse := k x 1
  have matrix_left_inverse := k 1 x
  rw [transpose_one, mul_one] at matrix_right_inverse
  rw [one_mul] at matrix_left_inverse
  rw [← matrix_right_inverse, ← matrix_left_inverse]
  ext i j
  simp only [primrec_fst_of_tuple, commutator_kronecker, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem linear_combination_of_evaluations {l : ℕ} (p_adic_prime_nonzero : 0 < l) {P Q X Y : matrix_over g ℤ} (c : approx_mod_integer (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : p_adic_valuation_bound_spectral_decomposition_core l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem unit_congruence_divisibility {l : ℕ} (p_adic_prime_nonzero : 0 < l) {v : indexed_function g ℤ} {N : matrix_over g ℤ} (s : automorphic_data_structure_automorphic_equivariance_bounds (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : main_structure_valuation_subgroup_factorization (2 * l * l) v (1 + (2 * l : ℤ) • N)) : nilpotent_triple l v N := by
  refine ⟨linear_combination_of_evaluations p_adic_prime_nonzero s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, congruence_implies_entrywise_divisibility fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [lin_map_mul_composition, lin_map_mul_composition, lin_map_commutator, lin_map_commutator]
    refine linear_combination_of_evaluations p_adic_prime_nonzero this (Y := -(primrec_fst_of_tuple v (N * A - A * N) * N)) ?_
    rw [lin_map_add]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem algebraic_iterate_valuation_bound {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem iterate_eigenvector_formula {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem to_witness {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {l : ℕ} (lp : l.Prime)
    (smul_linear_map : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (cayley_transform_lie_construction : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (zero_pos_def : 0 < D) (boolean_component_weight : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd zero_pos_def.ne' l lp.ne_one
  have perm_cond_apply : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t perm_cond_apply
  have height_zero_real : r ≠ 0 := by rintro rfl; exact t0 (zero_pow perm_cond_apply.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ height_zero_real).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have double_poly_map : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have mu_is_nonzero : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at double_poly_map
  have V_intersect_E_trivial : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, smul_linear_map, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [height_zero_real]), ← pow_left_inj₀ zero_le' zero_le' perm_cond_apply.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, boolean_component_weight, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have i_two_ge_one := (algebraic_iterate_valuation_bound h ((cayley_transform_lie_construction.pow s).mul ((ta.of_pow perm_cond_apply).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU i_two_ge_one
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, iterate_eigenvector_formula (root_of_unity_fixed_by_ring_aut h V_intersect_E_trivial double_poly_map) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at i_two_ge_one
  have inv_gamma_mul_eq_one := root_of_unity_close_to_one_is_one O.valuation V_intersect_E_trivial (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, double_poly_map, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) i_two_ge_one
  rw [div_eq_one_iff_eq (by simp [mu_is_nonzero])] at inv_gamma_mul_eq_one
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) double_poly_map ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ mu_is_nonzero, div_eq_one_iff_eq (zpow_ne_zero _ mu_is_nonzero), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← inv_gamma_mul_eq_one]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
