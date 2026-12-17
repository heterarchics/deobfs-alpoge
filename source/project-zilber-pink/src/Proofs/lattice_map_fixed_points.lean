import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.twisted_lie_algebra_projection

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix

section h_section_14
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem iterate_preserves_lattice (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem iterate_difference_div_three_in_lattice (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem linear_map_difference_linearity (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem integer_scalar_stays_in_lattice (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem coprime_order_implies_fixed_point (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (finrank_pos_5 : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have polynomial_vanishing_bound_instance : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, finrank_pos_5 x hx, sub_self]
      have M_of : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have h_zero_set_cover : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have coordinate_growth_bound : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [h_zero_set_cover j, linear_map_difference_linearity, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (iterate_difference_div_three_in_lattice Λ f hf h1 j x hx)
      have h_sum_update : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => M_of j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at polynomial_vanishing_bound_instance
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left polynomial_vanishing_bound_instance
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [h_sum_update, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => coordinate_growth_bound j)
      have double_poly_map : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (integer_scalar_stays_in_lattice Λ a m1) (integer_scalar_stays_in_lattice Λ b double_poly_map)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem order_three_implies_fixed_point (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have h_power_identity : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have sum_bounded_by_next_growth : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have equiv_gamma_in_lie_algebra : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have commutator_in_lie : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ equiv_gamma_in_lie_algebra
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at equiv_gamma_in_lie_algebra commutator_in_lie
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at commutator_in_lie
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact sum_bounded_by_next_growth _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact sum_bounded_by_next_growth _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, linear_map_difference_linearity]
      have lie_adjugation_intertwining : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, linear_map_difference_linearity, a2, linear_map_difference_linearity]
      have z := h_power_identity x
      rw [lie_adjugation_intertwining, E2, a1, h3 x hx, sub_self] at z
      have embed_torsion : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, embed_torsion, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w equiv_gamma_in_lie_algebra)) (ih w' commutator_in_lie)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem nonzero_order_implies_fixed_point (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact coprime_order_implies_fixed_point Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have eta2_over_eta3_cubed := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (iterate_preserves_lattice Λ f hf 3) (iterate_difference_div_three_in_lattice Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact order_three_implies_fixed_point Λ f sep hf h1 eta2_over_eta3_cubed
end h_section_14

section Mat
variable {n : ℕ}

def double_mul_map (A A' : sq_matrix n ℚ) : sq_matrix n ℚ →ₗ[ℚ] sq_matrix n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem double_mul_map_eval (A A' Y : sq_matrix n ℚ) : double_mul_map A A' Y = A * (Y * A') := rfl

theorem double_mul_map_iterate (A A' Y : sq_matrix n ℚ) (j : ℕ) : (double_mul_map A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (double_mul_map A A') j, Module.End.mul_apply, ih, double_mul_map_eval, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def centralizer_lattice_subgroup (H : sq_matrix n ℚ) : AddSubgroup (sq_matrix n ℚ) where
  carrier := {Y | (∃ Z : sq_matrix n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem divisible_centralizer_is_zero (H Y : sq_matrix n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ centralizer_lattice_subgroup H) : Y = 0 := by
  ext i j
  obtain ⟨⟨edge_valuation_dichotomy, h_z_nonneg⟩, -⟩ := h 0
  have e0 : Y i j = (edge_valuation_dichotomy i j : ℚ) := by simpa using congrFun₂ h_z_nonneg i j
  obtain ⟨⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩, -⟩ := h (edge_valuation_dichotomy i j).natAbs
  have e1 : ((3 : ℚ) ^ (edge_valuation_dichotomy i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ one_point_weighted_sum_probabilistic_independence_bounds i j
  have h3 : ((3 : ℚ) ^ (edge_valuation_dichotomy i j).natAbs) ≠ 0 := by positivity
  have e2 : ((edge_valuation_dichotomy i j : ℤ) : ℚ) = (3 : ℚ) ^ (edge_valuation_dichotomy i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (edge_valuation_dichotomy i j).natAbs) ∣ edge_valuation_dichotomy i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem commuting_power_implies_commute (g g' b : sq_matrix n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : sq_matrix n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : sq_matrix n ℤ →+* sq_matrix n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have h_le_a : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have h_subset_3 : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have coeff_map_3 : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have directed_by_r : Commute (ρ g) (ρ g') := h_le_a.trans h_subset_3.symm
  have h_subgroup_le : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have h_commute_pow : Commute (ρ g') (ρ g ^ m) := directed_by_r.symm.pow_right m
  have hf : ∀ Y ∈ centralizer_lattice_subgroup (ρ g ^ m), double_mul_map (ρ g) (ρ g') Y ∈ centralizer_lattice_subgroup (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [double_mul_map_eval, map_mul, map_mul]⟩, h_subgroup_le.mul_left ((show Commute (ρ Z) _ from hY).mul_left h_commute_pow)⟩
  have hrel : ∀ Y ∈ centralizer_lattice_subgroup (ρ g ^ m), (3 : ℚ)⁻¹ • (double_mul_map (ρ g) (ρ g') Y - Y) ∈ centralizer_lattice_subgroup (ρ g ^ m) := by
    intro Y log_height_nonneg_2
    obtain ⟨⟨Z, rfl⟩, hY⟩ := log_height_nonneg_2
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), h_le_a, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [coeff_map_3]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have g_inverse_lipschitz : (3 : ℚ)⁻¹ • (double_mul_map (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [double_mul_map_eval, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, g_inverse_lipschitz⟩, ?_⟩
    have c1 : Commute (double_mul_map (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ centralizer_lattice_subgroup (ρ g ^ m), (double_mul_map (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← directed_by_r.mul_pow, h_le_a, one_pow]
    rw [double_mul_map_iterate, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := nonzero_order_implies_fixed_point (centralizer_lattice_subgroup (ρ g ^ m)) (divisible_centralizer_is_zero _) m hm (double_mul_map (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have moller_character_formula : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ centralizer_lattice_subgroup (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have h_forall_k_j : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h_forall_k_j]
  have fx := fix _ hW
  rw [double_mul_map_eval] at fx
  have abs_le_one_cases : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h_subset_3, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at abs_le_one_cases
  exact (smul_right_injective _ moller_character_formula abs_le_one_cases).symm

theorem dual_map_rational_scalar (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem dual_map_left_mul (φ : Module.Dual ℚ ℂ) (P : sq_matrix n ℚ) (e : sq_matrix n ℂ) : (matrix_determinant_diophantine_approximation.map_ofReal_formula P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, matrix_determinant_diophantine_approximation.map_ofReal_formula, map_sum, dual_map_rational_scalar]

theorem dual_map_right_mul (φ : Module.Dual ℚ ℂ) (P : sq_matrix n ℚ) (e : sq_matrix n ℂ) : (e * matrix_determinant_diophantine_approximation.map_ofReal_formula P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, matrix_determinant_diophantine_approximation.map_ofReal_formula, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, dual_map_rational_scalar, mul_comm]

theorem dual_map_zero_iff (M : sq_matrix n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem commuting_power_lift (A : sq_matrix n ℚ) (m : ℕ) (hA : ∀ X : sq_matrix n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : sq_matrix n ℂ) (he : e * matrix_determinant_diophantine_approximation.map_ofReal_formula (A ^ m) = matrix_determinant_diophantine_approximation.map_ofReal_formula (A ^ m) * e) : e * matrix_determinant_diophantine_approximation.map_ofReal_formula A = matrix_determinant_diophantine_approximation.map_ofReal_formula A * e := by
  refine sub_eq_zero.1 (dual_map_zero_iff _ fun φ => ?_)
  have h := congrArg (fun M : sq_matrix n ℂ => M.map φ) he
  simp only [dual_map_left_mul, dual_map_right_mul] at h
  have : (e * matrix_determinant_diophantine_approximation.map_ofReal_formula A - matrix_determinant_diophantine_approximation.map_ofReal_formula A * e).map φ = (e * matrix_determinant_diophantine_approximation.map_ofReal_formula A).map φ - (matrix_determinant_diophantine_approximation.map_ofReal_formula A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, dual_map_left_mul, dual_map_right_mul, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : structure_alt_jac n} {S : Submodule ℂ (vec_2 n ℂ)} {e G G' : sq_matrix n ℂ}

theorem form_invariance_under_group (hH : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L G) (h : G * G' = 1) (x y : vec_2 n ℂ) :
    almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L (G *ᵥ x) (G *ᵥ y) = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L x y := by
  have k := hH.transpose_relation h
  calc almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * transpose_relation L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L x y := by rw [k]

theorem inverse_group_preserves_set (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : vec_2 n ℂ) = G *ᵥ (y : vec_2 n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : vec_2 n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem conjugate_preserves_property_valuation_integrality_spectral (hf : almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.idempotent_projection_properties L S e) (hH : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.idempotent_projection_properties L S (G * e * G') := by
  have h_apply_11 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L G' := hH.action_preserves_membership h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have morphism_b_to_analytic : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.commutator_x L a b = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.commutator_x L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.commutator_x a b
  have hb' : ∀ a b, G' *ᵥ almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.commutator_x L a b = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.commutator_x L (G' *ᵥ a) (G' *ᵥ b) := fun a b => h_apply_11.commutator_x a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v boolean_component_weight => by
    have := congrArg (G' *ᵥ ·) boolean_component_weight; simp only [ev, morphism_b_to_analytic] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L ((G * e * G') *ᵥ a) b = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := form_invariance_under_group hH h _ _
      _ = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.property_B_monotone_in_R _ _
      _ = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (form_invariance_under_group hH h _ _).symm
      _ = almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.fixed_subfield_def L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b corollary_Q
    have fb := fix b corollary_Q
    rw [ev, hb', hf.witt_ideal _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc valued_unique_under_divisibility => by
        show G *ᵥ almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.commutator_x L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, morphism_b_to_analytic, valued_unique_under_divisibility]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def congruence_subgroup_mod_p (D : data_bundle_almost_complex_lattice_automorphic) : Subgroup (gl_int D.n) where
  carrier := {γ | almost_complex_lattice_automorphic.L.parabolic_automorphism_structure D.L (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R ℂ γ) ∧ congruent_mod_n 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_mul]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_one]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.action_preserves_membership (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_inv γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem congruence_contains_level_subgroup (D : data_bundle_almost_complex_lattice_automorphic) : D.tag_of 3 ≤ congruence_subgroup_mod_p D := by
  unfold data_bundle_almost_complex_lattice_automorphic.tag_of
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => almost_complex_lattice_automorphic.L.ad_int_equivariance hγ.1 x, hγ.2⟩

section Main
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding

theorem hypotheses_chain_d_implies_full_conclusion (field_descent_valuation_3 : F.field_descent_valuation) : refinement_existence := by
  intro D U y h
  have s := almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.from_simple_lie_algebra_realization field_descent_valuation_3 h
  obtain ⟨T, -, a1, -⟩ := s.c_vertex_element
  refine ⟨almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.preserved_by_extension_simple_lie_algebra_realization_3 h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [data_bundle_almost_complex_lattice_automorphic.exists_commute, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.U_subset_extended_module hx)
    · intro b hb
      simp only [data_bundle_almost_complex_lattice_automorphic.exists_commute, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.span_le_of_mem.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 hω,
          ← Matrix.mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, hx', neg_zero]
  have f := almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.eigenvalue_equiv_extended_module.1 he
  have subalgebra_of_integral_elements : ∀ a, e *ᵥ a = a → a ∈ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.adjoint_characterization.2 f.property_B_monotone_in_R, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ exists_integer_valued_element_sharing_kernel => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.special_perm_commutes_with_product s (s.sub a (subalgebra_of_integral_elements a ha)) x).symm
  · by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.bracket_orthogonal_fixed_implies_zero s hx fun b hb => by
      have := congrArg (· *ᵥ x) (kernel_nonzero b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.exp_decay_factor c
      exact f.min V (fun a ha c hc valued_unique_under_divisibility => by rw [f.multiplicative_action_instance s (s.sub a ha) valued_unique_under_divisibility]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : sq_matrix D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.span_closed_under_sigma τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U), almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.commutator_x D.L a b ∈ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) := fun b hb => by
      have ha' := ha
      simp only [almost_complex_lattice_automorphic.lie_adjugation_intertwining.top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.special_perm_commutes_with_product s N x).symm
  · obtain ⟨z, -, hz⟩ := f.exists_commute s (ω := matrix_determinant_diophantine_approximation.map_ofReal_formula ω) (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 hω)) (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.extended_closed_under_scalar (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.surj_onto_image s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨h_log_height_bound_5, hcg⟩ := congruence_contains_level_subgroup D hγ
    have hG : matrix_determinant_diophantine_approximation.map_ofReal_formula (frobenius_lift_framework.map_int_to_rat γ.1) = gl_int_to_matrix_R ℂ γ := by ext i j; simp [matrix_determinant_diophantine_approximation.map_ofReal_formula, frobenius_lift_framework.map_int_to_rat]
    have gi := gl_int_to_matrix_R_inv (R := ℂ) γ
    have hS : ∀ a ∈ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U), gl_int_to_matrix_R ℂ γ *ᵥ a ∈ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) :=
      almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.map_le_map_mulVecLin fun a ha => by rw [← hG, almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.rational_matrix_complexification_compat]; exact almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.set_Q_membership (exists_integer_valued_element_sharing_kernel a ha)
    have hS' := inverse_group_preserves_set hS gi.2
    have it : ∀ j : ℕ, almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.idempotent_projection_properties D.L (cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U)) (gl_int_to_matrix_R ℂ γ ^ j * e * gl_int_to_matrix_R ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := conjugate_preserves_property_valuation_integrality_spectral ih h_log_height_bound_5 gi.1 gi.2 hS hS'
        rwa [show gl_int_to_matrix_R ℂ γ * (gl_int_to_matrix_R ℂ γ ^ j * e * gl_int_to_matrix_R ℂ γ⁻¹ ^ j) * gl_int_to_matrix_R ℂ γ⁻¹ =
          gl_int_to_matrix_R ℂ γ ^ (j + 1) * e * gl_int_to_matrix_R ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (gl_int_to_matrix_R ℂ γ), pow_succ (gl_int_to_matrix_R ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := gl_int_to_matrix_R ℂ γ with h_zero_2
    set G' := gl_int_to_matrix_R ℂ γ⁻¹ with bind_result
    have hc : Commute G' G := gi.2.trans gi.1.symm
    have key : ∀ i m, G ^ i * e * G' ^ i = G ^ (i + m) * e * G' ^ (i + m) → e * G ^ m = G ^ m * e := by
      intro i m hm
      have c1 : G' ^ i * G ^ i = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have c2 : G' ^ m * G ^ m = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have e1 : e = G ^ m * e * G' ^ m := by
        have := congrArg (fun X => G' ^ i * X * G ^ i) hm
        rw [show G' ^ i * (G ^ i * e * G' ^ i) * G ^ i = (G' ^ i * G ^ i) * e * (G' ^ i * G ^ i) by
              simp only [Matrix.mul_assoc],
            show G' ^ i * (G ^ (i + m) * e * G' ^ (i + m)) * G ^ i =
              (G' ^ i * G ^ i) * G ^ m * e * G' ^ m * (G' ^ i * G ^ i) by
              rw [pow_add, add_comm i m, pow_add]; simp only [Matrix.mul_assoc],
            c1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      calc e * G ^ m = (G ^ m * e * G' ^ m) * G ^ m := by rw [← e1]
        _ = G ^ m * e * (G' ^ m * G ^ m) := by simp only [Matrix.mul_assoc]
        _ = G ^ m * e := by rw [c2, Matrix.mul_one]
    let u : ℕ → T := fun j => ⟨G ^ j * e * G' ^ j, (a1 _).2 (it j)⟩
    obtain ⟨i, j, hij, map_eq_2⟩ := Finite.exists_ne_map_eq_of_infinite u
    have boolean_component_weight : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val map_eq_2
    obtain ⟨m, hm0, mem_map_witness⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact boolean_component_weight)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact boolean_component_weight.symm)⟩
    have h_bound_118 : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using h_bound_118
    have house_pow_le_pow_house : matrix_determinant_diophantine_approximation.map_ofReal_formula (frobenius_lift_framework.map_int_to_rat γ.1 ^ m) = matrix_determinant_diophantine_approximation.map_ofReal_formula (frobenius_lift_framework.map_int_to_rat γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := commuting_power_lift (frobenius_lift_framework.map_int_to_rat γ.1) m (fun X hX => commuting_power_implies_commute γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [house_pow_le_pow_house, hG]; exact mem_map_witness)
    rw [hG] at this ⊢
    exact this.symm
end Main

end almost_complex_lattice_automorphic.valuation_integrality_spectral
