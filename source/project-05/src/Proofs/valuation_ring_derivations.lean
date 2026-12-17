module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace valuation_derivation_jacobian

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem mem_projective_line (hb : independent_pair_structure O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem valuation_ring_contains_b (hb : independent_pair_structure O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem unit_valuation_inverse_in_ring {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem valuation_mul_max_ideal {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def derivation_stable_subalgebra (hb : independent_pair_structure O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using mem_projective_line O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem aeval_closed_in_subalgebra (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem aeval_factorization_under_valuation (ha : O.valuation a < 1) (hb : independent_pair_structure O b) (D : Derivation ℚ M M) (algebra_map_prod : D a ∈ O)
    (h_param_power_bound : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have h_aeval_integral : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ derivation_stable_subalgebra O hb D :=
    aeval_closed_in_subalgebra _ (show a ∈ derivation_stable_subalgebra O hb D from ⟨h_aeval_integral, algebra_map_prod⟩)
      (show b ∈ derivation_stable_subalgebra O hb D from ⟨valuation_ring_contains_b O hb, h_param_power_bound⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using valuation_mul_max_ideal ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, h_dual_deriv_2, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, h_dual_deriv_2, by rw [map_mul, h]; simp; ring⟩

theorem derivation_log_rule_valuation_derivation_jacobian (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have house_pow_le_pow_house : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, house_pow_le_pow_house, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_quotient_in_valuation_subring (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : independent_pair_structure O b) (D : Derivation ℚ M M)
    (algebra_map_prod : D a / a ∈ O) (h_param_power_bound : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have h_aeval_integral : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have h_eval_divisibility : D a ∈ O := by simpa [ha0] using mul_mem algebra_map_prod h_aeval_integral
  have coefficients_realizable_as_mvpolynomials : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases aeval_factorization_under_valuation ha hb D h_eval_divisibility h_param_power_bound P with h | ⟨t, u, hu, h_dual_deriv_2, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, derivation_log_rule_valuation_derivation_jacobian D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) algebra_map_prod) (mul_mem h_dual_deriv_2 (unit_valuation_inverse_in_ring O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (coefficients_realizable_as_mvpolynomials r hr).resolve_left hr0
  have h2 := (coefficients_realizable_as_mvpolynomials s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem derivation_vanishes_on_generated_algebra (D : Derivation ℚ M M) (algebra_map_prod : D a = 0) (h_param_power_bound : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have coefficients_realizable_as_mvpolynomials : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [algebra_map_prod, h_param_power_bound]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, coefficients_realizable_as_mvpolynomials r hr, coefficients_realizable_as_mvpolynomials s hs]
  simp

theorem derivation_zero_on_pair (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (algebra_map_prod : D a = 0) (h_param_power_bound : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [derivation_vanishes_on_generated_algebra D algebra_map_prod h_param_power_bound _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem jacobian_nonzero_under_algebraicity (P : integral_data M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.wronskian_bracket a b ≠ 0 := by
  intro left_kernel_of_one_minus_eps
  unfold integral_data.wronskian_bracket at left_kernel_of_one_minus_eps
  obtain ⟨h1x, one_sub_y_ne_zero, h_d2_x_zero, h_two_y_is_unit⟩ := P.dual
  have hE := derivation_zero_on_pair halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination left_kernel_of_one_minus_eps)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [one_sub_y_ne_zero, h_two_y_is_unit] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, h_d2_x_zero] using hE P.x
  have hF := derivation_zero_on_pair halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have imaginary_part_inequality : P.D₁ a = 0 := by simpa [one_sub_y_ne_zero, h_two_y_is_unit] using hF P.y
  have h := derivation_zero_on_pair halg P.D₁ imaginary_part_inequality hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def derivation_from_jacobian_a (P : integral_data M) (a b : M) : Derivation ℚ M M :=
  (a / P.wronskian_bracket a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def derivation_from_jacobian_b (P : integral_data M) (a b : M) : Derivation ℚ M M :=
  (P.wronskian_bracket a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem derivation_jacobian_a_eval (P : integral_data M) (w : M) :
    derivation_from_jacobian_a P a b w = a / P.wronskian_bracket a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [derivation_from_jacobian_a]

theorem derivation_jacobian_b_eval (P : integral_data M) (w : M) :
    derivation_from_jacobian_b P a b w = (P.wronskian_bracket a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [derivation_from_jacobian_b]

theorem jacobian_ratio_identity (P : integral_data M) (ha : a ≠ 0) (left_kernel_of_one_minus_eps : P.wronskian_bracket a b ≠ 0) (s t : M) :
    P.wronskian_bracket s t / (s * t) = P.wronskian_bracket a b / a * (derivation_from_jacobian_a P a b s / s * (derivation_from_jacobian_b P a b t / t) -
      derivation_from_jacobian_b P a b s / s * (derivation_from_jacobian_a P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [derivation_jacobian_a_eval, derivation_jacobian_a_eval, derivation_jacobian_b_eval, derivation_jacobian_b_eval]
  unfold integral_data.wronskian_bracket at left_kernel_of_one_minus_eps ⊢
  field_simp
  ring

end Jacobian

theorem algebraic_transfer_to_algebraic_closure {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have is_unit_preserved_under_ring_map : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← is_unit_preserved_under_ring_map]
  obtain ⟨p, hp0, h_submodule_pow_le⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at h_submodule_pow_le
  convert h_submodule_pow_le using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end valuation_derivation_jacobian

open valuation_derivation_jacobian in
theorem main_theorem_27 : valuation_derivation_jacobian := by
  intro hLog h_inj_result h_fast_growing K _ _ P O hfin log_height_division_bound
  obtain ⟨hO, z, hz⟩ := log_height_division_bound
  obtain ⟨π, pi_ne_zero_2, h_level_bound_2, h_val_lt_one_div, halg⟩ := h_fast_growing K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := h_inj_result K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have h_generic : independent_pair_structure O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have valuation_lt_one : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 h_level_bound_2
  have h_not_in_sq : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 pi_ne_zero_2
  have h_algebraic_independence := algebraic_transfer_to_algebraic_closure halg
  have det_ratio_eq : ∀ u v, P'.wronskian_bracket (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.wronskian_bracket u v) := by
    intro u v
    simp only [integral_data.wronskian_bracket, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := jacobian_nonzero_under_algebraicity P' h_algebraic_independence
  have left_kernel_of_one_minus_eps : P.wronskian_bracket π z ≠ 0 := fun h => hJ' (by rw [det_ratio_eq, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 h_level_bound_2.le, z, valuation_ring_contains_b O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, derivation_from_jacobian_a P' a b g / g ∈ O' := by
    refine derivation_quotient_in_valuation_subring valuation_lt_one h_not_in_sq h_generic _ ?_ ?_
    · rw [derivation_jacobian_a_eval, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.wronskian_bracket a b by
        unfold integral_data.wronskian_bracket; ring, div_mul_cancel₀ _ hJ', div_self h_not_in_sq]
      exact one_mem O'
    · rw [derivation_jacobian_a_eval, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, derivation_from_jacobian_b P' a b g / g ∈ O' := by
    refine derivation_quotient_in_valuation_subring valuation_lt_one h_not_in_sq h_generic _ ?_ ?_
    · rw [derivation_jacobian_b_eval, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [derivation_jacobian_b_eval, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.wronskian_bracket a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, derivation_from_jacobian_a P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (mem_projective_line O' h_generic) hA s (h_algebraic_independence s)
  have h2 : ∀ s, derivation_from_jacobian_b P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (mem_projective_line O' h_generic) hB s (h_algebraic_independence s)
  set m := ∑ i, c i * (derivation_from_jacobian_a P' a b (u i) / u i * (derivation_from_jacobian_b P' a b (v i) / v i) -
    derivation_from_jacobian_b P' a b (u i) / u i * (derivation_from_jacobian_a P' a b (v i) / v i)) with hm
  have h_max_ideal_prop : algebraMap K _ φ = P'.wronskian_bracket a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [jacobian_ratio_identity P' h_not_in_sq hJ']
    ring
  have alg_hom_result : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    valuation_mul_max_ideal (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.wronskian_bracket π z) = m := by
    rw [map_div₀, map_mul, ← det_ratio_eq, ← ha, ← hb, h_max_ideal_prop]
    field_simp
  have h_j_bound_5 : O.valuation (φ * π / P.wronskian_bracket π z) < 1 := (hlt _).1 (hm' ▸ alg_hom_result)
  have hc' := h_val_lt_one_div _ h_j_bound_5
  refine ⟨φ / P.wronskian_bracket π z, ?_, (div_mul_cancel₀ φ left_kernel_of_one_minus_eps).symm⟩
  rwa [show φ * π / P.wronskian_bracket π z / π = φ / P.wronskian_bracket π z by field_simp] at hc'

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
