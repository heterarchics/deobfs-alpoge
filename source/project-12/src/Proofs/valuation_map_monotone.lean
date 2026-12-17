import Proofs.valuation_tree_structure

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open bounded_height_framework.derivation_valuation_complex
open Classical

namespace valuation_map_elliptic_points

open Polynomial IntermediateField Module

def lex_zero_snd_add_hom : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun a := toLex ((ofLex a).1, 0)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((ofLex a).1 + (ofLex b).1, (0 : ℤ)) = toLex ((ofLex a).1, (0 : ℤ)) + toLex ((ofLex b).1, (0 : ℤ))
    rfl

def S_bound : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_zero_snd_add_hom)

theorem valuation_map_unfold (m : Multiplicative (ℝ ×ₗ ℤ)) :
    S_bound (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem valuation_map_is_monotone : Monotone S_bound := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [valuation_map_unfold, valuation_map_unfold, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
        Prod.Lex.toLex_le_toLex]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, le_rfl⟩

theorem valuation_map_preserves_first_component (γ : Γ) : log_cubed_bound (S_bound γ) = log_cubed_bound γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [log_cubed_bound, valuation_map_unfold]

theorem valuation_map_kills_second_component (γ : Γ) : valuation_int_part (S_bound γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [valuation_int_part]
  | coe m => simp [valuation_int_part, valuation_map_unfold]

theorem valuation_map_eq_zero_iff (γ : Γ) : S_bound γ = 0 ↔ γ = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp
  | coe m => simp [valuation_map_unfold]

theorem valuation_map_congruence {γ γ' : Γ} (h0 : γ = 0 ↔ γ' = 0) (h : log_cubed_bound γ = log_cubed_bound γ') : S_bound γ = S_bound γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => rw [show γ' = 0 from h0.1 rfl]
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd (h0.2 rfl) (by simp)
    | coe n =>
      simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
      rw [valuation_map_unfold, valuation_map_unfold, h]

def valuation_composed_map {F : Type} [Field F] (w : Valuation F Γ) : Valuation F Γ := w.map S_bound valuation_map_is_monotone

theorem valuation_composed_map_unfold {F : Type} [Field F] (w : Valuation F Γ) (g : F) : valuation_composed_map w g = S_bound (w g) := rfl

theorem valuation_composed_map_preserves_first_component {F : Type} [Field F] (w : Valuation F Γ) (g : F) : log_cubed_bound (valuation_composed_map w g) = log_cubed_bound (w g) :=
  valuation_map_preserves_first_component _

theorem valuation_composed_map_kills_second_component {F : Type} [Field F] (w : Valuation F Γ) (g : F) : valuation_int_part (valuation_composed_map w g) = 0 :=
  valuation_map_kills_second_component _

theorem valuation_composed_map_congruence {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (h0 : a = 0 ↔ b = 0)
    (h : log_cubed_bound (w a) = log_cubed_bound (w b)) : valuation_composed_map w a = valuation_composed_map w b := by
  rw [valuation_composed_map_unfold, valuation_composed_map_unfold]
  exact valuation_map_congruence (by simpa using h0) h

theorem valuation_eq_of_composed_eq {F : Type} [Field F] (w w' : Valuation F Γ) (h : ∀ g, log_cubed_bound (w g) = log_cubed_bound (w' g)) :
    valuation_composed_map w = valuation_composed_map w' := by
  ext g
  rw [valuation_composed_map_unfold, valuation_composed_map_unfold]
  exact valuation_map_congruence (by simp) (h g)

theorem derived_val_lt_one_of_neg {F : Type} [Field F] (w : Valuation F Γ) {g : F} (h : log_cubed_bound (w g) < 0) :
    valuation_composed_map w g < 1 := by
  rw [valuation_composed_map_unfold]
  have hg : w g ≠ 0 := by
    intro h0; rw [h0] at h; simp [log_cubed_bound] at h
  induction hγ : w g using WithZero.recZeroCoe with
  | zero => exact absurd hγ hg
  | coe m =>
    rw [hγ] at h
    simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
    rw [valuation_map_unfold, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl h

theorem derived_val_preserves_property {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence p w δ) : approximation_sequence p (valuation_composed_map w) δ := by
  have hm := valuation_map_is_monotone
  refine ⟨fun g h' => ?_, fun g h' => ?_, ?_⟩
  · simp only [valuation_composed_map_unfold]
    rw [← hm.map_max, ← map_mul]
    exact hm (h.add g h')
  · simp only [valuation_composed_map_unfold]
    rw [← map_mul, ← map_mul]
    exact hm (h.mul g h')
  · simp only [valuation_composed_map_unfold]
    rw [← map_mul]
    exact hm h.prime

def padic_elliptic_curve_points {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type :=
  {P : PadicAlgCl p × PadicAlgCl p // P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1}

theorem norm_lt_one_transitive {p : ℕ} [Fact p.Prime] {a b c : PadicAlgCl p} (h : ‖a - b‖ < 1)
    (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact lt_of_le_of_lt this (max_lt h h')

def padic_elliptic_curve_setoid {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Setoid (padic_elliptic_curve_points α) where
  r P Q := ‖P.1.1 - Q.1.1‖ < 1 ∧ ‖P.1.2 - Q.1.2‖ < 1
  iseqv := ⟨fun P => by simp, fun h => ⟨by rw [norm_sub_rev]; exact h.1, by rw [norm_sub_rev]; exact h.2⟩,
    fun h h' => ⟨norm_lt_one_transitive h.1 h'.1, norm_lt_one_transitive h.2 h'.2⟩⟩

abbrev main_hypothesis_structure_valuation_geometric_conditions_2 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Type := Option (Quotient (padic_elliptic_curve_setoid α))

def rep {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} (q : Quotient (padic_elliptic_curve_setoid α)) : PadicAlgCl p × PadicAlgCl p :=
  q.out.1

def elliptic_curve_x_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : main_hypothesis_structure_valuation_geometric_conditions_2 α → F
  | none => x / y
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then x - algebraMap (PadicAlgCl p) F (rep q).1
      else y - algebraMap (PadicAlgCl p) F (rep q).2

def elliptic_curve_y_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {α : PadicAlgCl p}
    (x y : F) : main_hypothesis_structure_valuation_geometric_conditions_2 α → F
  | none => y⁻¹
  | some q => if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then y - algebraMap (PadicAlgCl p) F (rep q).2
      else x - algebraMap (PadicAlgCl p) F (rep q).1

def elliptic_curve_polynomial_map {p : ℕ} [Fact p.Prime] {α : PadicAlgCl p} : main_hypothesis_structure_valuation_geometric_conditions_2 α → MvPolynomial (Fin 3) (PadicAlgCl p)
  | none => MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2
  | some q =>
    if ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 then
      MvPolynomial.C (-(2 * (rep q).2 + α * (rep q).1 + 1)⁻¹) *
        (MvPolynomial.C (α * (rep q).2 - 3 * (rep q).1 ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)
    else
      MvPolynomial.C (-(α * (rep q).2 - 3 * (rep q).1 ^ 2)⁻¹) *
        (MvPolynomial.C (2 * (rep q).2 + α * (rep q).1 + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * (rep q).1) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)

theorem no_solution_cubic_elliptic_eq {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 2 + (C α * X + 1) * P * Q = X ^ 3 * Q ^ 2) : False := by
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 2 * Q.natDegree + 3 := by
    rw [natDegree_X_pow_mul _ (pow_ne_zero _ hQ), natDegree_pow]
  have hL : (C α * X + 1 : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : ((C α * X + 1) * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X + 1) (q := P)
      omega)
  by_cases hPQ : Q.natDegree + 2 ≤ P.natDegree
  · have hP2 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_add_eq_left_of_natDegree_lt (p := P ^ 2) (q := (C α * X + 1) * P * Q)
      (by omega)
    rw [h, hR, hP2] at h1
    omega
  · have h1 : (P ^ 2 + (C α * X + 1) * P * Q).natDegree ≤ 2 * Q.natDegree + 2 :=
      natDegree_add_le_of_degree_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega))
    rw [h, hR] at h1
    omega

theorem no_solution_cubic_elliptic_eq_alt {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ 3 - C α * X * P * Q ^ 2 = (X ^ 2 + X) * Q ^ 3) : False := by
  have h2 : (X ^ 2 + X : K[X]).natDegree = 2 := by compute_degree!
  have hR : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 3 * Q.natDegree + 2 := by
    rw [natDegree_mul (by intro h0; rw [h0] at h2; simp at h2) (pow_ne_zero _ hQ), h2,
      natDegree_pow]
    omega
  have hL : (C α * X : K[X]).natDegree ≤ 1 := by compute_degree
  have hM : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree :=
    natDegree_mul_le.trans (by
      have := natDegree_mul_le (p := C α * X) (q := P)
      have := natDegree_pow_le (p := Q) (n := 2)
      omega)
  by_cases hPQ : Q.natDegree + 1 ≤ P.natDegree
  · have h_theta : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
    have h1 := natDegree_sub_eq_left_of_natDegree_lt (p := P ^ 3) (q := C α * X * P * Q ^ 2)
      (by omega)
    rw [h, hR, h_theta] at h1
    omega
  · have h1 : (P ^ 3 - C α * X * P * Q ^ 2).natDegree ≤ 3 * Q.natDegree + 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_pow_le.trans (by omega)) (hM.trans (by omega)))
    rw [h, hR] at h1
    omega

theorem adjoin_element_rational_form {K F : Type} [Field K] [Field F] [Algebra K F] (u ρ : F)
    (hρ : ρ ∈ K⟮u⟯) : ∃ P Q : K[X], Q ≠ 0 ∧ aeval u Q ≠ 0 ∧ ρ = aeval u P / aeval u Q := by
  obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_simple_iff K ρ).1 hρ
  by_cases hQ : aeval u Q = 0
  · exact ⟨0, 1, one_ne_zero, by simp, by rw [h, hQ]; simp⟩
  · exact ⟨P, Q, by rintro rfl; simp at hQ, hQ, h⟩

theorem alg_closed_algebraic_map {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {y : F} (hy : IsAlgebraic K y) : ∃ c : K, algebraMap K F c = y :=
  minpoly.mem_range_of_degree_eq_one K y
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hy.isIntegral))

theorem finrank_adjoin_tower {K F : Type} [Field K] [Field F] [Algebra K F] (u v : F)
    (h : K⟮u, v⟯ = ⊤) : finrank K⟮u⟯ F = finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) := by
  have h' : IntermediateField.adjoin K⟮u⟯ {v} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, h]
  rw [h', IntermediateField.finrank_top']

theorem adjoin_degree_two_from_cubic_relation {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : v ^ 2 + algebraMap K F α * u * v + v = u ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 2 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 2 + C (algebraMap K K⟮u⟯ α * g + 1) * X - C (g ^ 3) with hq
  have bounded_integral_power_and_root : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, eval2_homogeneous_scaling_compatible_embedding_lifting, hgu]
    linear_combination he
  have h_nat_degree_bound : q.Monic := by rw [hq]; monicity!
  have total_coeff_degree : q.natDegree = 2 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, eval2_homogeneous_scaling_compatible_embedding_lifting, hgu] at h1
    obtain ⟨P, Q, hQ, q_rewrite, hPQ⟩ := adjoin_element_rational_form (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = aeval u Q ^ 2 *
        ((algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r - u ^ 3) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 2 + (C α * X + 1) * P * Q - X ^ 3 * Q ^ 2) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 2 + (algebraMap K F α * u + 1) * algebraMap K⟮u⟯ F r -
          u ^ 3 = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact no_solution_cubic_elliptic_eq α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, h_nat_degree_bound, by rw [← aeval_def]; exact bounded_integral_power_and_root⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [total_coeff_degree]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr bounded_integral_power_and_root h_nat_degree_bound,
    total_coeff_degree]

theorem adjoin_degree_three_from_cubic_relation {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (u v : F)
    (hu : Transcendental K u) (he : u ^ 2 + algebraMap K F α * v * u + u = v ^ 3) :
    finrank K⟮u⟯ (IntermediateField.adjoin K⟮u⟯ {v}) = 3 := by
  have hgu : algebraMap K⟮u⟯ F (IntermediateField.AdjoinSimple.gen K u) = u :=
    IntermediateField.AdjoinSimple.algebraMap_gen K u
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ t : K, algebraMap K⟮u⟯ F (algebraMap K K⟮u⟯ t) = algebraMap K F t :=
    fun t => (IsScalarTower.algebraMap_apply K K⟮u⟯ F t).symm
  set g := IntermediateField.AdjoinSimple.gen K u with hg
  set q : K⟮u⟯[X] := X ^ 3 - C (algebraMap K K⟮u⟯ α * g) * X - C (g ^ 2 + g) with hq
  have bounded_integral_power_and_root : aeval v q = 0 := by
    simp only [hq, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_one, eval2_homogeneous_scaling_compatible_embedding_lifting, hgu]
    linear_combination -he
  have h_nat_degree_bound : q.Monic := by rw [hq]; monicity!
  have total_coeff_degree : q.natDegree = 3 := by rw [hq]; compute_degree!
  have hnr : ∀ r : K⟮u⟯, ¬ q.IsRoot r := by
    intro r hr
    have h0 : q.eval r = 0 := hr
    have h1 := congrArg (algebraMap K⟮u⟯ F) h0
    simp only [hq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, map_sub,
      map_add, map_mul, map_pow, map_one, map_zero, eval2_homogeneous_scaling_compatible_embedding_lifting, hgu] at h1
    obtain ⟨P, Q, hQ, q_rewrite, hPQ⟩ := adjoin_element_rational_form (K := K) u (algebraMap K⟮u⟯ F r) r.2
    have e : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = aeval u Q ^ 3 *
        ((algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r - (u ^ 2 + u)) := by
      rw [hPQ]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      field_simp
    have e0 : aeval u (P ^ 3 - C α * X * P * Q ^ 2 - (X ^ 2 + X) * Q ^ 3) = 0 := by
      rw [e]
      have : (algebraMap K⟮u⟯ F r) ^ 3 - algebraMap K F α * u * algebraMap K⟮u⟯ F r -
          (u ^ 2 + u) = 0 := by linear_combination h1
      rw [this, mul_zero]
    exact no_solution_cubic_elliptic_eq_alt α P Q hQ (sub_eq_zero.1 ((transcendental_iff.1 hu) _ e0))
  have hint : IsIntegral K⟮u⟯ v := ⟨q, h_nat_degree_bound, by rw [← aeval_def]; exact bounded_integral_power_and_root⟩
  have hirr : Irreducible q :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [total_coeff_degree]; decide) hnr
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr bounded_integral_power_and_root h_nat_degree_bound,
    total_coeff_degree]

theorem derivation_transcendence_and_degree_conclusion (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) :
    y ≠ 0 ∧ Transcendental (PadicAlgCl p) y ∧ Transcendental (PadicAlgCl p) (x / y) ∧
      finrank (PadicAlgCl p)⟮x⟯ F = 2 ∧ finrank (PadicAlgCl p)⟮y⟯ F = 3 ∧
      finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
  have he := hD.eq
  have hy0 : y ≠ 0 := by
    intro h0
    apply hD.free
    have hx : x ^ 3 = 0 := by rw [← he, h0]; ring
    rw [pow_eq_zero_iff (by norm_num)] at hx
    rw [hx]
    exact isAlgebraic_zero
  have hyT : Transcendental (PadicAlgCl p) y := by
    intro hy
    obtain ⟨c, hc⟩ := alg_closed_algebraic_map hy
    apply hD.free
    refine ⟨X ^ 3 - C (α * c) * X - C (c ^ 2 + c), ?_, ?_⟩
    · have hm : (X ^ 3 - C (α * c) * X - C (c ^ 2 + c) : (PadicAlgCl p)[X]).Monic := by
        monicity!
      exact hm.ne_zero
    · simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, hc]
      linear_combination -he
  have hypothesis_z : Transcendental (PadicAlgCl p) (x / y) := by
    intro hz
    obtain ⟨c, hc⟩ := alg_closed_algebraic_map hz
    have hx : x = algebraMap (PadicAlgCl p) F c * y := by rw [hc]; field_simp
    apply hyT
    refine ⟨C (c ^ 3) * X ^ 2 - C (1 + α * c) * X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun P => coeff P 0) h0
      simp at this
    · apply mul_left_cancel₀ hy0
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, map_one]
      rw [hx] at he
      linear_combination -he
  have hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2 := by
    rw [finrank_adjoin_tower x y hD.gen]
    exact adjoin_degree_two_from_cubic_relation α x y hD.free he
  have h_recursion_snd : finrank (PadicAlgCl p)⟮y⟯ F = 3 := by
    rw [finrank_adjoin_tower y x (by rw [Set.pair_comm]; exact hD.gen)]
    exact adjoin_degree_three_from_cubic_relation α y x hyT he
  have hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2 := by
    have h1 : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hgen : (PadicAlgCl p)⟮x / y, y⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · have h3 := div_mem h1 h2
        have h4 : x / y / y⁻¹ = x := by field_simp
        rw [h4] at h3
        exact h3
      · have h3 := inv_mem h2
        rw [inv_inv] at h3
        exact h3
    rw [finrank_adjoin_tower (x / y) y⁻¹ hgen]
    refine adjoin_degree_two_from_cubic_relation α (x / y) y⁻¹ hypothesis_z ?_
    have h5 : y⁻¹ ^ 2 + algebraMap (PadicAlgCl p) F α * (x / y) * y⁻¹ + y⁻¹ - (x / y) ^ 3 =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / y ^ 3 := by
      field_simp
      ring
    rw [he, sub_self, zero_div, sub_eq_zero] at h5
    exact h5
  exact ⟨hy0, hyT, hypothesis_z, hx2, h_recursion_snd, hd⟩

theorem ultrametric_linear_combination_norm_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] {x y c d : K}
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖c * x + d * y‖ < 1 := by
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖c‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  · rw [norm_mul]
    calc ‖d‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem valuation_integer_norm_le_one {p : ℕ} [Fact p.Prime] (c : Valued.integer (PadicAlgCl p)) :
    ‖(c : PadicAlgCl p)‖ ≤ 1 :=
  Valued.integer.mem_iff.1 c.2

theorem norm_cube_lt_one_implies_norm_lt_one {K : Type*} [NormedField K] {x : K} (h : ‖x ^ 3‖ < 1) : ‖x‖ < 1 := by
  rw [norm_pow] at h
  by_contra hx
  push Not at hx
  exact absurd h (not_lt.2 (one_le_pow₀ hx))

theorem p_adic_norm_disjunction_under_cubic (p : ℕ) [Fact p.Prime] (α a b : PadicAlgCl p) (h1 : ‖α‖ ≤ 1)
    (h2 : ‖α ^ 3 - 27‖ = 1) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖2 * b + α * a + 1‖ = 1 ∨ ‖α * b - 3 * a ^ 2‖ = 1 := by
  let A : Valued.integer (PadicAlgCl p) := ⟨α, Valued.integer.mem_iff.2 h1⟩
  let A' : Valued.integer (PadicAlgCl p) := ⟨a, Valued.integer.mem_iff.2 ha⟩
  let B : Valued.integer (PadicAlgCl p) := ⟨b, Valued.integer.mem_iff.2 hb⟩
  have hA : (A : PadicAlgCl p) = α := rfl
  have hA' : (A' : PadicAlgCl p) = a := rfl
  have hB : (B : PadicAlgCl p) = b := rfl
  have key : ∀ (c d : Valued.integer (PadicAlgCl p)) (x y : PadicAlgCl p), ‖x‖ < 1 → ‖y‖ < 1 →
      ‖(c : PadicAlgCl p) * x + (d : PadicAlgCl p) * y‖ < 1 := fun c d x y hx hy =>
    ultrametric_linear_combination_norm_lt_one (valuation_integer_norm_le_one c) (valuation_integer_norm_le_one d) hx hy
  by_contra hcon
  push Not at hcon
  obtain ⟨hu1, hv1⟩ := hcon
  have hu : ‖2 * b + α * a + 1‖ < 1 := by
    refine lt_of_le_of_ne ?_ hu1
    have := valuation_integer_norm_le_one (((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B + A * A' + 1)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have boolean_component_weight : ‖α * b - 3 * a ^ 2‖ < 1 := by
    refine lt_of_le_of_ne ?_ hv1
    have := valuation_integer_norm_le_one (A * B + -(((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2))
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2 <;> push_cast <;> ring
  have h0 : ‖b * (1 - b)‖ < 1 := by
    have := key (-A') (-(((2 : ℕ) : Valued.integer (PadicAlgCl p)) * B)) _ _ boolean_component_weight hu
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    convert this using 2
    linear_combination 3 * he
  have h1b : ‖1 - b‖ ≤ 1 := by
    have := valuation_integer_norm_le_one (1 + -B)
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
      Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
    rwa [← sub_eq_add_neg] at this
  have hsplit : ‖b‖ < 1 ∨ ‖1 - b‖ < 1 := by
    by_contra hs
    push Not at hs
    rw [norm_mul] at h0
    exact absurd h0 (not_lt.2 (one_le_mul_of_one_le_of_one_le hs.1 hs.2))
  rcases hsplit with hb1 | he1
  · have analytic_equiv_property_implication : ‖a ^ 3‖ < 1 := by
      have := key (B + A * A' + 1) 0 _ _ hb1 hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have imaginary_part_inequality := norm_cube_lt_one_implies_norm_lt_one analytic_equiv_property_implication
    have hs : ‖2 * b + α * a + 1 - 2 * b‖ < 1 := by
      have := key 1 (-((2 : ℕ) : Valued.integer (PadicAlgCl p))) _ _ hu hb1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have house_one_le_one_house_function_and_theta_polynomials : ‖(1 : PadicAlgCl p)‖ < 1 := by
      have := key 1 (-A) _ _ hs imaginary_part_inequality
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [norm_one] at house_one_le_one_house_function_and_theta_polynomials
    exact lt_irrefl _ house_one_le_one_house_function_and_theta_polynomials
  · have s1 : ‖α * a + 3‖ < 1 := by
      have := key 1 ((2 : ℕ) : Valued.integer (PadicAlgCl p)) _ _ hu he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have s2 : ‖α - 3 * a ^ 2‖ < 1 := by
      have := key 1 A _ _ boolean_component_weight he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    have main_theorem_chain_2_main_implication_chains : ‖a ^ 3 + 1‖ < 1 := by
      have := key 1 (1 + -B + -((3 : ℕ) : Valued.integer (PadicAlgCl p)) + -(A * A')) _ _ s1 he1
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      linear_combination (-1 : PadicAlgCl p) * he
    have main_theorem_chain_3_main_implication_chains : ‖α ^ 3 - 27‖ < 1 := by
      have := key (A ^ 2 + ((3 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 2 * A +
          ((9 : ℕ) : Valued.integer (PadicAlgCl p)) * A' ^ 4)
        (((27 : ℕ) : Valued.integer (PadicAlgCl p)) * (A' ^ 3 + -1)) _ _ s2 main_theorem_chain_2_main_implication_chains
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
        Subring.coe_zero, Subring.coe_pow, Subring.coe_natCast, hA, hA', hB] at this
      convert this using 2
      ring
    rw [h2] at main_theorem_chain_3_main_implication_chains
    exact lt_irrefl _ main_theorem_chain_3_main_implication_chains

theorem p_adic_difference_norm_le_one {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem mv_poly_expansion_of_cubic_polynomial {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) :
    (elliptic_curve_polynomial_map (none : main_hypothesis_structure_valuation_geometric_conditions_2 α) : MvPolynomial (Fin 3) (PadicAlgCl p)) =
      MvPolynomial.monomial (Finsupp.single 0 3) 1 -
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) α -
        MvPolynomial.monomial (Finsupp.single 2 2) 1 := by
  show MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.X 2 ^ 2 = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one]

theorem mv_poly_coefficient_formula {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) (m : Fin 3 →₀ ℕ) :
    (elliptic_curve_polynomial_map (none : main_hypothesis_structure_valuation_geometric_conditions_2 α) : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m =
      (if Finsupp.single 0 3 = m then 1 else 0) -
        (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then α else 0) -
        (if Finsupp.single 2 2 = m then 1 else 0) := by
  rw [mv_poly_expansion_of_cubic_polynomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

theorem y_not_in_adjoin_x_under_derivation {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hm
  have htop : (PadicAlgCl p)⟮x⟯ = ⊤ := by
    rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨IntermediateField.mem_adjoin_simple_self _ _, hm⟩
  rw [htop, IntermediateField.finrank_top] at hx2
  norm_num at hx2

theorem no_linear_relation_y_x_under_derivation {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (a b c : PadicAlgCl p)
    (ha : a ≠ 0) (h : algebraMap (PadicAlgCl p) F a * y + algebraMap (PadicAlgCl p) F b * x +
      algebraMap (PadicAlgCl p) F c = 0) : False := by
  apply y_not_in_adjoin_x_under_derivation F D α x y hD hx2
  have hx : x ∈ (PadicAlgCl p)⟮x⟯ := IntermediateField.mem_adjoin_simple_self _ x
  have h1 : algebraMap (PadicAlgCl p) F a * y ∈ (PadicAlgCl p)⟮x⟯ := by
    rw [show algebraMap (PadicAlgCl p) F a * y =
      -(algebraMap (PadicAlgCl p) F b * x + algebraMap (PadicAlgCl p) F c) by
        linear_combination h]
    exact neg_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ b) hx)
      (IntermediateField.algebraMap_mem _ c))
  have h2 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have h3 := mul_mem (inv_mem (IntermediateField.algebraMap_mem ((PadicAlgCl p)⟮x⟯) a)) h1
  rwa [inv_mul_cancel_left₀ h2] at h3

theorem derivation_nonvanishing_on_ratio_element (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : elliptic_curve_data_valuation_derivation_framework D α x y)
    (h1 : ‖α‖ ≤ 1) (hy : y ≠ 0) (hz : Transcendental (PadicAlgCl p) (x / y))
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (hd : finrank (PadicAlgCl p)⟮x / y⟯ F = 2) :
    minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y (none : main_hypothesis_structure_valuation_geometric_conditions_2 α)) (0 : PadicAlgCl p) (elliptic_curve_y_map x y (none : main_hypothesis_structure_valuation_geometric_conditions_2 α)) (elliptic_curve_polynomial_map (none : main_hypothesis_structure_valuation_geometric_conditions_2 α)) ∧
      D (elliptic_curve_x_map x y (none : main_hypothesis_structure_valuation_geometric_conditions_2 α)) ≠ 0 := by
  have rep_zero_witness : D x ≠ 0 := by
    intro h0
    have hf := hD.field
    rw [h0] at hf
    apply no_linear_relation_y_x_under_derivation F D α x y hD hx2 2 α 1 two_ne_zero
    simp only [map_ofNat, map_one]
    linear_combination -hf
  have homogeneous_poly_deriv_at_zero := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at homogeneous_poly_deriv_at_zero
  have h_dual_alg_eq : D y * D x = (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y) * D x := by
    linear_combination homogeneous_poly_deriv_at_zero + D y * hD.field
  have h_d_eq_eval : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := mul_right_cancel₀ rep_zero_witness h_dual_alg_eq
  refine ⟨?_, ?_⟩
  · show minimal_polynomial_condition_valuation_derivation_framework (x / y) (0 : PadicAlgCl p) y⁻¹ (elliptic_curve_polynomial_map (none : main_hypothesis_structure_valuation_geometric_conditions_2 α))
    have hb : ∀ (b : Prop) [Decidable b] (t : PadicAlgCl p), ‖t‖ ≤ 1 →
        ‖(if b then t else 0)‖ ≤ 1 := by
      intro b _ t ht
      split_ifs <;> simp [ht]
    exact
      { thin := by simp
        free := hz
        gen := by
          rw [eq_top_iff, ← hD.gen, IntermediateField.adjoin_le_iff]
          have hz' : x / y ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          have he : y⁻¹ ∈ (PadicAlgCl p)⟮x / y, y⁻¹⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
          refine ⟨?_, ?_⟩
          · convert div_mem hz' he using 1
            field_simp
          · convert inv_mem he using 1
            exact (inv_inv y).symm
        int := by
          intro m
          rw [mv_poly_coefficient_formula]
          exact p_adic_difference_norm_le_one _ _
            (p_adic_difference_norm_le_one _ _ (hb _ _ (by simp)) (hb _ _ h1)) (hb _ _ (by simp))
        zero := by
          rw [mv_poly_coefficient_formula]
          simp
        one := by
          rw [mv_poly_coefficient_formula]
          simp [Finsupp.single_eq_single_iff]
        root := by
          show y⁻¹ = MvPolynomial.aeval ![x / y, algebraMap (PadicAlgCl p) F 0 / (x / y), y⁻¹]
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
              MvPolynomial.X 2 ^ 2)
          simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          field_simp
          linear_combination hD.eq
        least := by
          rw [hd]
          have e : (X - MvPolynomial.aeval ![C (x / y), C (algebraMap (PadicAlgCl p) F 0 / (x / y)),
              X] (elliptic_curve_polynomial_map (none : main_hypothesis_structure_valuation_geometric_conditions_2 α)) : F[X]) = C 1 * X ^ 2 +
                C (1 + algebraMap (PadicAlgCl p) F α * (x / y)) * X + C (-(x / y) ^ 3) := by
            show X - MvPolynomial.aeval _ (MvPolynomial.X 0 ^ 3 -
              MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 2 ^ 2) = _
            simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
              Polynomial.algebraMap_apply]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, map_add, map_mul, map_neg, map_one, map_pow]
            ring
          rw [e, natDegree_quadratic one_ne_zero] }
  · show D (x / y) ≠ 0
    intro h0
    have e : x = x / y * y := by field_simp
    have h3 : D x = x / y * D y := by
      conv_lhs => rw [e]
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    have h4 : y * D x = x * D y := by
      rw [h3]
      field_simp
    have h5 : y * (y + algebraMap (PadicAlgCl p) F α * x + 2) = 0 := by
      linear_combination -h4 + y * hD.field - x * h_d_eq_eval + 3 * hD.eq
    rcases mul_eq_zero.1 h5 with reduction_coordinate_height_dichotomy | reduction_coordinate_height_dichotomy
    · exact hy reduction_coordinate_height_dichotomy
    · apply no_linear_relation_y_x_under_derivation F D α x y hD hx2 1 α 2 one_ne_zero
      simp only [map_ofNat, map_one, one_mul]
      exact reduction_coordinate_height_dichotomy

theorem transcendental_minus_constant_is_transcendental {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (hx : Transcendental K x) (a : K) : Transcendental K (x - algebraMap K F a) := by
  intro h
  apply hx
  simpa using h.add (isAlgebraic_algebraMap (R := K) (A := F) a)

theorem adjoin_shifted_by_constant_equals_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (x : F) (a : K) :
    K⟮x - algebraMap K F a⟯ = K⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K F a))
      (IntermediateField.algebraMap_mem K⟮x - algebraMap K F a⟯ a)
    simpa using this

theorem member_of_adjoin_after_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    {E : IntermediateField K F} {u : F} (a : K) (h : u - algebraMap K F a ∈ E) : u ∈ E := by
  simpa using add_mem h (E.algebraMap_mem a)

theorem adjoin_eq_top_of_mem_implies_top {K F : Type} [Field K] [Field F] [Algebra K F] {x y : F}
    (h : K⟮x, y⟯ = ⊤) {E : IntermediateField K F} (hx : x ∈ E) (hy : y ∈ E) : E = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]
  exact Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩

theorem y_not_in_adjoin_x_degree_two (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) :
    y ∉ (PadicAlgCl p)⟮x⟯ := by
  intro hy
  have h := adjoin_eq_top_of_mem_implies_top hD.gen (IntermediateField.mem_adjoin_simple_self _ x) hy
  have h1 := IntermediateField.finrank_eq_one_iff_eq_top.2 h
  omega

theorem natCast_ne_zero_padic_alg_cl (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  have : algebraMap (PadicAlgCl p) F n ≠ 0 :=
    (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)
  simpa using this

theorem derivation_x_nonzero_degree_two (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D x ≠ 0 := by
  intro h0
  apply y_not_in_adjoin_x_degree_two p hD hx2
  have h2 : ((2 : ℕ) : F) ≠ 0 := natCast_ne_zero_padic_alg_cl p 2 (by norm_num)
  have hy : y = algebraMap (PadicAlgCl p) F (-(2 : PadicAlgCl p)⁻¹) *
      (algebraMap (PadicAlgCl p) F α * x + 1) := by
    have := hD.field
    rw [h0] at this
    simp only [map_neg, map_inv₀, map_ofNat]
    push_cast at h2
    field_simp
    linear_combination -this
  rw [hy]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (add_mem (mul_mem
    (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ x))
    (one_mem _))

theorem derivation_y_nonzero_degree_two (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) : D y ≠ 0 := by
  have hx := derivation_x_nonzero_degree_two p hD hx2
  have hd : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
    have h := congrArg D hD.eq
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, D.map_algebraMap,
      smul_eq_mul] at h
    rw [hD.field] at h hx
    apply mul_left_cancel₀ hx
    simp only [nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  intro h0
  rw [h0] at hd
  apply y_not_in_adjoin_x_degree_two p hD hx2
  have h3 : ((3 : ℕ) : F) ≠ 0 := natCast_ne_zero_padic_alg_cl p 3 (by norm_num)
  push_cast at h3
  by_cases hα : α = 0
  · exfalso
    apply hD.free
    have : x = 0 := by
      rw [hα, map_zero, zero_mul, sub_zero] at hd
      have : x ^ 2 = 0 := by
        rcases mul_eq_zero.1 hd.symm with h | h
        · exact absurd h h3
        · exact h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [this]
    exact isAlgebraic_zero
  · have hα' : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).2 hα
    have hy : y = algebraMap (PadicAlgCl p) F (3 * α⁻¹) * (x * x) := by
      simp only [map_mul, map_inv₀, map_ofNat]
      field_simp
      linear_combination hd
    rw [hy]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.mem_adjoin_simple_self _ x)
        (IntermediateField.mem_adjoin_simple_self _ x))

theorem coeff_bound_sum {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 := by
  intro m
  have e : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP m) (hQ m))

theorem coeff_bound_neg_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {P : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) : ∀ m, ‖(-P).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_neg, norm_neg]
  exact hP m

theorem coeff_bound_sub_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact coeff_bound_sum hP (coeff_bound_neg_valuation_map_elliptic_points hQ)

theorem coeff_bound_mul_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem coeff_bound_constant_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C c : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · simp

theorem coeff_bound_variable_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs
  · simp
  · simp

theorem coeff_bound_variable_power {p : ℕ} [Fact p.Prime] (i : Fin 3) (n : ℕ) :
    ∀ m, ‖(MvPolynomial.X i ^ n : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_X_pow]
  split_ifs
  · simp
  · simp

theorem natCast_norm_le_one_padic {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem padic_norm_mul_le_one {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (boolean_component_weight : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul hu boolean_component_weight (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem padic_norm_add_le_one {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (boolean_component_weight : ‖v‖ ≤ 1) : ‖u + v‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu boolean_component_weight)

theorem padic_norm_sub_le_one {p : ℕ} [Fact p.Prime] {u v : PadicAlgCl p} (hu : ‖u‖ ≤ 1)
    (boolean_component_weight : ‖v‖ ≤ 1) : ‖u - v‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact padic_norm_add_le_one hu (by rwa [norm_neg])

theorem vec3_index_zero_eq_first {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 0 = a := rfl

theorem vec3_index_two_eq_third {R : Type} (a b c : R) : (![a, b, c] : Fin 3 → R) 2 = c := rfl

theorem elliptic_curve_tangent_case_one (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖2 * b + α * a + 1‖ = 1) :
    minimal_polynomial_condition_valuation_derivation_framework (x - algebraMap (PadicAlgCl p) F a) (0 : PadicAlgCl p)
      (y - algebraMap (PadicAlgCl p) F b)
      (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) ∧
      D (x - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
  have rational_in_zmultiples_implies_zero : 2 * b + α * a + 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) ≠ 0 := (_root_.map_ne_zero _).2 rational_in_zmultiples_implies_zero
  have coroot_commutes_with_other_e := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at coroot_commutes_with_other_e hι
  have hk : ‖-(2 * b + α * a + 1)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natCast_norm_le_one_padic (p := p) 3
  have main_implication_one_holds_number_theoretic_transfer : ‖a ^ 2‖ ≤ 1 := by rw [pow_two]; exact padic_norm_mul_le_one ha ha
  have hfx : ‖α * b - 3 * a ^ 2‖ ≤ 1 :=
    padic_norm_sub_le_one (padic_norm_mul_le_one h1 hb) (padic_norm_mul_le_one h3 main_implication_one_holds_number_theoretic_transfer)
  have h3a : ‖3 * a‖ ≤ 1 := padic_norm_mul_le_one h3 ha
  refine ⟨⟨by simp, transcendental_minus_constant_is_transcendental hD.free a, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply adjoin_eq_top_of_mem_implies_top hD.gen
    · exact member_of_adjoin_after_shift a (IntermediateField.mem_adjoin_pair_left _ _ _)
    · exact member_of_adjoin_after_shift b (IntermediateField.mem_adjoin_pair_right _ _ _)
  · exact coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points hk) (coeff_bound_sub_valuation_map_elliptic_points (coeff_bound_sub_valuation_map_elliptic_points
      (coeff_bound_sum (coeff_bound_sum (coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points hfx)
      (coeff_bound_variable_valuation_map_elliptic_points 0)) (coeff_bound_variable_power 2 2)) (coeff_bound_mul_valuation_map_elliptic_points
      (coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points h1) (coeff_bound_variable_valuation_map_elliptic_points 0)) (coeff_bound_variable_valuation_map_elliptic_points 2)))
      (coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points h3a) (coeff_bound_variable_power 0 2)))
      (coeff_bound_variable_power 0 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
        algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        ((algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
          3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (x - algebraMap (PadicAlgCl p) F a) * (y - algebraMap (PadicAlgCl p) F b) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - coroot_commutes_with_other_e
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, vec3_index_zero_eq_first, vec3_index_two_eq_third]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [adjoin_shifted_by_constant_equals_adjoin, hx2]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (x - algebraMap (PadicAlgCl p) F a),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (x - algebraMap (PadicAlgCl p) F a)),
        Polynomial.X]
        (MvPolynomial.C (-(2 * b + α * a + 1)⁻¹) *
        (MvPolynomial.C (α * b - 3 * a ^ 2) * MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3)) : F[X]) =
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (x - algebraMap (PadicAlgCl p) F a)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(2 * b + α * a + 1)⁻¹) *
          (algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) -
          algebraMap (PadicAlgCl p) F (3 * a) * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
          (x - algebraMap (PadicAlgCl p) F a) ^ 3)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        vec3_index_zero_eq_first, vec3_index_two_eq_third]
      ring
    rw [hq]
    refine Polynomial.natDegree_quadratic ?_
    rw [neg_ne_zero, map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero rational_in_zmultiples_implies_zero)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact derivation_x_nonzero_degree_two p hD hx2

theorem elliptic_curve_tangent_case_two (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F)
    (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (hy : Transcendental (PadicAlgCl p) y)
    (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2) (h_recursion_snd : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (a b : PadicAlgCl p) (he : b ^ 2 + α * a * b + b = a ^ 3) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hf : ‖α * b - 3 * a ^ 2‖ = 1) :
    minimal_polynomial_condition_valuation_derivation_framework (y - algebraMap (PadicAlgCl p) F b) (0 : PadicAlgCl p)
      (x - algebraMap (PadicAlgCl p) F a)
      (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) ∧
      D (y - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
  have rational_in_zmultiples_implies_zero : α * b - 3 * a ^ 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  have hι : algebraMap (PadicAlgCl p) F (α * b - 3 * a ^ 2) ≠ 0 :=
    (_root_.map_ne_zero _).2 rational_in_zmultiples_implies_zero
  have coroot_commutes_with_other_e := congrArg (algebraMap (PadicAlgCl p) F) he
  simp only [map_add, map_mul, map_pow] at coroot_commutes_with_other_e
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hι
  have hk : ‖-(α * b - 3 * a ^ 2)⁻¹‖ ≤ 1 := by rw [norm_neg, norm_inv, hf, inv_one]
  have h2 : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natCast_norm_le_one_padic (p := p) 2
  have h3 : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natCast_norm_le_one_padic (p := p) 3
  have hfy : ‖2 * b + α * a + 1‖ ≤ 1 := padic_norm_add_le_one (padic_norm_add_le_one
    (padic_norm_mul_le_one h2 hb) (padic_norm_mul_le_one h1 ha)) norm_one.le
  have h3a : ‖3 * a‖ ≤ 1 := padic_norm_mul_le_one h3 ha
  refine ⟨⟨by simp, transcendental_minus_constant_is_transcendental hy b, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply adjoin_eq_top_of_mem_implies_top hD.gen
    · exact member_of_adjoin_after_shift a (IntermediateField.mem_adjoin_pair_right _ _ _)
    · exact member_of_adjoin_after_shift b (IntermediateField.mem_adjoin_pair_left _ _ _)
  · exact coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points hk) (coeff_bound_sub_valuation_map_elliptic_points (coeff_bound_sub_valuation_map_elliptic_points
      (coeff_bound_sum (coeff_bound_sum (coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points hfy)
      (coeff_bound_variable_valuation_map_elliptic_points 0)) (coeff_bound_variable_power 0 2)) (coeff_bound_mul_valuation_map_elliptic_points
      (coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points h1) (coeff_bound_variable_valuation_map_elliptic_points 0)) (coeff_bound_variable_valuation_map_elliptic_points 2)))
      (coeff_bound_mul_valuation_map_elliptic_points (coeff_bound_constant_valuation_map_elliptic_points h3a) (coeff_bound_variable_power 2 2)))
      (coeff_bound_variable_power 2 3))
  · rw [← MvPolynomial.constantCoeff_eq]
    simp
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_mul_X', Finsupp.single_eq_single_iff, mul_assoc]
  · have key : (algebraMap (PadicAlgCl p) F α * algebraMap (PadicAlgCl p) F b -
        3 * algebraMap (PadicAlgCl p) F a ^ 2) * (x - algebraMap (PadicAlgCl p) F a) +
        ((2 * algebraMap (PadicAlgCl p) F b + algebraMap (PadicAlgCl p) F α *
          algebraMap (PadicAlgCl p) F a + 1) * (y - algebraMap (PadicAlgCl p) F b) +
        (y - algebraMap (PadicAlgCl p) F b) ^ 2 + algebraMap (PadicAlgCl p) F α *
          (y - algebraMap (PadicAlgCl p) F b) * (x - algebraMap (PadicAlgCl p) F a) -
        3 * algebraMap (PadicAlgCl p) F a * (x - algebraMap (PadicAlgCl p) F a) ^ 2 -
        (x - algebraMap (PadicAlgCl p) F a) ^ 3) = 0 := by
      linear_combination hD.eq - coroot_commutes_with_other_e
    simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_inv₀, map_ofNat, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, vec3_index_zero_eq_first, vec3_index_two_eq_third]
    rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hι]
    linear_combination key
  · rw [adjoin_shifted_by_constant_equals_adjoin, h_recursion_snd]
    have hq : (Polynomial.X - MvPolynomial.aeval ![Polynomial.C (y - algebraMap (PadicAlgCl p) F b),
        Polynomial.C (algebraMap (PadicAlgCl p) F 0 / (y - algebraMap (PadicAlgCl p) F b)),
        Polynomial.X]
        (MvPolynomial.C (-(α * b - 3 * a ^ 2)⁻¹) *
        (MvPolynomial.C (2 * b + α * a + 1) * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
          MvPolynomial.C (3 * a) * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3)) : F[X]) =
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹)) * Polynomial.X ^ 3 +
        Polynomial.C (algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F (3 * a)) * Polynomial.X ^ 2 +
        Polynomial.C (1 - algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          algebraMap (PadicAlgCl p) F α * (y - algebraMap (PadicAlgCl p) F b)) * Polynomial.X +
        Polynomial.C (-algebraMap (PadicAlgCl p) F (-(α * b - 3 * a ^ 2)⁻¹) *
          (algebraMap (PadicAlgCl p) F (2 * b + α * a + 1) *
            (y - algebraMap (PadicAlgCl p) F b) + (y - algebraMap (PadicAlgCl p) F b) ^ 2)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Polynomial.C_1,
        vec3_index_zero_eq_first, vec3_index_two_eq_third]
      ring
    rw [hq]
    refine Polynomial.natDegree_cubic ?_
    rw [map_neg, neg_ne_zero]
    exact (_root_.map_ne_zero _).2 (inv_ne_zero rational_in_zmultiples_implies_zero)
  · rw [map_sub, D.map_algebraMap, sub_zero]
    exact derivation_y_nonzero_degree_two p hD hx2

theorem elliptic_curve_tangent_case_three (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (x y : F) (hD : elliptic_curve_data_valuation_derivation_framework D α x y)
    (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (q : Quotient (padic_elliptic_curve_setoid α))
    (hy : Transcendental (PadicAlgCl p) y) (hx2 : finrank (PadicAlgCl p)⟮x⟯ F = 2)
    (h_recursion_snd : finrank (PadicAlgCl p)⟮y⟯ F = 3)
    (hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1 ∨ ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1) :
    minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α)) (0 : PadicAlgCl p) (elliptic_curve_y_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α)) (elliptic_curve_polynomial_map (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α)) ∧
      D (elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α)) ≠ 0 := by
  have hq : (rep q).2 ^ 2 + α * (rep q).1 * (rep q).2 + (rep q).2 = (rep q).1 ^ 3 ∧
      ‖(rep q).1‖ ≤ 1 ∧ ‖(rep q).2‖ ≤ 1 := q.out.2
  simp only [elliptic_curve_x_map, elliptic_curve_y_map, elliptic_curve_polynomial_map]
  split_ifs with hf
  · exact elliptic_curve_tangent_case_one p F D α x y hD h1 hx2 _ _ hq.1 hq.2.1 hq.2.2 hf
  · exact elliptic_curve_tangent_case_two p F D α x y hD h1 hy hx2 h_recursion_snd _ _ hq.1 hq.2.1 hq.2.2
      (hs.resolve_left hf)

theorem valuation_log_monotone {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') : log_cubed_bound γ ≤ log_cubed_bound γ' := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    induction γ' using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := h
      simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem valuation_log_nonpos_implies_le_one {γ : Γ} (ho : valuation_int_part γ = 0) (hl : log_cubed_bound γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ho.le⟩

theorem valuation_log_zero_implies_eq_one {γ : Γ} (h0 : γ ≠ 0) (ho : valuation_int_part γ = 0) (hl : log_cubed_bound γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at ho hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_inj]
    exact (Prod.ext hl ho : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)))

theorem valuation_log_neg_implies_lt_one {γ : Γ} (hl : log_cubed_bound γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < toLex ((0 : ℝ), (0 : ℤ))
    rw [Prod.Lex.lt_iff]
    exact Or.inl hl

theorem exists_small_element_with_log_bound (p : ℕ) [Fact p.Prime] (r ε : ℝ) (hr : r < 1) (hε : 0 < ε) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ ∧ -ε < Real.log ‖ρ‖ := by
  have integral_valued_implies_bounded_denominator : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have zero_character_bounded_denominator : 0 < ‖(p : PadicAlgCl p)‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have l_pos : Real.log ‖(p : PadicAlgCl p)‖ < 0 := Real.log_neg zero_character_bounded_denominator integral_valued_implies_bounded_denominator
  have h_ne_zero_4 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h_scaling_bound : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  have hm0 : max (-ε) (Real.log (max r (1 / 2))) < 0 :=
    max_lt (by linarith) (Real.log_neg h_ne_zero_4 h_scaling_bound)
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (Real.log ‖(p : PadicAlgCl p)‖ / max (-ε) (Real.log (max r (1 / 2))))
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos_of_neg_of_neg l_pos hm0) hn
  have quadratic_form_real_part_nonnegativity : 0 < n := by exact_mod_cast hnpos
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) quadratic_form_real_part_nonnegativity
  have h_delta_bound_4 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow quadratic_form_real_part_nonnegativity.ne'] at hρ
    rw [← hρ, norm_zero] at zero_character_bounded_denominator
    exact lt_irrefl _ zero_character_bounded_denominator
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.2 h_delta_bound_4
  have nonvanishing_log_representation : Real.log ‖ρ‖ = Real.log ‖(p : PadicAlgCl p)‖ / n := by
    rw [← hρ, norm_pow, Real.log_pow]
    field_simp
  have hlt : max (-ε) (Real.log (max r (1 / 2))) < Real.log ‖ρ‖ := by
    rw [nonvanishing_log_representation, lt_div_iff₀ hnpos]
    have := (div_lt_iff_of_neg hm0).1 hn
    linarith [mul_comm (n : ℝ) (max (-ε) (Real.log (max r (1 / 2))))]
  refine ⟨ρ, h_delta_bound_4, ?_, ?_, ?_⟩
  · exact (Real.log_neg_iff rho_pos).1 (by rw [nonvanishing_log_representation]; exact div_neg_of_neg_of_pos l_pos hnpos)
  · have h1 : Real.log (max r (1 / 2)) < Real.log ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) hlt
    have h2 : max r (1 / 2) < ‖ρ‖ := (Real.log_lt_log_iff h_ne_zero_4 rho_pos).1 h1
    exact lt_of_le_of_lt (le_max_left _ _) h2
  · exact lt_of_le_of_lt (le_max_left _ _) hlt

theorem linear_bound_with_negative_slope (c s ε : ℝ) (hs : s < 0) (hε : -s < ε / (|c| + 1)) : c * s ≤ ε := by
  have h1 : c * s ≤ |c| * -s := by
    have := le_abs_self (c * s)
    rw [abs_mul, abs_of_neg hs] at this
    exact this
  have h2 : 0 < |c| + 1 := by positivity
  have h3 : (|c| + 1) * -s < ε := by rwa [lt_div_iff₀ h2, mul_comm] at hε
  nlinarith [abs_nonneg c]

theorem small_element_has_positive_valuation {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    good_sequence_properties (0 : PadicAlgCl p) 0 ρ :=
  ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.2 h0⟩

theorem germ_valuation_asymptotic_expansion_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : extended_valuation_family l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) :
    ∃ r : ℝ, r < 1 ∧ ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → r < ‖ρ‖ →
      log_cubed_bound (H.v 0 ρ g) = log_cubed_bound (w g) + valuation_int_part (w g) * Real.log ‖ρ‖ := by
  obtain ⟨r, hr, h⟩ := hw.2 g hg
  refine ⟨r, hr, fun ρ h0 h1 h2 => ?_⟩
  simpa using h ρ (small_element_has_positive_valuation h0 h1) (by simpa using h2)

theorem germ_valuation_upper_bound_gives_value_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : extended_valuation_family l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M : ℝ) (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → log_cubed_bound (H.v 0 ρ g) ≤ M) :
    log_cubed_bound (w g) ≤ M := by
  obtain ⟨r, hr, hg'⟩ := germ_valuation_asymptotic_expansion_valuation_map_elliptic_points hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    exists_small_element_with_log_bound p r (ε / (|((valuation_int_part (w g) : ℤ) : ℝ)| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := linear_bound_with_negative_slope (-((valuation_int_part (w g) : ℤ) : ℝ)) (Real.log ‖ρ‖) ε hs
    (by rw [abs_neg]; linarith)
  linarith

theorem germ_valuation_lower_bound_gives_value_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : extended_valuation_family l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w) {g : F}
    (hg : g ≠ 0) (M N : ℝ)
    (h : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → M + N * Real.log ‖ρ‖ ≤ log_cubed_bound (H.v 0 ρ g)) :
    M ≤ log_cubed_bound (w g) := by
  obtain ⟨r, hr, hg'⟩ := germ_valuation_asymptotic_expansion_valuation_map_elliptic_points hw hg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ, h0, h1, h2, h3⟩ :=
    exists_small_element_with_log_bound p r (ε / (|((valuation_int_part (w g) : ℤ) : ℝ) - N| + 1)) hr (by positivity)
  have e := hg' ρ h0 h1 h2
  have hle := h ρ h0 h1
  have hs : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
  have := linear_bound_with_negative_slope (((valuation_int_part (w g) : ℤ) : ℝ) - N) (Real.log ‖ρ‖) ε hs (by linarith)
  linarith

theorem valuation_of_algebra_map_is_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : extended_valuation_family l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (t : PadicAlgCl p) :
    log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  by_cases ht : t = 0
  · subst ht; simp [log_cubed_bound, valuation_int_part]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (_root_.map_ne_zero _).2 ht
  have boolean_component_weight : ∀ ρ, log_cubed_bound (H.v 0 ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun ρ => H.norm 0 ρ t
  have hL : log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    le_antisymm (germ_valuation_upper_bound_gives_value_bound hw hg _ fun ρ _ _ => (boolean_component_weight ρ).le)
      (germ_valuation_lower_bound_gives_value_bound hw hg _ 0 fun ρ _ _ => by rw [boolean_component_weight]; simp)
  refine ⟨hL, ?_⟩
  obtain ⟨r, hr, h⟩ := germ_valuation_asymptotic_expansion_valuation_map_elliptic_points hw hg
  obtain ⟨ρ, h0, h1, h2, -⟩ := exists_small_element_with_log_bound p r 1 hr one_pos
  have e := h ρ h0 h1 h2
  rw [boolean_component_weight, hL] at e
  have hs : Real.log ‖ρ‖ ≠ 0 := (Real.log_neg (norm_pos_iff.2 h0) h1).ne
  have h' : ((valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) : ℤ) : ℝ) * Real.log ‖ρ‖ = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h').resolve_right hs

theorem valuation_of_polynomial_eval_via_coefficients {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : extended_valuation_family l D z (0 : PadicAlgCl p)) {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) =
      P.support.sup fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have hg := H.iterated_derivation_evaluation 0 ρ (small_element_has_positive_valuation h0 h1) (P.comp (C ρ * X))
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X) = z := by
    have : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 h0
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  rw [aeval_comp, hz] at hg
  rw [hg]
  have hs : (P.comp (C ρ * X)).support = P.support := by
    ext n
    simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, h0]
  rw [hs]
  simp only [comp_C_mul_X_coeff]

theorem log_norm_of_power_product {p : ℕ} [Fact p.Prime] {t ρ : PadicAlgCl p} (ht : t ≠ 0) (h0 : ρ ≠ 0)
    (n : ℕ) : Real.log ‖t * ρ ^ n‖ = Real.log ‖t‖ + n * Real.log ‖ρ‖ := by
  rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 ht)
    (pow_ne_zero _ (norm_ne_zero_iff.2 h0)), Real.log_pow]

theorem valuation_of_dominant_coefficient_term {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    {H : extended_valuation_family l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (P : (PadicAlgCl p)[X]) (hg : aeval z P ≠ 0) (k : ℕ) (hk : k ∈ P.support)
    (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff k‖) :
    log_cubed_bound (w (aeval z P)) = Real.log ‖P.coeff k‖ := by
  have hP : P ≠ 0 := by rintro rfl; exact hg (by simp)
  have kernel_nonzero_3 := Polynomial.support_nonempty.2 hP
  have h_pair_elim : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply le_antisymm
  · apply germ_valuation_upper_bound_gives_value_bound hw hg
    intro ρ h0 h1
    obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup P.support kernel_nonzero_3
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)))
    have preservation : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
    rw [valuation_of_polynomial_eval_via_coefficients H h0 h1, e, H.norm, log_norm_of_power_product preservation h0]
    have h2 : Real.log ‖P.coeff m‖ ≤ Real.log ‖P.coeff k‖ :=
      Real.log_le_log (norm_pos_iff.2 preservation) (hmax m hm)
    have h3 : (m : ℝ) * Real.log ‖ρ‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith
  · apply germ_valuation_lower_bound_gives_value_bound hw hg _ (P.natDegree : ℝ)
    intro ρ h0 h1
    have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≤ H.v 0 ρ (aeval z P) := by
      rw [valuation_of_polynomial_eval_via_coefficients H h0 h1]
      exact Finset.le_sup
        (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n))) hk
    have h_measure_bound : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero h_pair_elim (pow_ne_zero _ h0)
    have h2 := valuation_log_monotone h_measure_bound hle
    rw [H.norm, log_norm_of_power_product h_pair_elim h0] at h2
    have h3 : (P.natDegree : ℝ) * Real.log ‖ρ‖ ≤ (k : ℝ) * Real.log ‖ρ‖ :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast le_natDegree_of_mem_supp k hk)
        (Real.log_nonpos (norm_nonneg _) h1.le)
    linarith

theorem valuation_of_transcendental_eval_via_coefficients {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p}
    {z : F} {H : extended_valuation_family l D z (0 : PadicAlgCl p)} {w : Valuation F Γ} (hw : H.Germ true w)
    (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    valuation_composed_map w (aeval z P) = P.support.sup fun n => valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
  by_cases hP : P = 0
  · subst hP
    simp [valuation_composed_map_unfold, (valuation_map_eq_zero_iff 0).2 rfl]
  have kernel_nonzero_3 := Polynomial.support_nonempty.2 hP
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖) kernel_nonzero_3
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup P.support kernel_nonzero_3
    (fun n => valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff n)))
  rw [he]
  have hg : aeval z P ≠ 0 := fun h => hz ⟨P, hP, h⟩
  have preservation : P.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
  have h_pair_elim : P.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  apply valuation_composed_map_congruence
  · simp [hg, preservation]
  · rw [valuation_of_dominant_coefficient_term hw P hg k hk hmax, (valuation_of_algebra_map_is_log_norm hw _).1]
    apply le_antisymm
    · have hle : valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≤
          valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff m)) :=
        (Finset.le_sup (f := fun n => valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff n))) hk).trans
          he.le
      have h0 : valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff k)) ≠ 0 := by
        rw [valuation_composed_map_unfold, Ne, valuation_map_eq_zero_iff]
        simp [h_pair_elim]
      have := valuation_log_monotone h0 hle
      rwa [valuation_composed_map_preserves_first_component, valuation_composed_map_preserves_first_component, (valuation_of_algebra_map_is_log_norm hw _).1,
        (valuation_of_algebra_map_is_log_norm hw _).1] at this
    · exact Real.log_le_log (norm_pos_iff.2 preservation) (hmax m hm)

theorem multivariate_aeval_valuation_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (boolean_component_weight : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : A.coeff 0 = 0) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_lt v one_ne_zero
  intro d hd
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) h0
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact moller_character_formula (Finsupp.ext h)
  rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => v (x j ^ d j))
    (Finset.mem_univ i)]
  have h1 : v (x i ^ d i) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le' (hx i) hi
  have h2 : ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  have h3 : v (x i ^ d i) * ∏ j ∈ Finset.univ.erase i, v (x j ^ d j) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (boolean_component_weight _ (hA d))) h3

theorem multivariate_aeval_valuation_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (boolean_component_weight : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_le v
  intro d _
  rw [map_mul, map_prod]
  have h2 : ∏ j, v (x j ^ d j) ≤ 1 :=
    Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one' (hx j).le _
  exact le_trans (mul_le_of_le_one_left' (boolean_component_weight _ (hA d))) h2

theorem multivariate_aeval_valuation_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (boolean_component_weight : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → v (algebraMap (PadicAlgCl p) F t) = 1)
    (x : Fin 3 → F) (hx : ∀ i, v (x i) < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : v (MvPolynomial.aeval x B) = 1 := by
  have hs : MvPolynomial.aeval x B = algebraMap (PadicAlgCl p) F (B.coeff 0) +
      MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0)) := by
    rw [map_sub, MvPolynomial.aeval_C]
    ring
  have hlt : v (MvPolynomial.aeval x (B - MvPolynomial.C (B.coeff 0))) < 1 := by
    apply multivariate_aeval_valuation_lt_one v boolean_component_weight x hx
    · intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · simpa using hB m
    · simp
  rw [hs, Valuation.map_add_eq_of_lt_left _ (by rwa [hv1 _ hB0]), hv1 _ hB0]

theorem germ_elements_bounded_by_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z η : F}
    {H : extended_valuation_family l D z (0 : PadicAlgCl p)} (hH : H.tovaluation_family_structure.tendsto_cubic_bound η) {w : Valuation F Γ}
    (hw : H.Germ true w) (g : F) (hg : g ∈ implies_loc z (0 : PadicAlgCl p) η) : valuation_composed_map w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  by_cases hg0 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B = 0
  · rw [hg0, map_zero]
    exact zero_le'
  rw [valuation_composed_map_unfold]
  apply valuation_log_nonpos_implies_le_one (valuation_map_kills_second_component _)
  rw [valuation_map_preserves_first_component]
  apply germ_valuation_upper_bound_gives_value_bound hw hg0 0
  intro ρ h0 h1
  have boolean_component_weight : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => valuation_log_nonpos_implies_le_one (H.real _ _ _)
      (by rw [H.norm]; exact Real.log_nonpos (norm_nonneg _) ht)
  have hv1 : ∀ t : PadicAlgCl p, ‖t‖ = 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro t ht
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      simp at ht
    refine valuation_log_zero_implies_eq_one ?_ (H.real _ _ _) (by rw [H.norm, ht, Real.log_one])
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact height_of_finite_family_nonneg
  have hz : H.v 0 ρ z < 1 := by
    have hg1 := H.iterated_derivation_evaluation 0 ρ (small_element_has_positive_valuation h0 h1) X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
      sub_zero, map_div₀] at hg1
    have h_scaled_variance : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) < 1 :=
      valuation_log_neg_implies_lt_one (by rw [H.norm]; exact Real.log_neg (norm_pos_iff.2 h0) h1)
    have kernel_nonzero_3 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact h0
    rw [div_eq_one_iff_eq kernel_nonzero_3] at hg1
    rwa [hg1]
  have hx : ∀ i, H.v 0 ρ (![z, algebraMap (PadicAlgCl p) F 0 / z, η] i) < 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simp
    · simpa using hH.small 0 ρ (small_element_has_positive_valuation h0 h1)
  have h_exists_poly := multivariate_aeval_valuation_le_one _ boolean_component_weight _ hx A hA
  have h_mu_prop_2 := multivariate_aeval_valuation_eq_one _ boolean_component_weight hv1 _ hx B hB hB0
  rw [map_div₀, h_mu_prop_2, div_one]
  by_cases h_poly_coeff_nonneg : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) = 0
  · rw [h_poly_coeff_nonneg]
    simp [log_cubed_bound]
  · refine (valuation_log_monotone h_poly_coeff_nonneg h_exists_poly).trans ?_
    simp only [log_cubed_bound, one_ne_zero, ↓reduceDIte]
    exact le_of_eq rfl

theorem valuation_germ_properties_conjunction (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (z η : F)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hE : minimal_polynomial_condition_valuation_derivation_framework z (0 : PadicAlgCl p) η Φ) (H : extended_valuation_family l D z (0 : PadicAlgCl p))
    (hH : H.tovaluation_family_structure.tendsto_cubic_bound η) (w : Valuation F Γ) (hw : H.Germ true w) :
    (∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
        valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) = 0) ∧
      (∀ P : (PadicAlgCl p)[X], valuation_composed_map w (aeval z P) =
        P.support.sup fun n => valuation_composed_map w (algebraMap (PadicAlgCl p) F (P.coeff n))) ∧
      ∀ g ∈ implies_loc z (0 : PadicAlgCl p) η, valuation_composed_map w g ≤ 1 := by
  exact ⟨fun t => valuation_of_algebra_map_is_log_norm hw t, fun P => valuation_of_transcendental_eval_via_coefficients hw hE.free P,
    fun g hg => germ_elements_bounded_by_one hH hw g hg⟩

theorem valuation_le_one_from_nonpositive_log_and_zero_order {γ : Γ} (ho : valuation_int_part γ = 0) (hl : log_cubed_bound γ ≤ 0) : γ ≤ 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_le'
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_le_coe]
    show Multiplicative.toAdd m ≤ 0
    rw [Prod.Lex.le_iff]
    rcases hl.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨by simpa using h, by simp [ho]⟩

theorem valuation_lt_one_from_negative_log_and_zero_order {γ : Γ} (ho : valuation_int_part γ = 0) (hl : log_cubed_bound γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
    show Multiplicative.toAdd m < 0
    rw [Prod.Lex.lt_iff]
    exact Or.inl (by simpa using hl)

theorem integral_element_valuation_le_one_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) : v (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  apply valuation_le_one_from_nonpositive_log_and_zero_order (hr _)
  rw [hn]
  exact Real.log_nonpos (norm_nonneg _) ht

theorem small_norm_element_valuation_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : ‖t‖ < 1) : v (algebraMap (PadicAlgCl p) F t) < 1 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · apply valuation_lt_one_from_negative_log_and_zero_order (hr _)
    rw [hn]
    exact Real.log_neg (norm_pos_iff.2 h0) ht

theorem natural_number_norm_le_one_in_padic_closure {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem derivation_quadratic_form_property {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z η : F} (H : extended_valuation_family l D z (0 : PadicAlgCl p))
    (hH : H.tovaluation_family_structure.tendsto_cubic_bound η) (κ c₁ c₂ c₃ : PadicAlgCl p) (hκ : ‖κ‖ = 1) (h₁ : ‖c₁‖ ≤ 1)
    (h₂ : ‖c₂‖ ≤ 1) (h₃ : ‖c₃‖ ≤ 1)
    (hDz : D z = algebraMap (PadicAlgCl p) F κ + algebraMap (PadicAlgCl p) F c₁ * z +
      algebraMap (PadicAlgCl p) F c₂ * η + algebraMap (PadicAlgCl p) F c₃ * η ^ 2) :
    H.valuation_level_and_approximation := by
  have h_nonneg_expression : κ ≠ 0 := by rintro rfl; simp at hκ
  refine ⟨κ, h_nonneg_expression, fun a ρ hadm => ?_⟩
  rw [if_pos rfl, mul_one]
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have hη : H.v a ρ η < 1 := hH.small a ρ hadm
  have ha : ‖a‖ < 1 := by
    rcases hadm.1 with h | rfl
    · exact h.1
    · simp
  have hle : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => integral_element_valuation_le_one_valuation_map_elliptic_points hr hn ht
  have hz : H.v a ρ z < 1 := by
    have hg := H.iterated_derivation_evaluation a ρ hadm (C ρ * X + C a)
    have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hadm.2.1
    have he : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [he] at hg
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 one_ne_zero)]
    intro n _
    apply small_norm_element_valuation_lt_one hr hn
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs with h1 h0
    · omega
    · simpa using hadm.2.2.1
    · simpa using ha
    · simp
  have key : D z / algebraMap (PadicAlgCl p) F κ - 1 = algebraMap (PadicAlgCl p) F κ⁻¹ *
      (algebraMap (PadicAlgCl p) F c₁ * z + algebraMap (PadicAlgCl p) F c₂ * η +
        algebraMap (PadicAlgCl p) F c₃ * η ^ 2) := by
    have : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using h_nonneg_expression
    rw [hDz, map_inv₀]
    field_simp
    ring
  rw [key, map_mul]
  refine Right.mul_lt_one_of_le_of_lt (hle _ (by rw [norm_inv, hκ, inv_one])) ?_
  refine (H.v a ρ).map_add_lt ((H.v a ρ).map_add_lt ?_ ?_) ?_
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₁) hz
  · rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ h₂) hη
  · rw [map_mul, map_pow, pow_two]
    exact Right.mul_lt_one_of_le_of_lt (hle _ h₃) (Right.mul_lt_one_of_le_of_lt hη.le hη)

theorem derivation_y_formula_from_x_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hD : elliptic_curve_data_valuation_derivation_framework D α x y)
    (hx : D x ≠ 0) : D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have h := congrArg D hD.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hf := hD.field
  have : D x * (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    rw [hf] at h ⊢
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)

theorem p_adic_derivation_valuation_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i)) :
    ∀ i, (H i).valuation_level_and_approximation := by
  intro i
  have hx : D x ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hF.ker x h0
    exact hD.free (hc ▸ isAlgebraic_algebraMap c)
  have h_d_eq_eval := derivation_y_formula_from_x_relation hD hx
  have h2n : ‖(2 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natural_number_norm_le_one_in_padic_closure (p := p) 2
  have h_arith_eq : ‖(3 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natural_number_norm_le_one_in_padic_closure (p := p) 3
  have h_sixth_inverse_le : ‖(6 : PadicAlgCl p)‖ ≤ 1 := by exact_mod_cast natural_number_norm_le_one_in_padic_closure (p := p) 6
  cases i with
  | none =>
    have hy : y ≠ 0 := by
      intro hy0
      have h := hD.eq
      rw [hy0] at h
      have hx0 : x = algebraMap (PadicAlgCl p) F 0 := by
        rw [map_zero]
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by rw [← h]; ring)
      exact hD.free (hx0 ▸ isAlgebraic_algebraMap 0)
    refine derivation_quadratic_form_property (H none) (hH none) (-1) (-α) (-2) 0 (by simp)
      (by simpa using h1) (by simpa using h2n) (by simp) ?_
    show D (x / y) = _ + _ * (x / y) + _ * y⁻¹ + _ * y⁻¹ ^ 2
    rw [Derivation.leibniz_div, hD.field, h_d_eq_eval]
    simp only [map_neg, map_one, map_zero, smul_eq_mul, map_ofNat, zero_mul, add_zero]
    field_simp
    linear_combination 3 * hD.eq
  | some q =>
    obtain ⟨he, ha, hb⟩ := q.out.2
    by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
    · refine derivation_quadratic_form_property (H (some q)) (hH (some q)) (2 * (rep q).2 + α * (rep q).1 + 1)
        α 2 0 hs h1 h2n (by simp) ?_
      simp only [elliptic_curve_x_map, elliptic_curve_y_map, if_pos hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hD.field]
      simp only [map_add, map_mul, map_ofNat, map_one, map_zero, zero_mul, add_zero]
      ring
    · have hs' : ‖α * (rep q).2 - 3 * (rep q).1 ^ 2‖ = 1 :=
        (p_adic_norm_disjunction_under_cubic p α (rep q).1 (rep q).2 h1 h2 he ha hb).resolve_left hs
      refine derivation_quadratic_form_property (H (some q)) (hH (some q)) (3 * (rep q).1 ^ 2 - α * (rep q).2)
        (-α) (6 * (rep q).1) 3 (by rw [← norm_neg, neg_sub]; exact hs') (by simpa using h1)
        (by rw [norm_mul]; exact mul_le_one₀ h_sixth_inverse_le (norm_nonneg _) ha) h_arith_eq ?_
      simp only [elliptic_curve_x_map, elliptic_curve_y_map, if_neg hs]
      rw [map_sub, Derivation.map_algebraMap, sub_zero, h_d_eq_eval]
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]
      ring

def gauss_norm_property {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    (s : F) : Prop :=
  ∀ P : K[X], W (aeval s P) = P.support.sup fun n => W (algebraMap K F (P.coeff n))

theorem mul_lt_mul_right_ordered {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem gauss_norm_coeff_le_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : gauss_norm_property (K := K) W s) (P : K[X]) (n : ℕ) :
    W (algebraMap K F (P.coeff n)) ≤ W (aeval s P) := by
  by_cases h : P.coeff n = 0
  · simp [h]
  · rw [hG P]
    exact Finset.le_sup (f := fun n => W (algebraMap K F (P.coeff n))) (mem_support_iff.2 h)

theorem gauss_norm_shift_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {s : F} (hG : gauss_norm_property (K := K) W s) (r : K) :
    W (s - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hs : W s = 1 := by
    have := hG X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one] at this
    simpa using this
  have he : aeval s (X - C r) = s - algebraMap K F r := by simp
  apply le_antisymm
  · exact (W.map_sub _ _).trans (by rw [hs])
  · apply max_le
    · have := gauss_norm_coeff_le_valuation hG (X - C r) 1
      rw [he] at this
      simpa using this
    · have := gauss_norm_coeff_le_valuation hG (X - C r) 0
      rw [he] at this
      simpa using this

theorem gauss_norm_polynomial_factorization {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (W : Valuation F Γ) (s : F) (P : K[X]) :
    W (aeval s P) = W (algebraMap K F P.leadingCoeff) *
      (P.roots.map fun r => W (s - algebraMap K F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  simp [map_multiset_prod, Multiset.map_map]

theorem gauss_norm_transfer {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {W : Valuation F Γ} {s t : F} (hG : gauss_norm_property (K := K) W s)
    (ht : ∀ r : K, W (t - algebraMap K F r) = max 1 (W (algebraMap K F r))) :
    gauss_norm_property (K := K) W t := by
  intro P
  rw [← hG P, gauss_norm_polynomial_factorization, gauss_norm_polynomial_factorization]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  rw [ht, gauss_norm_shift_valuation hG]

theorem gauss_norm_perturbation_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {z : F} (hG : gauss_norm_property (K := K) W z) (b : K) (hb : W (algebraMap K F b) ≤ 1)
    (r : K) : W (z + algebraMap K F b - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have he : z + algebraMap K F b - algebraMap K F r = z - algebraMap K F (r - b) := by
    rw [map_sub]; ring
  rw [he, gauss_norm_shift_valuation hG, map_sub]
  by_cases h : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left h, max_eq_left (W.map_sub_le h hb)]
  · rw [not_le] at h
    rw [W.map_sub_eq_of_lt_left (lt_of_le_of_lt hb h)]

theorem elliptic_curve_valuation_shift {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : gauss_norm_property (K := K) W y)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hy : W y = 1 := by simpa using gauss_norm_shift_valuation hG 0
  have hx : W x ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h0 : W x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
    have hb : W (y + algebraMap K F α * x + 1) ≤ W x := by
      refine W.map_add_le (W.map_add_le (by rw [hy]; exact h.le) ?_) (by rw [map_one]; exact h.le)
      rw [map_mul]; exact mul_le_of_le_one_left' hα
    have h3 : W x ^ 3 ≤ W x := by
      rw [← map_pow, ← heq, show y ^ 2 + algebraMap K F α * x * y + y =
        y * (y + algebraMap K F α * x + 1) by ring, map_mul, hy, one_mul]
      exact hb
    have h1 : W x < W x ^ 3 := by
      calc W x = 1 * W x := (one_mul _).symm
        _ < W x * W x := mul_lt_mul_right_ordered h h0
        _ ≤ W x * W x * W x := le_mul_of_one_le_right' h.le
        _ = W x ^ 3 := by rw [pow_succ, pow_two]
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hx hr)
    by_contra h
    rw [not_le] at h
    have key : aeval y (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) = (x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination heq
    have ideal_restriction_norm_bound := gauss_norm_coeff_le_valuation hG (X ^ 2 + C (α * r + 1) * X - C (r ^ 3)) 2
    rw [key] at ideal_restriction_norm_bound
    have hc : (X ^ 2 + C (α * r + 1) * X - C (r ^ 3) : K[X]).coeff 2 = 1 := by
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp
    rw [hc, map_one, map_one] at ideal_restriction_norm_bound
    have hs : W (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y) ≤ 1 :=
        by
      refine W.map_sub_le (W.map_add_le (W.map_add_le ?_ ?_) ?_) ?_
      · rw [map_pow]; exact pow_le_one' hx 2
      · rw [map_mul]; exact mul_le_one' hx hr
      · rw [map_pow]; exact pow_le_one' hr 2
      · rw [map_mul, hy, mul_one]; exact hα
    have : W ((x - algebraMap K F r) *
        (x ^ 2 + x * algebraMap K F r + algebraMap K F r ^ 2 - algebraMap K F α * y)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
    exact absurd ideal_restriction_norm_bound (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (lt_of_le_of_lt hx hr)]

theorem elliptic_curve_valuation_shift_ratio {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hy0 : y ≠ 0) (hG : gauss_norm_property (K := K) W (x / y))
    (hη : W y⁻¹ ≤ 1) (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hα : W (algebraMap K F α) ≤ 1) (r : K) :
    W (x - algebraMap K F r) = max 1 (W (algebraMap K F r)) := by
  have hrel : (x / y) ^ 3 = y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ := by
    have : (x / y) ^ 3 - (y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹) =
        (x ^ 3 - (y ^ 2 + algebraMap K F α * x * y + y)) / y ^ 3 := by
      field_simp
      ring
    rw [heq, sub_self, zero_div, sub_eq_zero] at this
    exact this
  have hz : W (x / y) = 1 := by simpa using gauss_norm_shift_valuation hG 0
  have eta_le_one_2 : W y⁻¹ = 1 := by
    apply le_antisymm hη
    by_contra h
    rw [not_le] at h
    have hb : W (y⁻¹ + 1 + algebraMap K F α * (x / y)) ≤ 1 :=
      W.map_add_le (W.map_add_le hη (by rw [map_one])) (by rw [map_mul, hz, mul_one]; exact hα)
    have : W ((x / y) ^ 3) < 1 := by
      rw [hrel, show y⁻¹ ^ 2 + y⁻¹ + algebraMap K F α * (x / y) * y⁻¹ =
        y⁻¹ * (y⁻¹ + 1 + algebraMap K F α * (x / y)) by ring, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) h
    rw [map_pow, hz, one_pow] at this
    exact lt_irrefl _ this
  have hy1 : W y = 1 := by
    rw [map_inv₀] at eta_le_one_2
    exact inv_eq_one.1 eta_le_one_2
  have hxe : x - algebraMap K F r = (x / y - algebraMap K F r * y⁻¹) * y := by
    field_simp
  rw [hxe, map_mul, hy1, mul_one]
  by_cases hr : W (algebraMap K F r) ≤ 1
  · rw [max_eq_left hr]
    apply le_antisymm (W.map_sub_le hz.le (by rw [map_mul, eta_le_one_2, mul_one]; exact hr))
    by_contra h
    rw [not_le] at h
    rcases hr.lt_or_eq with hlt | h1
    · have : W (x / y - algebraMap K F r * y⁻¹ + algebraMap K F r * y⁻¹) < 1 :=
        W.map_add_lt h (by rw [map_mul, eta_le_one_2, mul_one]; exact hlt)
      rw [sub_add_cancel, hz] at this
      exact lt_irrefl _ this
    · set e := x / y - algebraMap K F r * y⁻¹ with he
      have key : aeval (x / y) (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) =
          e * (x / y + x / y - e + algebraMap K F r +
            algebraMap K F r * algebraMap K F α * (x / y)) := by
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, map_one, he]
        linear_combination (-(algebraMap K F r) ^ 2) * hrel
      have ideal_restriction_norm_bound := gauss_norm_coeff_le_valuation hG
        (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X) 3
      rw [key] at ideal_restriction_norm_bound
      have hc : (-C (r ^ 2) * X ^ 3 + C (1 + r * α) * X ^ 2 + C r * X : K[X]).coeff 3 = -r ^ 2 := by
        rw [coeff_add, coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_C_mul, coeff_C_mul,
          coeff_X_pow, coeff_X_pow, coeff_X]
        simp
      rw [hc, map_neg, W.map_neg, map_pow, map_pow, h1, one_pow] at ideal_restriction_norm_bound
      have hs : W (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y)) ≤ 1 := by
        refine W.map_add_le (W.map_add_le (W.map_sub_le (W.map_add_le hz.le hz.le) h.le) hr) ?_
        rw [map_mul, map_mul, hz, mul_one]
        exact mul_le_one' hr hα
      have : W (e * (x / y + x / y - e + algebraMap K F r +
          algebraMap K F r * algebraMap K F α * (x / y))) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h
      exact absurd ideal_restriction_norm_bound (not_le.2 this)
  · rw [not_le] at hr
    rw [max_eq_right hr.le, W.map_sub_eq_of_lt_right (by rw [map_mul, eta_le_one_2, mul_one, hz]; exact hr),
      map_mul, eta_le_one_2, mul_one]

theorem valuation_unique_max_coefficient {K : Type} [Field K] (v : Valuation K Γ) (a : K[X]) (m : Γ) (hm : m ≠ 0)
    (ha : (a.support.sup fun n => v (a.coeff n)) = m) :
    ∃ d, v (a.coeff d) = m ∧ (∀ n, v (a.coeff n) ≤ m) ∧ ∀ n, d < n → v (a.coeff n) < m := by
  have hle : ∀ n, v (a.coeff n) ≤ m := by
    intro n
    by_cases h : a.coeff n = 0
    · rw [h, map_zero]; exact zero_le
    · rw [← ha]; exact Finset.le_sup (f := fun n => v (a.coeff n)) (mem_support_iff.2 h)
  have kernel_nonzero_3 : a.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sup_empty] at ha
    exact hm (ha.symm.trans rfl)
  obtain ⟨i, hi, i_eq_s⟩ := Finset.exists_mem_eq_sup a.support kernel_nonzero_3 (fun n => v (a.coeff n))
  have hS : (a.support.filter fun n => v (a.coeff n) = m).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨hi, i_eq_s.symm.trans ha⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, hle, fun n hn => ?_⟩
  rcases (hle n).lt_or_eq with h | h
  · exact h
  · exfalso
    have quadratic_form_real_part_nonnegativity : a.coeff n ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact hm h.symm
    have hmem : n ∈ a.support.filter fun n => v (a.coeff n) = m :=
      Finset.mem_filter.2 ⟨mem_support_iff.2 quadratic_form_real_part_nonnegativity, h⟩
    exact absurd (Finset.le_max' _ n hmem) (not_le.2 hn)

theorem product_valuation_dominant_coefficient {K : Type} [Field K] (v : Valuation K Γ) (a b : K[X]) (upper_half_digit reduction_maps_element_into_image : Γ)
    (integrality_from_condition : upper_half_digit ≠ 0) (hmb : reduction_maps_element_into_image ≠ 0) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity : ℕ) (imaginary_part_inequality : v (a.coeff derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden) = upper_half_digit)
    (main_implication_one_holds_number_theoretic_transfer : ∀ n, v (a.coeff n) ≤ upper_half_digit) (analytic_equiv_property_implication : ∀ n, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden < n → v (a.coeff n) < upper_half_digit)
    (hb1 : v (b.coeff fourier_transform_sum_b_identity) = reduction_maps_element_into_image) (hb2 : ∀ n, v (b.coeff n) ≤ reduction_maps_element_into_image)
    (h_growth_bound_5 : ∀ n, fourier_transform_sum_b_identity < n → v (b.coeff n) < reduction_maps_element_into_image) :
    (∀ k, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden + fourier_transform_sum_b_identity < k → v ((a * b).coeff k) < upper_half_digit * reduction_maps_element_into_image) ∧ v ((a * b).coeff (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden + fourier_transform_sum_b_identity)) = upper_half_digit * reduction_maps_element_into_image := by
  have h_j_bound_2 : ∀ i j, (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden < i ∨ fourier_transform_sum_b_identity < j) → v (a.coeff i * b.coeff j) < upper_half_digit * reduction_maps_element_into_image := by
    intro i j hij
    rw [map_mul]
    rcases hij with hi | hj
    · calc v (a.coeff i) * v (b.coeff j) ≤ v (a.coeff i) * reduction_maps_element_into_image := mul_le_mul' le_rfl (hb2 j)
        _ < upper_half_digit * reduction_maps_element_into_image := mul_lt_mul_right_ordered (analytic_equiv_property_implication i hi) hmb
    · calc v (a.coeff i) * v (b.coeff j) ≤ upper_half_digit * v (b.coeff j) := mul_le_mul' (main_implication_one_holds_number_theoretic_transfer i) le_rfl
        _ = v (b.coeff j) * upper_half_digit := mul_comm _ _
        _ < reduction_maps_element_into_image * upper_half_digit := mul_lt_mul_right_ordered (h_growth_bound_5 j hj) integrality_from_condition
        _ = upper_half_digit * reduction_maps_element_into_image := mul_comm _ _
  constructor
  · intro k hk
    rw [coeff_mul]
    apply v.map_sum_lt (mul_ne_zero integrality_from_condition hmb)
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    apply h_j_bound_2
    by_contra h
    push Not at h
    omega
  · rw [coeff_mul]
    have hmem : (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, fourier_transform_sum_b_identity) ∈ Finset.HasAntidiagonal.antidiagonal (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden + fourier_transform_sum_b_identity) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [v.map_sum_eq_of_lt hmem, map_mul, imaginary_part_inequality, hb1]
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hij
    simp only at hij
    show v (a.coeff i * b.coeff j) < v (a.coeff derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden * b.coeff fourier_transform_sum_b_identity)
    rw [map_mul v (a.coeff derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden), imaginary_part_inequality, hb1]
    apply h_j_bound_2
    rcases lt_trichotomy i derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden with h | h | h
    · right; omega
    · exfalso; apply hij.2; rw [Prod.mk.injEq]; omega
    · left; exact h

theorem elliptic_polynomial_valuation_nonvanishing {K : Type} [Field K] (v : Valuation K Γ) (α : K) (hα : v α ≤ 1)
    (a b : K[X]) (m : Γ) (hm : m ≠ 0) (ha : (a.support.sup fun n => v (a.coeff n)) = m)
    (hb : (b.support.sup fun n => v (b.coeff n)) = m) :
    ∃ k, v ((a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff k) = m * m := by
  obtain ⟨derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ := valuation_unique_max_coefficient v a m hm ha
  obtain ⟨fourier_transform_sum_b_identity, hb1, hb2, h_growth_bound_5⟩ := valuation_unique_max_coefficient v b m hm hb
  have hcf : ∀ j, (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)).coeff (j + 3) =
      (a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) -
        (b * b).coeff j := by
    intro j
    rw [coeff_sub, coeff_sub, coeff_X_pow_mul,
      show (C α * X + 1) * (a * b) = C α * (X * (a * b)) + a * b by ring, coeff_add, coeff_C_mul,
      show j + 3 = (j + 2) + 1 from rfl, coeff_X_mul]
  have P := product_valuation_dominant_coefficient v a a m m hm hm derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication
  have Q := product_valuation_dominant_coefficient v a b m m hm hm derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication hb1 hb2 h_growth_bound_5
  have R := product_valuation_dominant_coefficient v b b m m hm hm fourier_transform_sum_b_identity fourier_transform_sum_b_identity hb1 hb2 h_growth_bound_5 hb1 hb2 h_growth_bound_5
  rcases le_or_gt (fourier_transform_sum_b_identity + 2) derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden with h | h
  · obtain ⟨j, hj⟩ : ∃ j, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden + derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden = j + 3 := ⟨derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden + derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden - 3, by omega⟩
    refine ⟨j + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (j + 3)) = m * m := by rw [← hj]; exact P.2
    have t2 : v ((a * b).coeff (j + 2)) < m * m := Q.1 _ (by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : v ((a * b).coeff (j + 3)) < m * m := Q.1 _ (by omega)
    have norm_of_four_lt_t : v ((b * b).coeff j) < m * m := R.1 _ (by omega)
    have height_decrease_and_nor_bound_conclusion : v (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
    have relation_implies_algebraicity_lie_lattice_entry_bounds : v ((a * a).coeff (j + 3) - (α * (a * b).coeff (j + 2) + (a * b).coeff (j + 3))) =
        m * m := by rw [v.map_sub_eq_of_lt_left (by rw [t1]; exact height_decrease_and_nor_bound_conclusion), t1]
    rw [v.map_sub_eq_of_lt_left (by rw [relation_implies_algebraicity_lie_lattice_entry_bounds]; exact norm_of_four_lt_t), relation_implies_algebraicity_lie_lattice_entry_bounds]
  · refine ⟨fourier_transform_sum_b_identity + fourier_transform_sum_b_identity + 3, ?_⟩
    rw [hcf]
    have t1 : v ((a * a).coeff (fourier_transform_sum_b_identity + fourier_transform_sum_b_identity + 3)) < m * m := P.1 _ (by omega)
    have t2 : v ((a * b).coeff (fourier_transform_sum_b_identity + fourier_transform_sum_b_identity + 2)) < m * m := Q.1 _ (by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : v ((a * b).coeff (fourier_transform_sum_b_identity + fourier_transform_sum_b_identity + 3)) < m * m := Q.1 _ (by omega)
    have norm_of_four_lt_t : v ((b * b).coeff (fourier_transform_sum_b_identity + fourier_transform_sum_b_identity)) = m * m := R.2
    have height_decrease_and_nor_bound_conclusion : v (α * (a * b).coeff (fourier_transform_sum_b_identity + fourier_transform_sum_b_identity + 2) + (a * b).coeff (fourier_transform_sum_b_identity + fourier_transform_sum_b_identity + 3)) < m * m :=
      v.map_add_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [v.map_sub_eq_of_lt_right (by rw [norm_of_four_lt_t]; exact (v.map_sub _ _).trans_lt (max_lt t1 height_decrease_and_nor_bound_conclusion)), norm_of_four_lt_t]

theorem elliptic_valuation_sum_max {K F : Type} [Field K] [Field F] [Algebra K F] {W : Valuation F Γ}
    {x y : F} {α : K} (hG : gauss_norm_property (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (a b : K[X]) : W (aeval x a + aeval x b * y) = max (W (aeval x a)) (W (aeval x b)) := by
  have hx : W x = 1 := by simpa using gauss_norm_shift_valuation hG 0
  have hαx : W (algebraMap K F α * x + 1) ≤ 1 :=
    W.map_add_le (by rw [map_mul, hx, mul_one]; exact hα) (by rw [map_one])
  have hy : W y = 1 := by
    have hfac : W y * W (y + (algebraMap K F α * x + 1)) = 1 := by
      rw [← map_mul, show y * (y + (algebraMap K F α * x + 1)) = x ^ 3 by linear_combination heq,
        map_pow, hx, one_pow]
    rcases lt_trichotomy (W y) 1 with h | h | h
    · exfalso
      have : W y * W (y + (algebraMap K F α * x + 1)) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' (W.map_add_le h.le hαx)) h
      rw [hfac] at this
      exact lt_irrefl _ this
    · exact h
    · exfalso
      rw [W.map_add_eq_of_lt_left (lt_of_le_of_lt hαx h)] at hfac
      have h0 : W y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
      have : 1 * W y < W y * W y := mul_lt_mul_right_ordered h h0
      rw [one_mul, hfac] at this
      exact absurd (lt_trans h this) (lt_irrefl _)
  have eval_ne_zero : W (aeval x b * y) = W (aeval x b) := by rw [map_mul, hy, mul_one]
  rcases lt_trichotomy (W (aeval x a)) (W (aeval x b)) with h | h | h
  · rw [W.map_add_eq_of_lt_right (by rw [eval_ne_zero]; exact h), eval_ne_zero, max_eq_right h.le]
  · rw [← h, max_self]
    apply le_antisymm (W.map_add_le le_rfl (by rw [eval_ne_zero, h]))
    by_contra hlt
    rw [not_le] at hlt
    by_cases hm : W (aeval x a) = 0
    · rw [hm] at hlt; exact not_lt_zero hlt
    have hy' : W (-(algebraMap K F α * x + 1) - y) ≤ 1 :=
      W.map_sub_le (by rw [W.map_neg]; exact hαx) hy.le
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    have hA' : W (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) ≤ W (aeval x a) :=
      W.map_add_le le_rfl (by rw [map_mul, ← h]; exact mul_le_of_le_one_right' hy')
    have h_max_lt : W (aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b))) <
        W (aeval x a) * W (aeval x a) := by
      rw [← hN, map_mul]
      calc _ ≤ W (aeval x a + aeval x b * y) * W (aeval x a) := mul_le_mul' le_rfl hA'
        _ < W (aeval x a) * W (aeval x a) := mul_lt_mul_right_ordered hlt hm
    obtain ⟨k, hk⟩ := elliptic_polynomial_valuation_nonvanishing (W.comap (algebraMap K F)) α hα a b (W (aeval x a)) hm
      (by rw [hG a]; rfl) (by rw [h, hG b]; rfl)
    have := gauss_norm_coeff_le_valuation hG (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) k
    rw [← Valuation.comap_apply, hk] at this
    exact absurd h_max_lt (not_lt.2 this)
  · rw [W.map_add_eq_of_lt_left (by rw [eval_ne_zero]; exact h), max_eq_left h.le]

theorem elliptic_field_element_rational_form {K F : Type} [Field K] [Field F] [Algebra K F] (W : Valuation F Γ)
    {x y : F} {α : K} (hG : gauss_norm_property (K := K) W x)
    (heq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3) (hα : W (algebraMap K F α) ≤ 1)
    (hgen : K⟮x, y⟯ = ⊤) (g : F) :
    ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c := by
  have hg : g ∈ K⟮x, y⟯ := by rw [hgen]; exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K
    (p := fun g _ => ∃ a b c : K[X], aeval x c ≠ 0 ∧ g = (aeval x a + aeval x b * y) / aeval x c)
    ?_ ?_ ?_ ?_ ?_ hg
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨X, 0, 1, by simp, by simp⟩
    · exact ⟨0, 1, 1, by simp, by simp⟩
  · intro t
    exact ⟨C t, 0, 1, by simp, by simp⟩
  · rintro _ _ _ _ ⟨a1, g23_has_valuation_one, c1, hc1, rfl⟩ ⟨a2, product_le_exponential, c2, norm_inv_two_complex_le_one, rfl⟩
    refine ⟨a1 * c2 + a2 * c1, g23_has_valuation_one * c2 + product_le_exponential * c1, c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 norm_inv_two_complex_le_one, ?_⟩
    rw [div_add_div _ _ hc1 norm_inv_two_complex_le_one]
    simp only [map_add, map_mul]
    ring
  · rintro _ _ ⟨a, b, c, hc, rfl⟩
    by_cases h0 : aeval x a + aeval x b * y = 0
    · exact ⟨0, 0, 1, by simp, by rw [h0, zero_div, inv_zero]; simp⟩
    have heq' : (-(algebraMap K F α * x + 1) - y) ^ 2 +
        algebraMap K F α * x * (-(algebraMap K F α * x + 1) - y) +
        (-(algebraMap K F α * x + 1) - y) = x ^ 3 := by linear_combination heq
    have kernel_nonzero_3 : aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y) ≠ 0 := by
      intro h'
      have hc := elliptic_valuation_sum_max hG heq' hα a b
      rw [h', map_zero] at hc
      have hA : aeval x a = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_left _ _) zero_le)
      have hB : aeval x b = 0 := (W.zero_iff).1 (le_antisymm (hc ▸ le_max_right _ _) zero_le)
      apply h0
      rw [hA, hB, zero_mul, add_zero]
    have hN : (aeval x a + aeval x b * y) *
        (aeval x a + aeval x b * (-(algebraMap K F α * x + 1) - y)) =
        aeval x (a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (-(aeval x b * aeval x b)) * heq
    refine ⟨c * a - c * b * (C α * X + 1), -(c * b),
      a * a - (C α * X + 1) * (a * b) - X ^ 3 * (b * b),
      by rw [← hN]; exact mul_ne_zero h0 kernel_nonzero_3, ?_⟩
    rw [← hN, inv_div]
    rw [div_eq_div_iff h0 (mul_ne_zero h0 kernel_nonzero_3)]
    simp only [map_sub, map_add, map_mul, map_neg, aeval_X, aeval_C, map_one]
    ring
  · rintro _ _ _ _ ⟨a1, g23_has_valuation_one, c1, hc1, rfl⟩ ⟨a2, product_le_exponential, c2, norm_inv_two_complex_le_one, rfl⟩
    refine ⟨a1 * a2 + g23_has_valuation_one * product_le_exponential * X ^ 3, a1 * product_le_exponential + a2 * g23_has_valuation_one - g23_has_valuation_one * product_le_exponential * (C α * X + 1), c1 * c2,
      by rw [map_mul]; exact mul_ne_zero hc1 norm_inv_two_complex_le_one, ?_⟩
    rw [div_mul_div_comm]
    congr 1
    · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
      linear_combination (aeval x g23_has_valuation_one * aeval x product_le_exponential) * heq
    · rw [map_mul]

theorem p_adic_valuation_log_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) (ht : ‖t‖ ≤ 1) : valuation_composed_map w (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rw [valuation_composed_map_unfold]
  by_cases h0 : t = 0
  · simp [h0]
  have kernel_nonzero_3 : w (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simp [h0]
  have hl := h t
  induction hγ : w (algebraMap (PadicAlgCl p) F t) using WithZero.recZeroCoe with
  | zero => exact absurd hγ kernel_nonzero_3
  | coe m =>
    rw [hγ] at hl
    simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    rw [valuation_map_unfold, show (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
      Prod.Lex.toLex_le_toLex]
    have : Real.log ‖t‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) ht
    rcases this.lt_or_eq with h1 | h1
    · exact Or.inl (by rw [hl]; exact h1)
    · exact Or.inr ⟨by rw [hl]; exact h1, le_rfl⟩

theorem valuation_agrees_on_padic_algcl (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w w' : Valuation F Γ)
    (h : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (h' : ∀ t : PadicAlgCl p, log_cubed_bound (w' (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) :
    valuation_composed_map w (algebraMap (PadicAlgCl p) F t) = valuation_composed_map w' (algebraMap (PadicAlgCl p) F t) := by
  rw [valuation_composed_map_unfold, valuation_composed_map_unfold]
  exact valuation_map_congruence (by simp) (by rw [h t, h' t])

theorem valuation_independent_of_index (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i))
    (w : main_hypothesis_structure_valuation_geometric_conditions_2 α → Valuation F Γ) (hw : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).Germ true (w i)) (hwa : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, approximation_sequence p (w i) ((H i).δ 0))
    (hwv : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) g, ∃ t : PadicAlgCl p, log_cubed_bound (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ i j g, log_cubed_bound (w i g) = log_cubed_bound (w j g) := by
  intro i j g
  have h_idempotent := fun i : main_hypothesis_structure_valuation_geometric_conditions_2 α => valuation_germ_properties_conjunction p F D l (elliptic_curve_x_map x y i) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i) (hE i) (H i)
    (hH i) (w i) (hw i)
  have hcst : ∀ i t, log_cubed_bound (w i (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun i t => ((h_idempotent i).1 t).1
  have h_alpha_bound : ∀ i, valuation_composed_map (w i) (algebraMap (PadicAlgCl p) F α) ≤ 1 :=
    fun i => p_adic_valuation_log_bound p (w i) (hcst i) α h1
  have hy0 : y ≠ 0 := (derivation_transcendence_and_degree_conclusion p F D α x y hD).1
  have scaled_denominator_result : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, gauss_norm_property (K := PadicAlgCl p) (valuation_composed_map (w i)) x := by
    rintro (_ | q)
    · have hG : gauss_norm_property (K := PadicAlgCl p) (valuation_composed_map (w none)) (x / y) := (h_idempotent none).2.1
      have hη : valuation_composed_map (w none) y⁻¹ ≤ 1 := by
        refine (h_idempotent none).2.2 (elliptic_curve_y_map x y (none : main_hypothesis_structure_valuation_geometric_conditions_2 α))
          ⟨MvPolynomial.X 2, 1, fun m => ?_, fun m => ?_, by simp, by simp [elliptic_curve_y_map]⟩
        · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
        · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
      exact gauss_norm_transfer hG (elliptic_curve_valuation_shift_ratio hy0 hG hη hD.eq (h_alpha_bound none))
    · have hG := (h_idempotent (some q)).2.1
      by_cases hq : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · have e : elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
          simp [elliptic_curve_x_map, hq]
        rw [e] at hG
        refine gauss_norm_transfer hG (fun r => ?_)
        have := gauss_norm_perturbation_valuation hG (rep q).1
          (p_adic_valuation_log_bound p (w (some q)) (hcst _) _ q.out.2.2.1) r
        rwa [sub_add_cancel] at this
      · have e : elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
          simp [elliptic_curve_x_map, hq]
        rw [e] at hG
        have h_g_exists : gauss_norm_property (K := PadicAlgCl p) (valuation_composed_map (w (some q))) y := by
          refine gauss_norm_transfer hG (fun r => ?_)
          have := gauss_norm_perturbation_valuation hG (rep q).2
            (p_adic_valuation_log_bound p (w (some q)) (hcst _) _ q.out.2.2.2) r
          rwa [sub_add_cancel] at this
        exact gauss_norm_transfer h_g_exists (elliptic_curve_valuation_shift h_g_exists hD.eq (h_alpha_bound _))
  obtain ⟨a, b, c, hc, rfl⟩ :=
    elliptic_field_element_rational_form (valuation_composed_map (w none)) (scaled_denominator_result none) hD.eq (h_alpha_bound none) hD.gen g
  have hP : ∀ (k : main_hypothesis_structure_valuation_geometric_conditions_2 α) (P : (PadicAlgCl p)[X]),
      valuation_composed_map (w k) (aeval x P) = valuation_composed_map (w none) (aeval x P) := by
    intro k P
    rw [scaled_denominator_result k P, scaled_denominator_result none P]
    exact Finset.sup_congr rfl
      (fun n _ => valuation_agrees_on_padic_algcl p (w k) (w none) (hcst k) (hcst none) _)
  rw [← valuation_composed_map_preserves_first_component (w i), ← valuation_composed_map_preserves_first_component (w j), Valuation.map_div, Valuation.map_div,
    elliptic_valuation_sum_max (scaled_denominator_result i) hD.eq (h_alpha_bound i), elliptic_valuation_sum_max (scaled_denominator_result j) hD.eq (h_alpha_bound j),
    hP i a, hP i b, hP i c, hP j a, hP j b, hP j c]

theorem finite_support_sum_swap {I A : Type} (S : Set A) (f : I → ℤ) (e : I → A → ℤ)
    (hloc : ∀ i, {a | a ∈ S ∧ e i a ≠ 0}.Finite ∧ f i = ∑ᶠ (a : A) (_ : a ∈ S), e i a)
    (h_lifting_valuation_bound : {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0}.Finite ∧
      ∑ᶠ (q : I × A) (_ : q.2 ∈ S), e q.1 q.2 = 0) :
    {i | f i ≠ 0}.Finite ∧ ∑ᶠ i, f i = 0 := by
  set E : I × A → ℤ := fun q => if q.2 ∈ S then e q.1 q.2 else 0 with hE
  have hsupp : Function.support E = {q : I × A | q.2 ∈ S ∧ e q.1 q.2 ≠ 0} := by
    ext q
    simp only [Function.mem_support, hE, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  have hfin : (Function.support E).Finite := by rw [hsupp]; exact h_lifting_valuation_bound.1
  have hf : ∀ i, f i = ∑ᶠ a, E (i, a) := by
    intro i
    rw [(hloc i).2]
    refine finsum_congr fun a => ?_
    rw [finsum_eq_if]
  constructor
  · refine (hfin.image Prod.fst).subset fun i hi => ?_
    have kernel_nonzero_3 : ∑ᶠ a, E (i, a) ≠ 0 := by rw [← hf i]; exact hi
    by_contra hno
    apply kernel_nonzero_3
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    by_contra ha
    exact hno ⟨(i, a), ha, rfl⟩
  · have h1 : ∑ᶠ i, f i = ∑ᶠ (i : I) (a : A), E (i, a) := finsum_congr hf
    rw [h1, ← finsum_curry E hfin]
    rw [← h_lifting_valuation_bound.2]
    refine finsum_congr fun q => ?_
    rw [finsum_eq_if]

theorem valuation_sum_over_indices_vanishes (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p)
    (x y : F) (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p))
    (w : main_hypothesis_structure_valuation_geometric_conditions_2 α → Valuation F Γ)
    (hloc : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (g : F), g ≠ 0 →
      {a : PadicAlgCl p | stabilized_up_to_n (0 : PadicAlgCl p) a ∧ valuation_int_part ((H i).u a g) ≠ 0}.Finite ∧
        valuation_int_part (w i g) = ∑ᶠ (a : PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) a), valuation_int_part ((H i).u a g))
    (h_lifting_valuation_bound : ∀ g : F, g ≠ 0 →
      {q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p | stabilized_up_to_n (0 : PadicAlgCl p) q.2 ∧ valuation_int_part ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) q.2), valuation_int_part ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | valuation_int_part (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, valuation_int_part (w i g) = 0 := by
  intro g
  by_cases hg : g = 0
  · subst hg
    have h0 : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]
    simp [h0]
  · exact finite_support_sum_swap {a : PadicAlgCl p | stabilized_up_to_n (0 : PadicAlgCl p) a} (fun i => valuation_int_part (w i g))
      (fun i a => valuation_int_part ((H i).u a g)) (fun i => hloc i g hg) (h_lifting_valuation_bound g hg)

theorem unit_valuation_components_zero : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  show log_cubed_bound (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 ∧
    valuation_int_part (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ)))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0
  simp [log_cubed_bound, valuation_int_part]

theorem zero_components_implies_one {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, hl, ho]

theorem zero_log_component_positive_order_component {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact zero_lt_one
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨hl, by omega⟩

theorem log_component_monotone {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe n =>
      simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      have h' : Multiplicative.toAdd m ≤ Multiplicative.toAdd n := WithZero.coe_le_coe.1 h
      rcases Prod.Lex.le_iff.1 h' with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

theorem valuation_components_additive_on_product {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b ∧ valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  induction a using WithZero.recZeroCoe with
  | zero => exact absurd rfl ha
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd rfl hb
    | coe n =>
      rw [← WithZero.coe_mul]
      simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul,
        ofLex_add, Prod.fst_add, Prod.snd_add]
      constructor <;> first | trivial | ring | simp | (simp; ring)

theorem valuation_components_negate_on_inverse (a : Γ) : log_cubed_bound a⁻¹ = -log_cubed_bound a ∧ valuation_int_part a⁻¹ = -valuation_int_part a := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [log_cubed_bound, valuation_int_part]
  | coe m =>
    rw [← WithZero.coe_inv]
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_inv,
      ofLex_neg, Prod.fst_neg, Prod.snd_neg]
    constructor <;> first | trivial | rfl | ring | simp

theorem valuation_components_additive_on_multiset_prod (s : Multiset Γ) (hs : ∀ γ ∈ s, γ ≠ 0) :
    s.prod ≠ 0 ∧ log_cubed_bound s.prod = (s.map log_cubed_bound).sum ∧ valuation_int_part s.prod = (s.map valuation_int_part).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using unit_valuation_components_zero
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, h1, h2⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons]
    obtain ⟨e1, e2⟩ := valuation_components_additive_on_product ha h0
    exact ⟨mul_ne_zero ha h0, by rw [e1, h1], by rw [e2, h2]⟩

theorem valuation_of_polynomial_evaluation_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z : F) (P : (PadicAlgCl p)[X]) :
    v (aeval z P) = v (algebraMap (PadicAlgCl p) F P.leadingCoeff) *
      (P.roots.map fun r => v (z - algebraMap (PadicAlgCl p) F r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, aeval_C, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

theorem indicator_sum_equals_count {K : Type} [DecidableEq K] (a : K) (s : Multiset K) :
    (s.map fun r => if r = a then (1 : ℤ) else 0).sum = (s.count a : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem trivial_valuation_on_nonzero_algebraic_element {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u)
    {c : PadicAlgCl p} (hc : c ≠ 0) : u (algebraMap (PadicAlgCl p) F c) = 1 :=
  zero_components_implies_one ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem valuation_of_shift_is_indicator {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : valuation_int_part (u (z - algebraMap (PadicAlgCl p) F a)) = 1) (r : PadicAlgCl p) :
    u (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      valuation_int_part (u (z - algebraMap (PadicAlgCl p) F r)) = if r = a then 1 else 0 := by
  by_cases hr : r = a
  · subst hr
    refine ⟨fun h => ?_, by simp [ha]⟩
    rw [h] at ha
    simp [valuation_int_part] at ha
  · have hc := trivial_valuation_on_nonzero_algebraic_element hu (sub_ne_zero.2 (Ne.symm hr))
    have hlt : u (z - algebraMap (PadicAlgCl p) F a) < u (algebraMap (PadicAlgCl p) F (a - r)) := by
      rw [hc]
      exact zero_log_component_positive_order_component (hu.1 _) (by rw [ha]; norm_num)
    have he : z - algebraMap (PadicAlgCl p) F r =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - r) := by
      rw [map_sub]; ring
    rw [he, Valuation.map_add_eq_of_lt_right _ hlt, hc]
    simp [hr, unit_valuation_components_zero.2]

theorem valuation_of_polynomial_via_root_count {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) (z : F)
    (a : PadicAlgCl p) (ha : valuation_int_part (u (z - algebraMap (PadicAlgCl p) F a)) = 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    u (aeval z P) ≠ 0 ∧ valuation_int_part (u (aeval z P)) = (P.roots.count a : ℤ) := by
  rw [valuation_of_polynomial_evaluation_valuation_map_elliptic_points]
  have hc : u (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := valuation_components_additive_on_multiset_prod (P.roots.map fun r => u (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (valuation_of_shift_is_indicator hu z a ha r).1)
  obtain ⟨_, e2⟩ := valuation_components_additive_on_product hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e2, hm.2.2, hu.2, zero_add, Multiset.map_map, ← indicator_sum_equals_count]
  congr 1
  exact Multiset.map_congr rfl fun r _ => (valuation_of_shift_is_indicator hu z a ha r).2

theorem valuation_of_linear_factor_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (rho_cont_diff : ‖ρ‖ < 1)
    (r : PadicAlgCl p) :
    H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r) ≠ 0 ∧
      log_cubed_bound (H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r)) = Real.log (max ‖ρ‖ ‖r‖) := by
  have hA : good_sequence_properties (0 : PadicAlgCl p) 0 ρ := ⟨Or.inr rfl, hρ, rho_cont_diff, by simpa [norm_pos_iff] using hρ⟩
  have hg := H.iterated_derivation_evaluation 0 ρ hA (C ρ * X - C r)
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hl : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (C ρ * X - C r) = z - algebraMap (PadicAlgCl p) F r := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    rw [mul_div_cancel₀ _ hι]
  rw [hl] at hg
  have total_coeff_degree : (C ρ * X - C r).natDegree < 2 := by
    have : (C ρ * X - C r).natDegree ≤ 1 := by compute_degree
    omega
  have hsup : (C ρ * X - C r).support.sup
      (fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ⊔ H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n hn
      have hn2 := Finset.mem_range.1 (supp_subset_range total_coeff_degree hn)
      interval_cases n <;> simp
    · apply sup_le
      · by_cases hr : r = 0
        · simp [hr]
        · have h0 : (0 : ℕ) ∈ (C ρ * X - C r).support := by
            rw [Polynomial.mem_support_iff]; simp [hr]
          have := Finset.le_sup
            (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h0
          simpa using this
      · have h1 : (1 : ℕ) ∈ (C ρ * X - C r).support := by
          rw [Polynomial.mem_support_iff]; simp [hρ]
        have := Finset.le_sup
          (f := fun n => H.v 0 ρ (algebraMap (PadicAlgCl p) F ((C ρ * X - C r).coeff n))) h1
        simpa using this
  rw [hsup] at hg
  rw [hg]
  have h_weight_cond : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hι
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  refine ⟨ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_weight_cond) le_sup_right), ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp [H.norm]
  · have finrank_pos_4 : 0 < ‖r‖ := norm_pos_iff.2 hr
    have coord_i_le_k_sq : H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (neg_ne_zero.2 hr))
    rcases le_total (H.v 0 ρ (algebraMap (PadicAlgCl p) F (-r)))
      (H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) with h | h
    · rw [sup_eq_right.2 h, H.norm]
      have h' := log_component_monotone coord_i_le_k_sq h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_left ((Real.log_le_log_iff finrank_pos_4 rho_pos).1 h')]
    · rw [sup_eq_left.2 h, H.norm, norm_neg]
      have h' := log_component_monotone h_weight_cond h
      rw [H.norm, H.norm, norm_neg] at h'
      rw [max_eq_right ((Real.log_le_log_iff rho_pos finrank_pos_4).1 h')]

theorem valuation_of_polynomial_eval_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z (0 : PadicAlgCl p)) (ρ : PadicAlgCl p) (hρ : ρ ≠ 0) (rho_cont_diff : ‖ρ‖ < 1)
    (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    H.v 0 ρ (aeval z P) ≠ 0 ∧ log_cubed_bound (H.v 0 ρ (aeval z P)) =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r => Real.log (max ‖ρ‖ ‖r‖)).sum := by
  rw [valuation_of_polynomial_evaluation_valuation_map_elliptic_points]
  have hc : H.v 0 ρ (algebraMap (PadicAlgCl p) F P.leadingCoeff) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP))
  have hm := valuation_components_additive_on_multiset_prod
    (P.roots.map fun r => H.v 0 ρ (z - algebraMap (PadicAlgCl p) F r))
    (by
      intro γ hγ
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hγ
      exact (valuation_of_linear_factor_valuation_map_elliptic_points H ρ hρ rho_cont_diff r).1)
  obtain ⟨e1, _⟩ := valuation_components_additive_on_product hc hm.1
  refine ⟨mul_ne_zero hc hm.1, ?_⟩
  rw [e1, hm.2.1, H.norm, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ => (valuation_of_linear_factor_valuation_map_elliptic_points H ρ hρ rho_cont_diff r).2

theorem log_max_multiset_decomposition {K : Type} [NormedField K] (s : Multiset K) (R : ℝ) (hR1 : R < 1)
    (hs : ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ < R) :
    (s.map fun r => Real.log (max R ‖r‖)).sum =
      ((s.filter fun r => ‖r‖ < 1).card : ℝ) * Real.log R +
        ((s.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (fun r => ‖r‖ < 1) s]
  rw [Multiset.map_add, Multiset.sum_add]
  congr 1
  · rw [Multiset.map_congr rfl (g := fun _ => Real.log R) (fun r hr => by
        have h := Multiset.mem_filter.1 hr
        rw [max_eq_left (hs r h.1 h.2).le])]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
    have h := Multiset.mem_filter.1 hr
    rw [max_eq_right (by linarith [not_lt.1 h.2])]

theorem exists_bound_below_one {K : Type} [NormedField K] (s : Multiset K) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ∈ s, ‖r‖ < 1 → ‖r‖ ≤ t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by norm_num, by simp⟩
  | cons b s ih =>
    obtain ⟨t, ht, height_one_spectrum_of_maximal⟩ := ih
    by_cases hb : ‖b‖ < 1
    · refine ⟨max t ‖b‖, max_lt ht hb, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact le_max_right _ _
      · exact (height_one_spectrum_of_maximal r hr hr1).trans (le_max_left _ _)
    · refine ⟨t, ht, fun r hr hr1 => ?_⟩
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact absurd hr1 hb
      · exact height_one_spectrum_of_maximal r hr hr1

theorem exists_two_padic_elements_below_one (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : t < 1) :
    ∃ ρ₁ ρ₂ : PadicAlgCl p, ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ t < ‖ρ₁‖ ∧ ‖ρ₁‖ < ‖ρ₂‖ ∧ ‖ρ₂‖ < 1 := by
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hp0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (max_lt ht (by norm_num : (0 : ℝ) < 1))
  have quadratic_form_real_part_nonnegativity : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) quadratic_form_real_part_nonnegativity
  have rho_pow_pos : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hρ]
  have h_delta_bound_4 : ρ ≠ 0 := by
    rintro rfl; rw [zero_pow quadratic_form_real_part_nonnegativity.ne'] at hρ; exact hp0 hρ.symm
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.2 h_delta_bound_4
  have rho_cont_diff : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ n := one_le_pow₀ (not_lt.1 h)
    linarith
  have h_final_bound_4 : max t 0 < ‖ρ‖ := by
    by_contra h
    have : ‖ρ‖ ^ n ≤ (max t 0) ^ n := pow_le_pow_left₀ rho_pos.le (not_lt.1 h) n
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (by norm_num : 0 < 2)
  have nonunit_preservation : ‖σ‖ ^ 2 = ‖ρ‖ := by rw [← norm_pow, hσ]
  have h_sigma_exists : σ ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hσ; exact h_delta_bound_4 hσ.symm
  have pos_diff_sum : 0 < ‖σ‖ := norm_pos_iff.2 h_sigma_exists
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, h_delta_bound_4, h_sigma_exists, lt_of_le_of_lt (le_max_left _ _) h_final_bound_4, by nlinarith, hσ1⟩

theorem finsum_count_eq_card {K : Type} (s : Multiset K) : ∑ᶠ a, (s.count a : ℤ) = s.card := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset) (by
    intro a ha
    rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
    exact Multiset.mem_toFinset.2 ha)]
  rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]

theorem valuation_expansion_finite_sum {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {l : PadicAlgCl p → PadicAlgCl p} {z : F}
    (H : extended_valuation_family l D z (0 : PadicAlgCl p)) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : g ≠ 0) :
    {a : PadicAlgCl p | stabilized_up_to_n (0 : PadicAlgCl p) a ∧ valuation_int_part (H.u a g) ≠ 0}.Finite ∧
      valuation_int_part (w g) = ∑ᶠ (a : PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) a), valuation_int_part (H.u a g) := by
  obtain ⟨P, Q, boolean_component_weight, hu⟩ := H.split g hg
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this]; exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_poly_coeff_nonneg : good_sequence_properties (0 : PadicAlgCl p) 0 (p : PadicAlgCl p) :=
    ⟨Or.inr rfl, hp0, hp1, by simpa [norm_pos_iff] using hp0⟩
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have h := boolean_component_weight 0 _ h_poly_coeff_nonneg
    rw [h0] at h
    simp at h
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have h := boolean_component_weight 0 _ h_poly_coeff_nonneg
    rw [h0] at h
    simp at h
  have hP : P ≠ 0 := fun h => hPz (by simp [h])
  have hQ : Q ≠ 0 := fun h => hQz (by simp [h])
  have hgk : g = g * aeval z Q / aeval z P * aeval z P * (aeval z Q)⁻¹ := by
    field_simp
  have add_order_eq_n : ∀ a, stabilized_up_to_n (0 : PadicAlgCl p) a →
      valuation_int_part (H.u a g) = (P.roots.count a : ℤ) - Q.roots.count a := by
    intro a ha
    obtain ⟨intertwining_structured_decomposition_partition_3, hz⟩ := H.place a ha
    obtain ⟨t, ht, hut⟩ := hu a ha
    have h1t : (1 + t) ≠ 0 := by
      intro h
      have : t = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc := trivial_valuation_on_nonzero_algebraic_element intertwining_structured_decomposition_partition_3 h1t
    have from_membership : H.u a (g * aeval z Q / aeval z P) = 1 := by
      have he : g * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (g * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hut), hc]
    obtain ⟨h_find_spec, h_proj_orth⟩ := valuation_of_polynomial_via_root_count intertwining_structured_decomposition_partition_3 z a hz P hP
    obtain ⟨h_intro_17, ideal_le_lies_over⟩ := valuation_of_polynomial_via_root_count intertwining_structured_decomposition_partition_3 z a hz Q hQ
    rw [hgk, map_mul, map_mul, map_inv₀, from_membership, one_mul,
      (valuation_components_additive_on_product h_find_spec (inv_ne_zero h_intro_17)).2, (valuation_components_negate_on_inverse _).2, h_proj_orth, ideal_le_lies_over]
    ring
  have hIn : ∀ a : PadicAlgCl p, stabilized_up_to_n (0 : PadicAlgCl p) a ↔ ‖a‖ < 1 := by
    intro a; simp [stabilized_up_to_n]
  refine ⟨?_, ?_⟩
  · refine (Multiset.toFinset (P.roots + Q.roots)).finite_toSet.subset ?_
    rintro a ⟨ha, kernel_nonzero_3⟩
    rw [add_order_eq_n a ha] at kernel_nonzero_3
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add]
    by_contra hno
    push_neg at hno
    apply kernel_nonzero_3
    rw [Multiset.count_eq_zero.2 hno.1, Multiset.count_eq_zero.2 hno.2]
    simp
  ·
    set P' := P.roots.filter fun r => ‖r‖ < 1 with hP'
    set Q' := Q.roots.filter fun r => ‖r‖ < 1 with hQ'
    have hsum : ∑ᶠ (a : PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) a), valuation_int_part (H.u a g) =
        (P'.card : ℤ) - Q'.card := by
      have h1 : ∑ᶠ (a : PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) a), valuation_int_part (H.u a g) =
          ∑ᶠ a : PadicAlgCl p, ((P'.count a : ℤ) - Q'.count a) := by
        refine finsum_congr fun a => ?_
        rw [finsum_eq_if, hP', hQ', Multiset.count_filter, Multiset.count_filter]
        by_cases ha : stabilized_up_to_n (0 : PadicAlgCl p) a
        · rw [if_pos ha, add_order_eq_n a ha, if_pos ((hIn a).1 ha), if_pos ((hIn a).1 ha)]
        · rw [if_neg ha, if_neg (fun h => ha ((hIn a).2 h)), if_neg (fun h => ha ((hIn a).2 h))]
          simp
      have hfin : ∀ s : Multiset (PadicAlgCl p),
          (Function.support fun a => (s.count a : ℤ)).Finite := by
        intro s
        refine s.toFinset.finite_toSet.subset ?_
        intro a ha
        rw [Function.mem_support, Nat.cast_ne_zero, Multiset.count_ne_zero] at ha
        exact Multiset.mem_toFinset.2 ha
      rw [h1, finsum_sub_distrib (hfin P') (hfin Q'), finsum_count_eq_card,
        finsum_count_eq_card]
    rw [hsum]
    obtain ⟨sum_three_permuted_u_equals_one, hr0, germ_eq_f⟩ := hw.2 g hg
    obtain ⟨eval_zero_iff, htP, h_intro_var_5⟩ := exists_bound_below_one P.roots
    obtain ⟨scaled_x_squared, h_subalgebra_incl, a_mem_q⟩ := exists_bound_below_one Q.roots
    obtain ⟨ρ₁, ρ₂, h1, h2, height_eq_one_when_in_ring, h12, h21⟩ :=
      exists_two_padic_elements_below_one p (max sum_three_permuted_u_equals_one (max eval_zero_iff scaled_x_squared)) (max_lt hr0 (max_lt htP h_subalgebra_incl))
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → max sum_three_permuted_u_equals_one (max eval_zero_iff scaled_x_squared) < ‖ρ‖ → ‖ρ‖ < 1 →
        log_cubed_bound (w g) + valuation_int_part (w g) * Real.log ‖ρ‖ =
          (Real.log ‖P.leadingCoeff‖ +
              ((P.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) -
            (Real.log ‖Q.leadingCoeff‖ +
              ((Q.roots.filter fun r => ¬ ‖r‖ < 1).map fun r => Real.log ‖r‖).sum) +
            ((P'.card : ℝ) - Q'.card) * Real.log ‖ρ‖ := by
      intro ρ hρ h_final_bound_4 rho_cont_diff
      have hA : good_sequence_properties (0 : PadicAlgCl p) 0 ρ :=
        ⟨Or.inr rfl, hρ, rho_cont_diff, by simpa [norm_pos_iff] using hρ⟩
      have hG := germ_eq_f ρ hA (by simp; exact lt_of_le_of_lt (le_max_left _ _) h_final_bound_4)
      simp only [if_true] at hG
      rw [← hG]
      have from_membership : H.v 0 ρ (g * aeval z Q / aeval z P) = 1 := by
        have := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1) (y := g * aeval z Q / aeval z P)
          (by rw [map_one]; exact boolean_component_weight 0 ρ hA)
        rw [this, map_one]
      obtain ⟨h_find_spec, hPl⟩ := valuation_of_polynomial_eval_valuation_map_elliptic_points H.tovaluation_family_structure ρ hρ rho_cont_diff P hP
      obtain ⟨h_intro_17, hQl⟩ := valuation_of_polynomial_eval_valuation_map_elliptic_points H.tovaluation_family_structure ρ hρ rho_cont_diff Q hQ
      rw [hgk, map_mul, map_mul, map_inv₀, from_membership, one_mul,
        (valuation_components_additive_on_product h_find_spec (inv_ne_zero h_intro_17)).1, (valuation_components_negate_on_inverse _).1, hPl, hQl,
        log_max_multiset_decomposition P.roots ‖ρ‖ rho_cont_diff
          (fun r hr hr1 => lt_of_le_of_lt (h_intro_var_5 r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h_final_bound_4)),
        log_max_multiset_decomposition Q.roots ‖ρ‖ rho_cont_diff
          (fun r hr hr1 => lt_of_le_of_lt (a_mem_q r hr hr1)
            (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h_final_bound_4))]
      ring
    have product_le_c_m_sq_both_le_m := key ρ₁ h1 height_eq_one_when_in_ring (h12.trans h21)
    have product_le_c_m_sq_one_le_cm := key ρ₂ h2 (height_eq_one_when_in_ring.trans h12) h21
    have hL : Real.log ‖ρ₁‖ < Real.log ‖ρ₂‖ := Real.log_lt_log (norm_pos_iff.2 h1) h12
    have specialized_chart_implication : (valuation_int_part (w g) : ℝ) = (P'.card : ℝ) - Q'.card := by
      have e : ((valuation_int_part (w g) : ℝ) - ((P'.card : ℝ) - Q'.card)) *
          (Real.log ‖ρ₂‖ - Real.log ‖ρ₁‖) = 0 := by
        linear_combination product_le_c_m_sq_one_le_cm - product_le_c_m_sq_both_le_m
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · linarith
    exact_mod_cast specialized_chart_implication

theorem valuation_sum_zero_from_pairs (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p))
    (w : main_hypothesis_structure_valuation_geometric_conditions_2 α → Valuation F Γ) (hw : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).Germ true (w i))
    (h_lifting_valuation_bound : ∀ g : F, g ≠ 0 →
      {q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p | stabilized_up_to_n (0 : PadicAlgCl p) q.2 ∧ valuation_int_part ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) q.2), valuation_int_part ((H q.1).u q.2 g) = 0) :
    ∀ g, {i | valuation_int_part (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, valuation_int_part (w i g) = 0 :=
  valuation_sum_over_indices_vanishes p F D l α x y H w (fun i g hg => valuation_expansion_finite_sum (H i) (w i) (hw i) g hg)
    h_lifting_valuation_bound

theorem pairwise_valuation_sum_zero (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p))
    (hinj : ∀ (i j : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a b : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a →
      stabilized_up_to_n (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b)
    (cubic_diophantine_bound_for_helper_fn : ∀ u : Valuation F Γ, theory_with_continuous_lub (PadicAlgCl p) u → (∃ g, valuation_int_part (u g) ≠ 0) →
      ∃ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (total_coeff_degree : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, theory_with_continuous_lub (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, valuation_int_part (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, theory_with_continuous_lub (PadicAlgCl p) v → (∃ f, valuation_int_part (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | valuation_int_part (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, valuation_int_part (u t g) = 0) :
    ∀ g : F, g ≠ 0 →
      {q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p | stabilized_up_to_n (0 : PadicAlgCl p) q.2 ∧ valuation_int_part ((H q.1).u q.2 g) ≠ 0}.Finite ∧
        ∑ᶠ (q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p) (_ : stabilized_up_to_n (0 : PadicAlgCl p) q.2), valuation_int_part ((H q.1).u q.2 g) = 0 := by
  intro g hg
  have hd := total_coeff_degree {q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p // stabilized_up_to_n (0 : PadicAlgCl p) q.2}
    (fun t => (H t.1.1).u t.1.2) (fun t => ((H t.1.1).place t.1.2 t.2).1)
    (fun t => ⟨_, ((H t.1.1).place t.1.2 t.2).2⟩)
    (by
      rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h
      obtain ⟨rfl, rfl⟩ := hinj i j a b ha hb h
      rfl)
    (by
      intro v boolean_component_weight kernel_nonzero_3
      obtain ⟨i, a, ha, h⟩ := cubic_diophantine_bound_for_helper_fn v boolean_component_weight kernel_nonzero_3
      exact ⟨⟨(i, a), ha⟩, h⟩)
    g hg
  refine ⟨?_, ?_⟩
  · refine (hd.1.image Subtype.val).subset ?_
    rintro q ⟨hq, kernel_nonzero_3⟩
    exact ⟨⟨q, hq⟩, kernel_nonzero_3, rfl⟩
  · rw [← finsum_subtype_eq_finsum_cond (f := fun q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p => valuation_int_part ((H q.1).u q.2 g))
      (fun q : main_hypothesis_structure_valuation_geometric_conditions_2 α × PadicAlgCl p => stabilized_up_to_n (0 : PadicAlgCl p) q.2)]
    exact hd.2

theorem gamma_le_one_iff_nonneg_val {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ ≤ 1 ↔ 0 ≤ valuation_int_part γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem valuation_agreement_from_uniformizer {F : Type} [Field F] (u u' : Valuation F Γ)
    (hu : ∀ g, log_cubed_bound (u g) = 0) (hu' : ∀ g, log_cubed_bound (u' g) = 0) (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1)
    (π π' : F) (hπ : valuation_int_part (u π) = 1) (hπ' : valuation_int_part (u' π') = 1) : ∀ f, valuation_int_part (u f) = valuation_int_part (u' f) := by
  have hnz : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → v f ≠ 0 :=
    fun v f hf => (Valuation.ne_zero_iff v).2 hf
  have hmul : ∀ (v : Valuation F Γ) (f g : F), f ≠ 0 → g ≠ 0 →
      valuation_int_part (v (f * g)) = valuation_int_part (v f) + valuation_int_part (v g) := fun v f g hf hg => by
    rw [map_mul]; exact (valuation_components_additive_on_product (hnz v f hf) (hnz v g hg)).2
  have hinv : ∀ (v : Valuation F Γ) (f : F), valuation_int_part (v f⁻¹) = -valuation_int_part (v f) := fun v f => by
    rw [map_inv₀]; exact (valuation_components_negate_on_inverse _).2
  have house_pow_le_pow_house : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℕ, valuation_int_part (v (f ^ n)) = n * valuation_int_part (v f) := by
    intro v f hf n
    induction n with
    | zero => simp [unit_valuation_components_zero.2]
    | succ n ih => rw [pow_succ, hmul v _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring
  have h_phi_pow : ∀ (v : Valuation F Γ) (f : F), f ≠ 0 → ∀ n : ℤ, valuation_int_part (v (f ^ n)) = n * valuation_int_part (v f) := by
    intro v f hf n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, house_pow_le_pow_house v f hf k]
    · rw [zpow_neg, zpow_natCast, hinv, house_pow_le_pow_house v f hf k]; ring
  have hnn : ∀ f, f ≠ 0 → (0 ≤ valuation_int_part (u f) ↔ 0 ≤ valuation_int_part (u' f)) := fun f hf => by
    rw [← gamma_le_one_iff_nonneg_val (hnz u f hf) (hu f),
      ← gamma_le_one_iff_nonneg_val (hnz u' f hf) (hu' f)]
    exact h f
  have pi_ne_zero_2 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; simp [valuation_int_part] at hπ
  have pi_ne_zero_4 : π' ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ'; simp [valuation_int_part] at hπ'
  have hpos : ∀ f, f ≠ 0 → (0 < valuation_int_part (u f) ↔ 0 < valuation_int_part (u' f)) := fun f hf => by
    have h1 := hnn f⁻¹ (inv_ne_zero hf)
    rw [hinv, hinv] at h1
    constructor
    · intro hf1
      by_contra hn
      have : 0 ≤ -valuation_int_part (u' f) := by omega
      have := h1.2 this
      omega
    · intro hf1
      by_contra hn
      have : 0 ≤ -valuation_int_part (u f) := by omega
      have := h1.1 this
      omega
  have hn1 : 0 < valuation_int_part (u' π) := (hpos π pi_ne_zero_2).1 (by rw [hπ]; norm_num)
  have n1_bound : 0 < valuation_int_part (u π') := (hpos π' pi_ne_zero_4).2 (by rw [hπ']; norm_num)
  have house_one_le_one_house_function_and_theta_polynomials : valuation_int_part (u' π) = 1 := by
    set n := valuation_int_part (u' π) with hn
    have hq : π' ^ n / π ≠ 0 := div_ne_zero (zpow_ne_zero _ pi_ne_zero_4) pi_ne_zero_2
    have k_nonneg : valuation_int_part (u' (π' ^ n / π)) = 0 := by
      rw [div_eq_mul_inv, hmul u' _ _ (zpow_ne_zero _ pi_ne_zero_4) (inv_ne_zero pi_ne_zero_2), hinv,
        h_phi_pow u' π' pi_ne_zero_4, hπ']
      ring
    have independent_on_Z := (hnn _ hq).2 (by rw [k_nonneg])
    have hle : 0 ≤ valuation_int_part (u (π' ^ n / π)⁻¹) :=
      (hnn _ (inv_ne_zero hq)).2 (by rw [hinv, k_nonneg]; norm_num)
    rw [hinv] at hle
    have h0 : valuation_int_part (u (π' ^ n / π)) = 0 := by omega
    rw [div_eq_mul_inv, hmul u _ _ (zpow_ne_zero _ pi_ne_zero_4) (inv_ne_zero pi_ne_zero_2), hinv,
      h_phi_pow u π' pi_ne_zero_4, hπ] at h0
    have : n * valuation_int_part (u π') = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h
    · exact h
    · omega
  intro f
  by_cases hf : f = 0
  · subst hf; simp [valuation_int_part]
  set k := valuation_int_part (u f) with hk
  have hq : f / π ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ pi_ne_zero_2)
  have h0 : valuation_int_part (u (f / π ^ k)) = 0 := by
    rw [div_eq_mul_inv, hmul u _ _ hf (inv_ne_zero (zpow_ne_zero _ pi_ne_zero_2)), hinv,
      h_phi_pow u π pi_ne_zero_2, hπ]
    ring
  have independent_on_Z := (hnn _ hq).1 (by rw [h0])
  have hle := (hnn _ (inv_ne_zero hq)).1 (by rw [hinv, h0]; norm_num)
  rw [hinv] at hle
  have k_nonneg : valuation_int_part (u' (f / π ^ k)) = 0 := by omega
  rw [div_eq_mul_inv, hmul u' _ _ hf (inv_ne_zero (zpow_ne_zero _ pi_ne_zero_2)), hinv,
    h_phi_pow u' π pi_ne_zero_2, house_one_le_one_house_function_and_theta_polynomials] at k_nonneg
  omega

theorem gamma_lt_one_iff_pos_val {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ < 1 ↔ 0 < valuation_int_part γ := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
    simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    have h2 : (m : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd m)).1,
      (ofLex (Multiplicative.toAdd m)).2)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [h1, h2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex, hl]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
    · intro h
      exact Or.inr ⟨rfl, by omega⟩

theorem valuation_lt_one_transfer_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u u' : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u)
    (hu' : theory_with_continuous_lub (PadicAlgCl p) u') (h : ∀ f, u f ≤ 1 ↔ u' f ≤ 1) {f : F} (hf : u f < 1) :
    u' f < 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  have hn : ∀ v : Valuation F Γ, v f ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 h0
  have hni : ∀ v : Valuation F Γ, v f⁻¹ ≠ 0 := fun v => (Valuation.ne_zero_iff v).2 (inv_ne_zero h0)
  rw [gamma_lt_one_iff_pos_val (hn u) (hu.1 f)] at hf
  rw [gamma_lt_one_iff_pos_val (hn u') (hu'.1 f)]
  have h1 : ¬ u f⁻¹ ≤ 1 := by
    rw [gamma_le_one_iff_nonneg_val (hni u) (hu.1 _), map_inv₀, (valuation_components_negate_on_inverse _).2]
    omega
  rw [h, gamma_le_one_iff_nonneg_val (hni u') (hu'.1 _), map_inv₀, (valuation_components_negate_on_inverse _).2] at h1
  omega

theorem approximation_uniqueness_valuation_map_elliptic_points {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {f : F}
    {c₁ c₂ : PadicAlgCl p} (h₁ : u (f - algebraMap (PadicAlgCl p) F c₁) < 1)
    (h₂ : u (f - algebraMap (PadicAlgCl p) F c₂) < 1) : c₁ = c₂ := by
  by_contra kernel_nonzero_3
  have hc := trivial_valuation_on_nonzero_algebraic_element hu (sub_ne_zero.2 (Ne.symm kernel_nonzero_3))
  have he : algebraMap (PadicAlgCl p) F (c₂ - c₁) =
      (f - algebraMap (PadicAlgCl p) F c₁) + -(f - algebraMap (PadicAlgCl p) F c₂) := by
    rw [map_sub]; ring
  have hlt : u (algebraMap (PadicAlgCl p) F (c₂ - c₁)) < 1 := by
    rw [he]
    exact Valuation.map_add_lt _ h₁ (by rw [Valuation.map_neg]; exact h₂)
  rw [hc] at hlt
  exact lt_irrefl _ hlt

theorem no_simultaneous_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {y : F}
    (hy : y ≠ 0) {c t : PadicAlgCl p} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ < 1)
    (h₁ : u (y - algebraMap (PadicAlgCl p) F c) < 1)
    (h₂ : u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1) : False := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero, sub_zero] at h₁
    have hyi : u y⁻¹ ≤ 1 := by
      have he : y⁻¹ = (y⁻¹ - algebraMap (PadicAlgCl p) F t) + algebraMap (PadicAlgCl p) F t := by
        ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans (max_le h₂.le ?_)
      by_cases height_of_finite_family_nonneg : t = 0
      · rw [height_of_finite_family_nonneg, map_zero, map_zero]; exact zero_le'
      · rw [trivial_valuation_on_nonzero_algebraic_element hu height_of_finite_family_nonneg]
    have hn : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
    rw [gamma_lt_one_iff_pos_val hn (hu.1 y)] at h₁
    rw [gamma_le_one_iff_nonneg_val ((Valuation.ne_zero_iff u).2 (inv_ne_zero hy)) (hu.1 _),
      map_inv₀, (valuation_components_negate_on_inverse _).2] at hyi
    omega
  · have hcu := trivial_valuation_on_nonzero_algebraic_element hu hc0
    have hι : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have h_y_le_u_sq : u y = 1 := by
      have he : y = algebraMap (PadicAlgCl p) F c + (y - algebraMap (PadicAlgCl p) F c) := by ring
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [hcu]; exact h₁), hcu]
    have h₃ : u (y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹) < 1 := by
      have he : y⁻¹ - algebraMap (PadicAlgCl p) F c⁻¹ =
          -(y - algebraMap (PadicAlgCl p) F c) * (y⁻¹ * (algebraMap (PadicAlgCl p) F c)⁻¹) := by
        rw [map_inv₀]; field_simp; ring
      rw [he, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, h_y_le_u_sq, hcu]
      simpa using h₁
    have htc := approximation_uniqueness_valuation_map_elliptic_points hu h₂ h₃
    have : ‖t‖ * ‖c‖ = 1 := by rw [htc, ← norm_mul, inv_mul_cancel₀ hc0, norm_one]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [norm_nonneg c]

theorem germ_component_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {z : F} (H : extended_valuation_family l D z (0 : PadicAlgCl p))
    (a : PadicAlgCl p) (ha : stabilized_up_to_n (0 : PadicAlgCl p) a) :
    H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨intertwining_structured_decomposition_partition_3, hz⟩ := H.place a ha
  exact zero_log_component_positive_order_component (intertwining_structured_decomposition_partition_3.1 _) (by rw [hz]; norm_num)

theorem approximation_via_germ_units {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F}
    {l : PadicAlgCl p → PadicAlgCl p} {α : PadicAlgCl p} {x y : F} (q : Quotient (padic_elliptic_curve_setoid α))
    (H : extended_valuation_family l D (elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α)) (0 : PadicAlgCl p))
    (hH : H.tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α))) (a : PadicAlgCl p)
    (ha : stabilized_up_to_n (0 : PadicAlgCl p) a) :
    ∃ complex_structure_from_tree cayley_transform_cayley_transform_exponential : PadicAlgCl p, ‖complex_structure_from_tree - (rep q).1‖ < 1 ∧ ‖cayley_transform_cayley_transform_exponential - (rep q).2‖ < 1 ∧
      H.u a (x - algebraMap (PadicAlgCl p) F complex_structure_from_tree) < 1 ∧
      H.u a (y - algebraMap (PadicAlgCl p) F cayley_transform_cayley_transform_exponential) < 1 := by
  have coordinate_satisfies_H := germ_component_lt_one H a ha
  obtain ⟨t, ht, hη⟩ := hH.value a ha
  simp only [elliptic_curve_x_map] at coordinate_satisfies_H
  simp only [elliptic_curve_y_map] at hη
  split_ifs at coordinate_satisfies_H hη with hk
  · refine ⟨(rep q).1 + a, (rep q).2 + t, by simpa using ha.1, by simpa using ht, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact coordinate_satisfies_H
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
  · refine ⟨(rep q).1 + t, (rep q).2 + a, by simpa using ht, by simpa using ha.1, ?_, ?_⟩
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          x - algebraMap (PadicAlgCl p) F (rep q).1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add]; ring
      rw [e]; exact hη
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          y - algebraMap (PadicAlgCl p) F (rep q).2 - algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [e]; exact coordinate_satisfies_H

theorem germ_index_uniqueness (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i)) :
    ∀ (i j : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a b : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a →
      stabilized_up_to_n (0 : PadicAlgCl p) b → (∀ f, (H i).u a f ≤ 1 ↔ (H j).u b f ≤ 1) → i = j ∧ a = b := by
  intro i j a b ha hb h
  have hpi := ((H i).place a ha).1
  have hpj := ((H j).place b hb).1
  have hb1 : ∀ (q : Quotient (padic_elliptic_curve_setoid α)) (c : PadicAlgCl p), ‖c - (rep q).2‖ < 1 → ‖c‖ ≤ 1 := by
    intro q c hc
    have := IsUltrametricDist.norm_add_le_max (c - (rep q).2) (rep q).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le hc.le q.out.2.2.2)
  have hij : i = j := by
    rcases i with _ | q <;> rcases j with _ | q'
    · rfl
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value a ha
      obtain ⟨complex_structure_from_tree, cayley_transform_cayley_transform_exponential, -, h_smul_eq, -, h1⟩ := approximation_via_germ_units q' (H (some q')) (hH (some q')) b hb
      have h_coeff_eq_9 := valuation_lt_one_transfer_valuation_map_elliptic_points hpj hpi (fun f => (h f).symm) h1
      exact no_simultaneous_approximation hpi hy (hb1 q' cayley_transform_cayley_transform_exponential h_smul_eq) ht h_coeff_eq_9 h2
    · exfalso
      obtain ⟨t, ht, h2⟩ := (hH none).value b hb
      obtain ⟨complex_structure_from_tree, cayley_transform_cayley_transform_exponential, -, h_smul_eq, -, h1⟩ := approximation_via_germ_units q (H (some q)) (hH (some q)) a ha
      have h_coeff_eq_9 := valuation_lt_one_transfer_valuation_map_elliptic_points hpi hpj h h1
      exact no_simultaneous_approximation hpj hy (hb1 q cayley_transform_cayley_transform_exponential h_smul_eq) ht h_coeff_eq_9 h2
    · congr 1
      obtain ⟨complex_structure_from_tree, cayley_transform_cayley_transform_exponential, hx, hy1, h1, h2⟩ := approximation_via_germ_units q (H (some q)) (hH (some q)) a ha
      obtain ⟨h_chain_boxes, y_chain_of_boxes, hx', h_w_sigma_eq_one, h_coeff_eq_9, h2'⟩ :=
        approximation_via_germ_units q' (H (some q')) (hH (some q')) b hb
      have e1 := approximation_uniqueness_valuation_map_elliptic_points hpi h1
        (valuation_lt_one_transfer_valuation_map_elliptic_points hpj hpi (fun f => (h f).symm) h_coeff_eq_9)
      have e2 := approximation_uniqueness_valuation_map_elliptic_points hpi h2
        (valuation_lt_one_transfer_valuation_map_elliptic_points hpj hpi (fun f => (h f).symm) h2')
      subst e1 e2
      apply Quotient.out_equiv_out.1
      exact ⟨norm_lt_one_transitive (by rw [norm_sub_rev]; exact hx) hx',
        norm_lt_one_transitive (by rw [norm_sub_rev]; exact hy1) h_w_sigma_eq_one⟩
  subst hij
  refine ⟨rfl, ?_⟩
  have h1 := germ_component_lt_one (H i) a ha
  have h2 := germ_component_lt_one (H i) b hb
  exact approximation_uniqueness_valuation_map_elliptic_points hpi h1 (valuation_lt_one_transfer_valuation_map_elliptic_points hpj hpi (fun f => (h f).symm) h2)

theorem valuation_sum_vanishes (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (PadicAlgCl p) F] (D : Derivation (PadicAlgCl p) F F)
    (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F) (hy : y ≠ 0)
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p))
    (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (w : main_hypothesis_structure_valuation_geometric_conditions_2 α → Valuation F Γ) (hw : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).Germ true (w i))
    (cubic_diophantine_bound_for_helper_fn : ∀ u : Valuation F Γ, theory_with_continuous_lub (PadicAlgCl p) u → (∃ g, valuation_int_part (u g) ≠ 0) →
      ∃ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1)
    (total_coeff_degree : ∀ (T : Type) (u : T → Valuation F Γ), (∀ t, theory_with_continuous_lub (PadicAlgCl p) (u t)) →
      (∀ t, ∃ f, valuation_int_part (u t f) = 1) → (∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t') →
      (∀ v : Valuation F Γ, theory_with_continuous_lub (PadicAlgCl p) v → (∃ f, valuation_int_part (v f) ≠ 0) →
        ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) →
      ∀ g : F, g ≠ 0 → {t | valuation_int_part (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, valuation_int_part (u t g) = 0) :
    ∀ g, {i | valuation_int_part (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, valuation_int_part (w i g) = 0 :=
  valuation_sum_zero_from_pairs p F D l α x y H w hw
    (pairwise_valuation_sum_zero p F D l α x y H (germ_index_uniqueness p F D l α x y hy H hH) cubic_diophantine_bound_for_helper_fn total_coeff_degree)

theorem gamma_trichotomy {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem valuation_trivial_on_base_valuation_map_elliptic_points {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  gamma_trichotomy ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem valuation_le_one_on_base_valuation_map_elliptic_points {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_trivial_on_base_valuation_map_elliptic_points hu hc).le

theorem valuation_aeval_equals_one {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine valuation_trivial_on_base_valuation_map_elliptic_points hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have log_height_division_bound := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at log_height_division_bound; exact hP log_height_division_bound.symm
    have total_coeff_degree : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← log_height_division_bound, map_mul, map_mul, ih _ total_coeff_degree hQ]
    simp [hx]

theorem valuation_le_one_on_adjoin {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, valuation_aeval_equals_one   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (valuation_aeval_equals_one        hu hx _ r rfl hr).le

theorem mul_gt_right_by_gt_one {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem valuation_le_one_all_elements {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have kernel_nonzero_3 : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) kernel_nonzero_3 (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (valuation_le_one_on_adjoin hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact mul_gt_right_by_gt_one (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem valuation_vanishes_on_all {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : valuation_int_part (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, valuation_int_part]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := valuation_le_one_all_elements hu           hx hfin g
    have hle' := valuation_le_one_all_elements             hu hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra kernel_nonzero_3
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle kernel_nonzero_3) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [valuation_int_part]
    rfl

theorem mul_lt_cancel_right_valuation_map_elliptic_points {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem product_lt_one_implies_factor_lt_one {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem quadratic_roots_existence {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem valuation_classification_p_adic (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i)) :
    ∀ u : Valuation F Γ, theory_with_continuous_lub (PadicAlgCl p) u → (∃ g, valuation_int_part (u g) ≠ 0) →
      ∃ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := valuation_le_one_on_base_valuation_map_elliptic_points hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra kernel_nonzero_3
      push Not at kernel_nonzero_3
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (valuation_le_one_on_base_valuation_map_elliptic_points hu a)))
          (kernel_nonzero_3 a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(derivation_transcendence_and_degree_conclusion p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (valuation_vanishes_on_all hu hx' hfin g)
    have h_linear_map_2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' h_linear_map_2))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (mul_gt_right_by_gt_one hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨g23_has_valuation_one, product_le_exponential, hb1, hb2, hsum, h_prod_in_k0⟩ := quadratic_roots_existence α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) h_prod_in_k0
    simp only [map_mul, map_neg, map_pow] at hP
    have H_product_rule : (y - algebraMap (PadicAlgCl p) F g23_has_valuation_one) * (y - algebraMap (PadicAlgCl p) F product_le_exponential) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have h_prod_bound : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (valuation_le_one_on_base_valuation_map_elliptic_points hu a)
        · rw [← map_pow]; exact valuation_le_one_on_base_valuation_map_elliptic_points hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F g23_has_valuation_one) *
        (y - algebraMap (PadicAlgCl p) F product_le_exponential)) < 1 := by
      rw [H_product_rule, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_prod_bound) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (valuation_le_one_on_base_valuation_map_elliptic_points hu b))
    obtain ⟨b, hb, h_j_yb_ne_zero⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases product_lt_one_implies_factor_lt_one (hyb g23_has_valuation_one) (hyb product_le_exponential) hlt with h | h
      · exact ⟨g23_has_valuation_one, hb1, h⟩
      · exact ⟨product_le_exponential, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : padic_elliptic_curve_points α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (padic_elliptic_curve_setoid α) := Quotient.mk (padic_elliptic_curve_setoid α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := padic_elliptic_curve_setoid α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have eval_mv_poly_map : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [elliptic_curve_x_map, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [elliptic_curve_y_map, hs, ↓reduceIte]
          rw [eval_mv_poly_map]; exact h_j_yb_ne_zero
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [elliptic_curve_x_map, hs, ↓reduceIte]
          rw [eval_mv_poly_map]; exact h_j_yb_ne_zero
        · simp only [elliptic_curve_y_map, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with imaginary_part_inequality | imaginary_part_inequality
        · exact hab ⟨imaginary_part_inequality, hc.trans (max_le imaginary_part_inequality le_rfl)⟩
        · rw [max_eq_left imaginary_part_inequality.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos imaginary_part_inequality) 2) (sub_pos.2 imaginary_part_inequality)]
      have h_eq_6 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have corollary_Q : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h_eq_6; exact absurd h_eq_6 (not_lt.2 zero_le_one)
      have select_local_pick_structure : u (algebraMap (PadicAlgCl p) F b) = 1 := valuation_trivial_on_base_valuation_map_elliptic_points hu corollary_Q
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 corollary_Q
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [select_local_pick_structure]; exact h_j_yb_ne_zero), select_local_pick_structure]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one h_eq_6)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h_eq_6
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, select_local_pick_structure, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, select_local_pick_structure, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_on_base_valuation_map_elliptic_points hu a)) h_j_yb_ne_zero
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, select_local_pick_structure, one_mul, div_one, Valuation.map_sub_swap]
        exact h_j_yb_ne_zero
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have h_linear_map_2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' h_linear_map_2 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (mul_gt_right_by_gt_one hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply mul_lt_cancel_right_valuation_map_elliptic_points (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply mul_lt_cancel_right_valuation_map_elliptic_points (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

namespace sum_of_valuations_padic_is_zero

theorem not_in_range_implies_transcendental {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (g : F) (hg : g ∉ Set.range (algebraMap K F)) : Transcendental K g := by
  intro halg
  have total_coeff_degree := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one K g total_coeff_degree)
  exact hg ⟨c, hc⟩

theorem trdeg_eq_one_for_transcendental_extension {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) :
    Algebra.trdeg K F = 1 := by
  have hind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.2 hx
  have hb : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]

theorem algebraic_over_transcendental_adjoin_transcendental_ramification_valuations {K F : Type} [Field K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (halg : Algebra.IsAlgebraic K⟮x⟯ F) (g : F)
    (hg : Transcendental K g) : Algebra.IsAlgebraic K⟮g⟯ F := by
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.2 hg
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [trdeg_eq_one_for_transcendental_extension x hx halg, Cardinal.mk_fintype, Fintype.card_unit,
        Nat.cast_one])
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

theorem transcendental_element_finite_dim_over_alg_closed {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (x : F)
    (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (g : F)
    (hg : g ∉ Set.range (algebraMap K F)) :
    Transcendental K g ∧ FiniteDimensional K⟮g⟯ F := by
  have hgt := not_in_range_implies_transcendental g hg
  refine ⟨hgt, ?_⟩
  have halg : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite K⟮x⟯ F
  have h_algebraic_independence := algebraic_over_transcendental_adjoin_transcendental_ramification_valuations x hx halg g hgt
  let M : IntermediateField K⟮g⟯ F := IntermediateField.adjoin K⟮g⟯ {x}
  have h_e_le_m : FiniteDimensional K⟮g⟯ M :=
    IntermediateField.adjoin.finiteDimensional (h_algebraic_independence.isAlgebraic x).isIntegral
  have hle : K⟮x⟯ ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self K⟮g⟯ x
  letI : Algebra K⟮x⟯ M := ((IntermediateField.inclusion hle).toRingHom : K⟮x⟯ →+* M).toAlgebra
  haveI : IsScalarTower K⟮x⟯ M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite K⟮x⟯ M F
  exact Module.Finite.trans M F

theorem exists_ring_hom_extending_transcendental {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (hz : Transcendental K z)
    (hfin : FiniteDimensional K⟮z⟯ F) :
    ∃ φ : RatFunc K →+* F, φ RatFunc.X = z ∧ (∀ c : K, φ (algebraMap K (RatFunc K) c) = algebraMap K F c) ∧
      letI := φ.toAlgebra
      FiniteDimensional (RatFunc K) F ∧ finrank (RatFunc K) F = finrank K⟮z⟯ F := by
  let e := RatFunc.algEquivOfTranscendental z hz
  let φ : RatFunc K →+* F := (algebraMap K⟮z⟯ F).comp e.toRingEquiv.toRingHom
  refine ⟨φ, ?_, ?_, ?_⟩
  · show ((e RatFunc.X : K⟮z⟯) : F) = z
    exact RatFunc.algEquivOfTranscendental_X z hz
  · intro c
    show ((e (algebraMap K (RatFunc K) c) : K⟮z⟯) : F) = algebraMap K F c
    rw [e.commutes]
    rfl
  · letI := φ.toAlgebra
    have hr : finrank (RatFunc K) F = finrank K⟮z⟯ F :=
      Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
    exact ⟨Module.finite_of_finrank_pos (hr ▸ Module.finrank_pos), hr⟩

theorem inertia_deg_one_for_X_prime {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K[X] F] [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F]
    [FunctionField K F] (P : Ideal (FunctionField.ringOfIntegers K F))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])})
      (FunctionField.ringOfIntegers K F)) :
    (Ideal.span {(X : K[X])}).inertiaDeg' P = 1 := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  obtain ⟨hPp, hPl⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  haveI := hPp
  haveI := hPl
  have p_eq_maximal_ideal : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(X : K[X])})
  rw [Ideal.inertiaDeg'_algebraMap]
  letI := Ideal.Quotient.field (Ideal.span {(X : K[X])})
  letI := Ideal.Quotient.field P
  have e : (K[X] ⧸ Ideal.span {(X : K[X])}) ≃+* K :=
    (Ideal.quotEquivOfEq (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv
  haveI : IsAlgClosed (K[X] ⧸ Ideal.span {(X : K[X])}) := IsAlgClosed.of_ringEquiv K _ e.symm
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem sum_ramification_indices_equals_finite_rank {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [FunctionField K F] :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(X : K[X])}) (FunctionField.ringOfIntegers K F),
      (Ideal.span {(X : K[X])}).ramificationIdx' P = finrank (RatFunc K) F := by
  have hp0 : Ideal.span {(X : K[X])} ≠ ⊥ := by simp [X_ne_zero]
  have hmax : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  haveI : Module.Finite K[X] (FunctionField.ringOfIntegers K F) :=
    IsIntegralClosure.finite K[X] (RatFunc K) F _
  rw [← Ideal.sum_ramification_inertia (FunctionField.ringOfIntegers K F) (RatFunc K) F hp0]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [inertia_deg_one_for_X_prime P hP, mul_one]

def int_to_lex_embedding_transcendental_ramification_valuations : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex ((0 : ℝ), k)
  map_zero' := rfl
  map_add' a b := by
    show toLex ((0 : ℝ), a + b) = toLex ((0 : ℝ) + 0, a + b)
    rw [add_zero]

def withZero_int_to_valuation_group : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative int_to_lex_embedding_transcendental_ramification_valuations)

theorem withZero_exp_maps_to_lex_element (k : ℤ) :
    withZero_int_to_valuation_group (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem withZero_int_map_order_embedding (a b : WithZero (Multiplicative ℤ)) :
    withZero_int_to_valuation_group a ≤ withZero_int_to_valuation_group b ↔ a ≤ b := by
  induction a using WithZero.recZeroCoe with
  | zero => simp [withZero_int_to_valuation_group]
  | coe m =>
    induction b using WithZero.recZeroCoe with
    | zero => simp [withZero_int_to_valuation_group]
    | coe n =>
      have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
      have hn : (n : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd n) := rfl
      rw [hm, hn, withZero_exp_maps_to_lex_element, withZero_exp_maps_to_lex_element, WithZero.exp_le_exp,
        WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      simp

theorem valuation_of_exp_gives_negation (k : ℤ) : valuation_int_part (withZero_int_to_valuation_group (WithZero.exp k)) = -k := by
  simp [valuation_int_part, withZero_exp_maps_to_lex_element]

theorem valuation_of_withZero_int_is_zero (γ : WithZero (Multiplicative ℤ)) :
    log_cubed_bound (withZero_int_to_valuation_group γ) = 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => simp [log_cubed_bound, withZero_int_to_valuation_group]
  | coe m =>
    have hm : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
    rw [hm]
    simp [log_cubed_bound, withZero_exp_maps_to_lex_element]

theorem exists_valuation_for_height_one_prime {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F)) :
    ∃ v : Valuation F Γ, theory_with_continuous_lub K v ∧ (∃ f, valuation_int_part (v f) = 1) ∧
      (∀ r : FunctionField.ringOfIntegers K F, v r ≤ 1) ∧ (∀ r : FunctionField.ringOfIntegers K F, v r < 1 ↔ r ∈ P.asIdeal) ∧
      valuation_int_part (v (algebraMap K[X] F X)) = (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal := by
  classical
  have hmono : Monotone withZero_int_to_valuation_group :=
    fun a b h => (withZero_int_map_order_embedding a b).2 h
  refine ⟨(P.valuation F).map withZero_int_to_valuation_group hmono, ⟨fun g => ?_, fun c => ?_⟩, ?_,
    fun r => ?_, fun r => ?_, ?_⟩
  · rw [Valuation.map_apply]
    exact valuation_of_withZero_int_is_zero _
  · by_cases hc : c = 0
    · simp [hc, valuation_int_part]
    · have hR : algebraMap K F c = algebraMap (FunctionField.ringOfIntegers K F) F
          (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
          IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
          RatFunc.algebraMap_eq_C]
      have hu : IsUnit (algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c)) :=
        (Polynomial.isUnit_C.2 (Ne.isUnit hc)).map _
      have hnot : algebraMap K[X] (FunctionField.ringOfIntegers K F) (Polynomial.C c) ∉
          P.asIdeal := fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
      rw [hR, Valuation.map_apply, (P.valuation_eq_one_iff_notMem (K := F)).2 hnot]
      show valuation_int_part (withZero_int_to_valuation_group (WithZero.exp 0)) = 0
      rw [valuation_of_exp_gives_negation, neg_zero]
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
    exact ⟨π, by rw [Valuation.map_apply, hπ, valuation_of_exp_gives_negation, neg_neg]⟩
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one withZero_int_to_valuation_group]
    exact hmono (P.valuation_le_one (K := F) r)
  · have hr : (r : F) = algebraMap (FunctionField.ringOfIntegers K F) F r := rfl
    rw [hr, Valuation.map_apply, ← map_one withZero_int_to_valuation_group, ← not_le,
      withZero_int_map_order_embedding, not_le]
    exact P.valuation_lt_one_iff_mem (K := F) r
  · have hX : algebraMap K[X] F X = algebraMap (FunctionField.ringOfIntegers K F) F
        (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    have hr0 : algebraMap K[X] (FunctionField.ringOfIntegers K F) X ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective K F)]
      exact Polynomial.X_ne_zero
    obtain ⟨n, boolean_component_weight⟩ : ∃ n : ℕ,
        P.intValuation (algebraMap K[X] (FunctionField.ringOfIntegers K F) X) =
          WithZero.exp (-(n : ℤ)) := ⟨_, P.intValuation_if_neg hr0⟩
    rw [hX, Valuation.map_apply, P.valuation_of_algebraMap, boolean_component_weight, valuation_of_exp_gives_negation, neg_neg]
    have he : (Ideal.span {(X : K[X])}).ramificationIdx' P.asIdeal = n := by
      apply Ideal.ramificationIdx'_spec
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, boolean_component_weight]
      · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← P.intValuation_le_pow_iff_mem, boolean_component_weight, WithZero.exp_le_exp]
        push_cast
        omega
    rw [he]

theorem valuation_ring_is_localization {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : theory_with_continuous_lub K u) (kernel_nonzero_3 : ∃ f, valuation_int_part (u f) ≠ 0)
    (P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F))
    (hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) (surj_witness : ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal) :
    ∀ f, u f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal ∧ f = a / b := by
  intro f
  have hunit : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → u b = 1 := fun b hb =>
    le_antisymm (hR b) (not_lt.mp fun h => hb ((surj_witness b).mp h))
  have h_measure_bound : ∀ b : FunctionField.ringOfIntegers K F, b ∉ P.asIdeal → (b : F) ≠ 0 := by
    intro b hb h0
    apply hb
    have corollary_Q : b = 0 := by exact_mod_cast h0
    rw [corollary_Q]
    exact P.asIdeal.zero_mem
  have e : ∀ r : FunctionField.ringOfIntegers K F,
      algebraMap (FunctionField.ringOfIntegers K F) F r = (r : F) := fun r => rfl
  constructor
  · intro hf
    obtain ⟨n, d, hnd | hnd⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := F) P f
    · rw [e, e] at hnd
      exact ⟨n, d, d.2, eq_div_of_mul_eq (h_measure_bound _ d.2) hnd⟩
    · rw [e, e] at hnd
      by_cases hn : n ∈ P.asIdeal
      · exfalso
        have h1 := congrArg u hnd
        rw [map_mul, hunit _ d.2] at h1
        have h2 : u f * u n < 1 :=
          calc u f * u n ≤ 1 * u n := by gcongr
            _ = u n := one_mul _
            _ < 1 := (surj_witness n).mpr hn
        rw [h1] at h2
        exact lt_irrefl _ h2
      · exact ⟨d, n, hn, eq_div_of_mul_eq (h_measure_bound _ hn) hnd⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [map_div₀, hunit b hb, div_one]
    exact hR a

theorem valuation_bounded_on_polynomials {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (u : Valuation F Γ) (hu : theory_with_continuous_lub K u) (hX : u (algebraMap K[X] F X) ≤ 1) (q : K[X]) :
    u (algebraMap K[X] F q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    have e : algebraMap K[X] F (Polynomial.C a) = algebraMap K F a := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
        IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_C,
        RatFunc.algebraMap_eq_C]
    rw [e]; exact valuation_le_one_on_base_valuation_map_elliptic_points hu a
  | add p q hp hq => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]; exact mul_le_one' h hX

theorem valuation_bounded_on_integral_elements {K F : Type} [Field K] [Field F] [Algebra K[X] F]
    (u : Valuation F Γ) (every_mv_polynomial_is_bounded : ∀ q : K[X], u (algebraMap K[X] F q) ≤ 1) (f : F)
    (hf : IsIntegral K[X] f) : u f ≤ 1 := by
  by_contra hf1
  push Not at hf1
  obtain ⟨p, hm, h0⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul] at h0
  have rational_in_zmultiples_implies_zero : u f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf1)
  have kernel_nonzero_3 : u (f ^ p.natDegree) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ rational_in_zmultiples_implies_zero
  have hlt := Valuation.map_sum_lt u (s := Finset.range p.natDegree)
    (f := fun i => algebraMap K[X] F (p.coeff i) * f ^ i) kernel_nonzero_3 (by
      intro i hi
      rw [map_mul, map_pow, map_pow]
      calc u (algebraMap K[X] F (p.coeff i)) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (every_mv_polynomial_is_bounded _)
        _ < u f ^ p.natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact mul_gt_right_by_gt_one (one_lt_pow' hf1 k.succ_ne_zero)
            (pow_ne_zero _ rational_in_zmultiples_implies_zero))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt


theorem valuation_ring_of_integers_bounded_and_prime_ideal {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (u : Valuation F Γ) (hu : theory_with_continuous_lub K u) (kernel_nonzero_3 : ∃ f, valuation_int_part (u f) ≠ 0)
    (hX : u (algebraMap K[X] F X) ≤ 1) :
    (∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F), ∀ r : FunctionField.ringOfIntegers K F, u r < 1 ↔ r ∈ P.asIdeal := by
  have every_mv_polynomial_is_bounded := valuation_bounded_on_polynomials u hu hX
  have hR : ∀ r : FunctionField.ringOfIntegers K F, u r ≤ 1 :=
    fun r => valuation_bounded_on_integral_elements u every_mv_polynomial_is_bounded r r.2
  refine ⟨hR, ?_⟩
  obtain ⟨g, hg0, hg⟩ : ∃ g : F, g ≠ 0 ∧ u g < 1 := by
    obtain ⟨f, hf⟩ := kernel_nonzero_3
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp [valuation_int_part] at hf
    have hf1 : u f ≠ 1 := by intro h; rw [h] at hf; exact hf unit_valuation_components_zero.2
    rcases lt_or_gt_of_ne hf1 with h | h
    · exact ⟨f, rational_in_zmultiples_implies_zero, h⟩
    · refine ⟨f⁻¹, inv_ne_zero rational_in_zmultiples_implies_zero, ?_⟩
      apply mul_lt_cancel_right_valuation_map_elliptic_points (b := u f)
      rw [← map_mul, inv_mul_cancel₀ rational_in_zmultiples_implies_zero, map_one, one_mul]
      exact h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (FunctionField.ringOfIntegers K F)) g
  have corollary_Q : (b : FunctionField.ringOfIntegers K F) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hbF : ((b : FunctionField.ringOfIntegers K F) : F) ≠ 0 := by
    intro h; apply corollary_Q; exact Subtype.ext h
  have hab' : g * ((b : FunctionField.ringOfIntegers K F) : F) = (a : F) := hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hg0
    have : g * ((b : FunctionField.ringOfIntegers K F) : F) = 0 := by rw [hab']; rfl
    exact (mul_eq_zero.1 this).resolve_right hbF
  have ha : u (a : F) < 1 := by
    rw [← hab', map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR _)) hg
  let P : Ideal (FunctionField.ringOfIntegers K F) :=
    { carrier := {r | u (r : F) < 1}
      add_mem' := fun {x y} hx hy => by
        show u ((x : F) + (y : F)) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := by show u ((0 : FunctionField.ringOfIntegers K F) : F) < 1; simp
      smul_mem' := fun c x hx => by
        show u ((c : F) * (x : F)) < 1
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hR c)) hx }
  have h_t_3 : P.IsPrime :=
    { ne_top' := by
        rw [Ideal.ne_top_iff_one]
        show ¬ u ((1 : FunctionField.ringOfIntegers K F) : F) < 1
        simp
      mem_or_mem' := fun {x y} hxy => by
        have h : u (x : F) * u (y : F) < 1 := by
          rw [← map_mul]; exact hxy
        exact product_lt_one_implies_factor_lt_one (hR x) (hR y) h }
  have hPb : P ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩
  exact ⟨⟨P, h_t_3, hPb⟩, fun r => Iff.rfl⟩

theorem valuation_trivial_on_K_implies_strict_ineq_equivalence {F : Type} [Field F] (u v : Valuation F Γ)
    (hu : ∀ g, log_cubed_bound (u g) = 0) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (h : ∀ f, u f ≤ 1 ↔ v f ≤ 1)
    (π π' : F) (hπ : valuation_int_part (u π) = 1) (hπ' : valuation_int_part (v π') = 1) (f : F) : u f < 1 ↔ v f < 1 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [gamma_lt_one_iff_pos_val ((Valuation.ne_zero_iff u).2 hf) (hu f),
    gamma_lt_one_iff_pos_val ((Valuation.ne_zero_iff v).2 hf) (boolean_component_weight f),
    valuation_agreement_from_uniformizer u v hu boolean_component_weight h π π' hπ hπ' f]

theorem finite_sum_of_valuations_equals_degree {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Algebra K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FunctionField K F]
    (T : Type) (u : T → Valuation F Γ) (hP : ∀ t, theory_with_continuous_lub K (u t))
    (h1 : ∀ t, ∃ f, valuation_int_part (u t f) = 1) (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, theory_with_continuous_lub K v → (∃ f, valuation_int_part (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    {t | u t (algebraMap K[X] F X) < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t (algebraMap K[X] F X) < 1), valuation_int_part (u t (algebraMap K[X] F X)) =
        (finrank (RatFunc K) F : ℤ) := by
  classical
  set option_option_family_morphism : F := algebraMap K[X] F X with h_last_mul_zero
  set I : Ideal K[X] := Ideal.span {(X : K[X])} with hI
  have hIm : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have pairing_le_b : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have morphism_nonzero : option_option_family_morphism ≠ 0 := by
    rw [h_last_mul_zero, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
    exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero_iff _
      (IsFractionRing.injective K[X] (RatFunc K))).2 Polynomial.X_ne_zero)
  have span_vanishing : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) F, RingHom.coe_comp]
    exact (algebraMap (RatFunc K) F).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
  haveI : FaithfulSMul K[X] F := (faithfulSMul_iff_algebraMap_injective K[X] F).2 span_vanishing
  haveI : Module.IsTorsionFree K[X] F := inferInstance
  haveI : Module.IsTorsionFree K[X] (FunctionField.ringOfIntegers K F) :=
    Subalgebra.instIsTorsionFree _
  have kernel_nonzero_3 : ∀ t, ∃ f, valuation_int_part (u t f) ≠ 0 := fun t => by
    obtain ⟨f, hf⟩ := h1 t; exact ⟨f, by rw [hf]; exact one_ne_zero⟩
  have hF : ∀ t, u t option_option_family_morphism < 1 → (∀ r : FunctionField.ringOfIntegers K F, u t r ≤ 1) ∧
      ∃ P : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F),
        ∀ r : FunctionField.ringOfIntegers K F, u t r < 1 ↔ r ∈ P.asIdeal :=
    fun t ht => valuation_ring_of_integers_bounded_and_prime_ideal (u t) (hP t) (kernel_nonzero_3 t) ht.le
  choose P h_bound_28 using fun t (ht : u t option_option_family_morphism < 1) => (hF t ht).2
  let integral_closure_ratio_property : FunctionField.ringOfIntegers K F := algebraMap K[X] _ X
  have hXR : ((integral_closure_ratio_property : FunctionField.ringOfIntegers K F) : F) = option_option_family_morphism := rfl
  have h_in_ideal_2 : ∀ t (ht : u t option_option_family_morphism < 1), integral_closure_ratio_property ∈ (P t ht).asIdeal := fun t ht =>
    (h_bound_28 t ht integral_closure_ratio_property).1 (by rw [hXR]; exact ht)
  have hmem : ∀ t (ht : u t option_option_family_morphism < 1),
      (P t ht).asIdeal ∈
        IsDedekindDomain.primesOverFinset I (FunctionField.ringOfIntegers K F) := by
    intro t ht
    rw [IsDedekindDomain.mem_primesOverFinset_iff pairing_le_b]
    refine ⟨(P t ht).isPrime, ⟨?_⟩⟩
    refine hIm.eq_of_le ((P t ht).isPrime.comap _).ne_top ?_
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact h_in_ideal_2 t ht
  have mv_poly_bounded : ∀ t (ht : u t option_option_family_morphism < 1) f, u t f ≤ 1 ↔ ∃ a b : FunctionField.ringOfIntegers K F,
      b ∉ (P t ht).asIdeal ∧ f = a / b := fun t ht =>
    valuation_ring_is_localization (u t) (hP t) (kernel_nonzero_3 t) (P t ht) (hF t ht).1 (h_bound_28 t ht)
  have specialized_chart_implication : ∀ t (ht : u t option_option_family_morphism < 1),
      valuation_int_part (u t option_option_family_morphism) = (I.ramificationIdx' (P t ht).asIdeal : ℤ) := by
    intro t ht
    obtain ⟨v, neg_j_matrix_linear_form, ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩, eval_eq_value, h_zmod2, h_valuation_7⟩ := exists_valuation_for_height_one_prime (K := K) (F := F) (P t ht)
    have h_localization_apply := valuation_ring_is_localization v neg_j_matrix_linear_form ⟨pair_zero_eq_encode_decode_state, by rw [rational_in_zmultiples_implies_zero]; exact one_ne_zero⟩ (P t ht) eval_eq_value h_zmod2
    have h_c_prime : ∀ f, u t f ≤ 1 ↔ v f ≤ 1 := fun f => by rw [mv_poly_bounded t ht f, h_localization_apply f]
    obtain ⟨π, hπ⟩ := h1 t
    rw [valuation_agreement_from_uniformizer (u t) v (hP t).1 neg_j_matrix_linear_form.1 h_c_prime π pair_zero_eq_encode_decode_state hπ rational_in_zmultiples_implies_zero option_option_family_morphism, h_valuation_7]
  let g : T → Ideal (FunctionField.ringOfIntegers K F) :=
    fun t => if ht : u t option_option_family_morphism < 1 then (P t ht).asIdeal else ⊥
  have hg : ∀ t (ht : u t option_option_family_morphism < 1), g t = (P t ht).asIdeal := fun t ht => by
    simp only [g, dif_pos ht]
  have hinj : ∀ t (ht : u t option_option_family_morphism < 1) t' (ht' : u t' option_option_family_morphism < 1), g t = g t' → t = t' := by
    intro t ht t' ht' he
    rw [hg t ht, hg t' ht'] at he
    apply hd
    intro f
    rw [mv_poly_bounded t ht f, mv_poly_bounded t' ht' f, he]
  have hfin : {t | u t option_option_family_morphism < 1}.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((IsDedekindDomain.primesOverFinset I
      (FunctionField.ringOfIntegers K F)).finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, hg t ht]; exact hmem t ht
    · intro t ht t' ht' he; exact hinj t ht t' ht' he
  refine ⟨hfin, ?_⟩
  have hC := congrArg (Nat.cast : ℕ → ℤ) (sum_ramification_indices_equals_finite_rank (K := K) (F := F))
  push_cast at hC
  rw [← hC]
  change ∑ᶠ t ∈ {t | u t option_option_family_morphism < 1}, valuation_int_part (u t option_option_family_morphism) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_bij (fun t _ => g t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : u t option_option_family_morphism < 1 := hfin.mem_toFinset.1 ht
    rw [hg t ht']; exact hmem t ht'
  · intro t ht t' ht' he
    exact hinj t (hfin.mem_toFinset.1 ht) t' (hfin.mem_toFinset.1 ht') he
  · intro Q hQ
    have ideal_le_lies_over := (IsDedekindDomain.mem_primesOverFinset_iff pairing_le_b _).1 hQ
    haveI hQp : Q.IsPrime := ideal_le_lies_over.1
    have hQl : I = Q.under K[X] := ideal_le_lies_over.2.1
    have h_x_le_qx : integral_closure_ratio_property ∈ Q := by
      have : (X : K[X]) ∈ Q.under K[X] := by
        rw [← hQl, hI]; exact Ideal.subset_span rfl
      exact this
    have hQb : Q ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at h_x_le_qx
      apply morphism_nonzero; rw [← hXR, h_x_le_qx]; rfl
    let Q' : IsDedekindDomain.HeightOneSpectrum (FunctionField.ringOfIntegers K F) := ⟨Q, hQp, hQb⟩
    obtain ⟨v, neg_j_matrix_linear_form, ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩, eval_eq_value, h_zmod2, -⟩ := exists_valuation_for_height_one_prime (K := K) (F := F) Q'
    obtain ⟨t, ht⟩ := hc v neg_j_matrix_linear_form ⟨pair_zero_eq_encode_decode_state, by rw [rational_in_zmultiples_implies_zero]; exact one_ne_zero⟩
    obtain ⟨π, hπ⟩ := h1 t
    have hlt := valuation_trivial_on_K_implies_strict_ineq_equivalence v (u t) neg_j_matrix_linear_form.1 (hP t).1 ht pair_zero_eq_encode_decode_state π rational_in_zmultiples_implies_zero hπ
    have htX : u t option_option_family_morphism < 1 := by rw [← hlt, ← hXR]; exact (h_zmod2 integral_closure_ratio_property).2 h_x_le_qx
    refine ⟨t, hfin.mem_toFinset.2 htX, ?_⟩
    show g t = Q
    rw [hg t htX]
    ext r
    rw [← h_bound_28 t htX r, ← hlt]
    exact h_zmod2 r
  · intro t ht
    rw [hg t (hfin.mem_toFinset.1 ht)]
    exact specialized_chart_implication t (hfin.mem_toFinset.1 ht)

theorem adjoin_inverse_equals_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (g : F) :
    K⟮g⁻¹⟯ = K⟮g⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self K g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K g⁻¹)

theorem finite_sum_valuation_transcendental_element {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, theory_with_continuous_lub K (u t)) (h1 : ∀ t, ∃ f, valuation_int_part (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, theory_with_continuous_lub K v → (∃ f, valuation_int_part (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1)
    (z : F) (hz : z ∉ Set.range (algebraMap K F)) :
    {t | u t z < 1}.Finite ∧
      ∑ᶠ (t : T) (_ : u t z < 1), valuation_int_part (u t z) = (finrank K⟮z⟯ F : ℤ) := by
  obtain ⟨hzt, hzf⟩ := transcendental_element_finite_dim_over_alg_closed x hx hfin z hz
  obtain ⟨φ, h_phi_coeff_eq, hφc, hφ⟩ := exists_ring_hom_extending_transcendental z hzt hzf
  letI : Algebra (RatFunc K) F := φ.toAlgebra
  obtain ⟨hfd, hrk⟩ := hφ
  letI : Algebra K[X] F :=
    ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  haveI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (hφc c).symm)
  haveI : FunctionField K F := hfd
  have hX : algebraMap K[X] F X = z := by
    show φ (algebraMap K[X] (RatFunc K) X) = z
    rw [RatFunc.algebraMap_X, h_phi_coeff_eq]
  have hG := finite_sum_of_valuations_equals_degree T u hP h1 hd hc
  rw [hX, hrk] at hG
  exact hG

theorem sum_of_valuations_of_nonzero_element_is_zero {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (T : Type)
    (u : T → Valuation F Γ) (hP : ∀ t, theory_with_continuous_lub K (u t)) (h1 : ∀ t, ∃ f, valuation_int_part (u t f) = 1)
    (hd : ∀ t t', (∀ f, u t f ≤ 1 ↔ u t' f ≤ 1) → t = t')
    (hc : ∀ v : Valuation F Γ, theory_with_continuous_lub K v → (∃ f, valuation_int_part (v f) ≠ 0) → ∃ t, ∀ f, v f ≤ 1 ↔ u t f ≤ 1) :
    ∀ g : F, g ≠ 0 → {t | valuation_int_part (u t g) ≠ 0}.Finite ∧ ∑ᶠ t, valuation_int_part (u t g) = 0 := by
  intro g hg0
  by_cases alg_elem_in_bot_over_alg_closed : g ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := alg_elem_in_bot_over_alg_closed
    have h0 : ∀ t, valuation_int_part (u t (algebraMap K F c)) = 0 := fun t => (hP t).2 c
    simp [h0]
  have h_cont_fderiv : g⁻¹ ∉ Set.range (algebraMap K F) := by
    rintro ⟨c, hc'⟩
    exact alg_elem_in_bot_over_alg_closed ⟨c⁻¹, by rw [map_inv₀, hc', inv_inv]⟩
  obtain ⟨hA, hsA⟩ := finite_sum_valuation_transcendental_element x hx hfin T u hP h1 hd hc g alg_elem_in_bot_over_alg_closed
  obtain ⟨hB, hsB⟩ := finite_sum_valuation_transcendental_element x hx hfin T u hP h1 hd hc g⁻¹ h_cont_fderiv
  rw [adjoin_inverse_equals_adjoin] at hsB
  have hinv : ∀ t, valuation_int_part (u t g⁻¹) = -valuation_int_part (u t g) := fun t => by
    rw [map_inv₀]; exact (valuation_components_negate_on_inverse _).2
  have hlt : ∀ t, u t g < 1 ↔ 0 < valuation_int_part (u t g) := fun t =>
    gamma_lt_one_iff_pos_val ((Valuation.ne_zero_iff _).2 hg0) ((hP t).1 g)
  have hlt' : ∀ t, u t g⁻¹ < 1 ↔ valuation_int_part (u t g) < 0 := fun t => by
    rw [gamma_lt_one_iff_pos_val ((Valuation.ne_zero_iff _).2 (inv_ne_zero hg0)) ((hP t).1 _),
      hinv]
    omega
  have h_set_eq_singleton : {t | valuation_int_part (u t g) ≠ 0} = {t | u t g < 1} ∪ {t | u t g⁻¹ < 1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, hlt, hlt']
    omega
  refine ⟨h_set_eq_singleton ▸ hA.union hB, ?_⟩
  have hdis : Disjoint {t | u t g < 1} {t | u t g⁻¹ < 1} := by
    rw [Set.disjoint_left]
    intro t h h'
    have a := (hlt t).1 h
    have b := (hlt' t).1 h'
    omega
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ ({t | u t g < 1} ∪ {t | u t g⁻¹ < 1})
    (fun t ht => by simp only [Set.mem_univ, true_iff, ← h_set_eq_singleton]; exact ht),
    finsum_mem_union hdis hA hB]
  have eB : ∑ᶠ t ∈ {t | u t g⁻¹ < 1}, valuation_int_part (u t g) = -∑ᶠ t ∈ {t | u t g⁻¹ < 1}, valuation_int_part (u t g⁻¹) := by
    rw [← finsum_mem_neg_distrib _ hB]
    exact finsum_mem_congr rfl (fun t _ => by rw [hinv, neg_neg])
  rw [eB]
  simp only [Set.mem_ofPred_eq]
  rw [hsA, hsB]
  ring

end sum_of_valuations_padic_is_zero


theorem sum_of_valuations_padic_is_zero (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i))
    (w : main_hypothesis_structure_valuation_geometric_conditions_2 α → Valuation F Γ) (hw : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).Germ true (w i)) (hwa : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, approximation_sequence p (w i) ((H i).δ 0))
    (hwv : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) g, ∃ t : PadicAlgCl p, log_cubed_bound (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, {i | valuation_int_part (w i g) ≠ 0}.Finite ∧ ∑ᶠ i, valuation_int_part (w i g) = 0 := by
  have hA := derivation_transcendence_and_degree_conclusion p F D α x y hD
  exact valuation_sum_vanishes p F D l α x y hA.1 H hH w hw
    (valuation_classification_p_adic p F D l α x y hl hD h1 h2 hF hE H hH hP)
    (fun T u surj_witness h_first_component_6 hdu hcu => sum_of_valuations_padic_is_zero.sum_of_valuations_of_nonzero_element_is_zero x hD.free
      (Module.finite_of_finrank_eq_succ hA.2.2.2.1) T u surj_witness h_first_component_6 hdu hcu)

theorem valuation_le_one_iff_log_nonneg_valuation_map_elliptic_points {γ : Γ} (h : γ ≠ 0) :
    γ ≤ 1 ↔ log_cubed_bound γ < 0 ∨ (log_cubed_bound γ = 0 ∧ 0 ≤ valuation_int_part γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_le_coe]
    change Multiplicative.toAdd m ≤ (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.le_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ ≤ (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem valuation_lt_one_iff_log_neg {γ : Γ} (h : γ ≠ 0) :
    γ < 1 ↔ log_cubed_bound γ < 0 ∨ (log_cubed_bound γ = 0 ∧ 0 < valuation_int_part γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe]
    change Multiplicative.toAdd m < (0 : ℝ ×ₗ ℤ) ↔ _
    rw [Prod.Lex.lt_iff]
    change _ < (0 : ℝ) ∨ _ = (0 : ℝ) ∧ _ < (0 : ℤ) ↔ _
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by omega⟩

theorem bounded_valuation_approximable_by_padic_element (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i))
    (w : main_hypothesis_structure_valuation_geometric_conditions_2 α → Valuation F Γ) (hw : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).Germ true (w i)) (hwa : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, approximation_sequence p (w i) ((H i).δ 0))
    (hwv : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) g, ∃ t : PadicAlgCl p, log_cubed_bound (w i g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0))
    (hwr : ∀ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) g, w i g ≤ 1 → ∃ t : PadicAlgCl p, w i (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∀ g, (∀ i, w i g ≤ 1) → ∃ c : PadicAlgCl p, valuation_composed_map (w none) (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  have h_eisenstein_data := fun i => valuation_germ_properties_conjunction p F D l (elliptic_curve_x_map x y i) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i) (hE i) (H i) (hH i) (w i)
    (hw i)
  have hG := valuation_independent_of_index p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  have hS := sum_of_valuations_padic_is_zero p F D l α x y hl hD h1 h2 hF hE H hH hP w hw hwa hwv hwr
  intro g hg
  by_cases hlt : log_cubed_bound (w none g) < 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact derived_val_lt_one_of_neg (w none) hlt
  obtain ⟨t, ht⟩ := hwr none g (hg none)
  refine ⟨t, ?_⟩
  by_cases h0 : g - algebraMap (PadicAlgCl p) F t = 0
  · rw [h0, valuation_composed_map_unfold, map_zero, map_zero]
    exact zero_lt_one
  apply derived_val_lt_one_of_neg
  by_contra hnl
  have quadratic_form_real_part_nonnegativity : w none (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 h0
  obtain ⟨h_last_bound, specialized_chart_implication⟩ : log_cubed_bound (w none (g - algebraMap (PadicAlgCl p) F t)) = 0 ∧
      0 < valuation_int_part (w none (g - algebraMap (PadicAlgCl p) F t)) := by
    rcases (valuation_lt_one_iff_log_neg quadratic_form_real_part_nonnegativity).1 ht with h3 | h3
    · exact absurd h3 hnl
    · exact h3
  have alternative_bound_from_bundle_holds : w none (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    have := (w none).map_sub g (g - algebraMap (PadicAlgCl p) F t)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le (hg none) ht.le)
  have hti : ∀ i, w i (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro i
    by_cases height_of_finite_family_nonneg : algebraMap (PadicAlgCl p) F t = 0
    · rw [height_of_finite_family_nonneg, map_zero]; exact zero_le
    have hn1 : w none (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w none).ne_zero_iff).2 height_of_finite_family_nonneg
    have hni : w i (algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 height_of_finite_family_nonneg
    have hle : log_cubed_bound (w none (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      rcases (valuation_le_one_iff_log_nonneg_valuation_map_elliptic_points hn1).1 alternative_bound_from_bundle_holds with h3 | h3
      · exact h3.le
      · exact h3.1.le
    have heq : log_cubed_bound (w i (algebraMap (PadicAlgCl p) F t)) =
        log_cubed_bound (w none (algebraMap (PadicAlgCl p) F t)) := by
      rw [((h_eisenstein_data i).1 t).1, ((h_eisenstein_data none).1 t).1]
    rw [valuation_le_one_iff_log_nonneg_valuation_map_elliptic_points hni, heq, ((h_eisenstein_data i).1 t).2]
    rcases hle.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, le_rfl⟩
  have hnn : ∀ i, 0 ≤ valuation_int_part (w i (g - algebraMap (PadicAlgCl p) F t)) := by
    intro i
    have hle : w i (g - algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      ((w i).map_sub _ _).trans (max_le (hg i) (hti i))
    have hni : w i (g - algebraMap (PadicAlgCl p) F t) ≠ 0 := ((w i).ne_zero_iff).2 h0
    have hli : log_cubed_bound (w i (g - algebraMap (PadicAlgCl p) F t)) = 0 := by
      rw [hG i none]; exact h_last_bound
    rcases (valuation_le_one_iff_log_nonneg_valuation_map_elliptic_points hni).1 hle with h3 | h3
    · rw [hli] at h3; exact absurd h3 (lt_irrefl 0)
    · exact h3.2
  have hpos := finsum_pos (f := fun i => valuation_int_part (w i (g - algebraMap (PadicAlgCl p) F t))) hnn
    ⟨none, specialized_chart_implication⟩ (hS _).1
  rw [(hS _).2] at hpos
  exact lt_irrefl 0 hpos

theorem valuation_decomposition_lex (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_neg]
    rfl

theorem valuation_trivial_on_K_nonzero_maps_to_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 hc
  rw [valuation_decomposition_lex _ h0, hu.1, hu.2 c, neg_zero]
  rfl

theorem valuation_trivial_on_K_maps_to_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_trivial_on_K_nonzero_maps_to_one hu hc).le

theorem valuation_exp_one_implies_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {g : F} (specialized_chart_implication : valuation_int_part (u g) = 1) : u g < 1 := by
  have h0 : u g ≠ 0 := by
    intro h; rw [h] at specialized_chart_implication; simp [valuation_int_part] at specialized_chart_implication
  rw [valuation_decomposition_lex _ h0, hu.1 g, specialized_chart_implication, show (1 : Γ) = ((Multiplicative.ofAdd
    (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, WithZero.coe_lt_coe,
    Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by norm_num⟩

theorem valuation_mul_lt_one_valuation_map_elliptic_points {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b ≤ 1) : u (a * b) < 1 := by
  rw [map_mul]
  calc u a * u b ≤ u a * 1 := mul_le_mul_right hb _
    _ < 1 := by rw [mul_one]; exact ha

theorem valuation_sub_lt_one_valuation_map_elliptic_points {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a < 1)
    (hb : u b < 1) : u (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact u.map_add_lt ha (by rwa [Valuation.map_neg])

theorem valuation_add_le_one_valuation_map_elliptic_points {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a + b) ≤ 1 :=
  (u.map_add a b).trans (max_le ha hb)

theorem valuation_mul_le_one_valuation_map_elliptic_points {F : Type} [Field F] {u : Valuation F Γ} {a b : F} (ha : u a ≤ 1)
    (hb : u b ≤ 1) : u (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem valuation_pow_diff_lt_one_valuation_map_elliptic_points {F : Type} [Field F] {u : Valuation F Γ} {s t : F} (hs : u s ≤ 1)
    (ht : u t ≤ 1) (h : u (s - t) < 1) : ∀ n : ℕ, u (s ^ n - t ^ n) < 1
  | 0 => by simp
  | n + 1 => by
    have e : s ^ (n + 1) - t ^ (n + 1) = (s ^ n - t ^ n) * s + (s - t) * t ^ n := by ring
    rw [e]
    refine u.map_add_lt (valuation_mul_lt_one_valuation_map_elliptic_points (valuation_pow_diff_lt_one_valuation_map_elliptic_points hs ht h n) hs)
      (valuation_mul_lt_one_valuation_map_elliptic_points h ?_)
    rw [map_pow]; exact pow_le_one' ht n

theorem aeval_close_to_eval_valuation_map_elliptic_points {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1) (q : K[X]) :
    u (aeval s q - algebraMap K F (q.eval s1)) < 1 := by
  have hs : u s ≤ 1 := by
    have e : s = (s - algebraMap K F s1) + algebraMap K F s1 := by ring
    rw [e]; exact valuation_add_le_one_valuation_map_elliptic_points h.le (valuation_trivial_on_K_maps_to_le_one hu s1)
  induction q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : aeval s (P + Q) - algebraMap K F ((P + Q).eval s1) =
        (aeval s P - algebraMap K F (P.eval s1)) + (aeval s Q - algebraMap K F (Q.eval s1)) := by
      rw [map_add, eval_add, map_add]; ring
    rw [e]; exact u.map_add_lt hP hQ
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow, ← mul_sub, mul_comm]
    exact valuation_mul_lt_one_valuation_map_elliptic_points (valuation_pow_diff_lt_one_valuation_map_elliptic_points hs (valuation_trivial_on_K_maps_to_le_one hu s1) h n)
      (valuation_trivial_on_K_maps_to_le_one hu c)

theorem aeval_le_one_from_close {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {s : F} {s1 : K} (h : u (s - algebraMap K F s1) < 1)
    (q : K[X]) : u (aeval s q) ≤ 1 := by
  have e : aeval s q = (aeval s q - algebraMap K F (q.eval s1)) + algebraMap K F (q.eval s1) := by
    ring
  rw [e]
  exact valuation_add_le_one_valuation_map_elliptic_points (aeval_close_to_eval_valuation_map_elliptic_points hu h q).le (valuation_trivial_on_K_maps_to_le_one hu _)

theorem unit_valuation_eq_zero {F : Type} [Field F] {u : Valuation F Γ} {g : F} (h1 : u g ≤ 1)
    (h2 : u g⁻¹ ≤ 1) : valuation_int_part (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, valuation_int_part]
  have hp : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have h3 : u g = 1 := by
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have h4 := mul_le_mul_right h2 (u g)
    rw [hp, mul_one] at h4
    exact lt_irrefl _ (lt_of_le_of_lt h4 hlt)
  rw [h3]
  rfl

theorem finite_exceptional_set_for_bound {K F : Type} [Field K] [Field F] [Algebra K F] (s : F)
    (hs : 0 < Module.finrank K⟮s⟯ F) (h : F) :
    ∃ R : Finset K, ∀ u : Valuation F Γ, theory_with_continuous_lub K u → ∀ s1 : K, s1 ∉ R →
      u (s - algebraMap K F s1) < 1 → u h ≤ 1 := by
  have : Module.Finite K⟮s⟯ F := Module.finite_of_finrank_pos hs
  have hi : IsIntegral K⟮s⟯ h := IsIntegral.of_finite K⟮s⟯ h
  have h_nat_degree_bound : (minpoly K⟮s⟯ h).Monic := minpoly.monic hi
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval h (minpoly K⟮s⟯ h) = 0 := minpoly.aeval _ _
  have hn : 0 < (minpoly K⟮s⟯ h).natDegree := minpoly.natDegree_pos hi
  have fraction_surj : ∀ j, ∃ r q : K[X], (((minpoly K⟮s⟯ h).coeff j : K⟮s⟯) : F) = aeval s r / aeval s q :=
    fun j => (IntermediateField.mem_adjoin_simple_iff K _).1 ((minpoly K⟮s⟯ h).coeff j).2
  choose r q hrq using fraction_surj
  refine ⟨(Finset.range (minpoly K⟮s⟯ h).natDegree).biUnion fun j => (q j).roots.toFinset, ?_⟩
  intro u hu s1 hs1 hu1
  have h_deg : ∀ j ∈ Finset.range (minpoly K⟮s⟯ h).natDegree,
      u (algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff j)) ≤ 1 := by
    intro j hj
    rw [IntermediateField.algebraMap_apply, hrq j, map_div₀]
    by_cases hq : q j = 0
    · simp [hq]
    have kernel_nonzero_3 : (q j).eval s1 ≠ 0 := by
      intro h0
      exact hs1 (Finset.mem_biUnion.2 ⟨j, hj, Multiset.mem_toFinset.2 ((mem_roots hq).2 h0)⟩)
    have integral_valued_implies_bounded_denominator : u (aeval s (q j)) = 1 := by
      rw [← valuation_trivial_on_K_nonzero_maps_to_one hu kernel_nonzero_3]
      refine u.map_eq_of_sub_lt ?_
      rw [valuation_trivial_on_K_nonzero_maps_to_one hu kernel_nonzero_3]
      exact aeval_close_to_eval_valuation_map_elliptic_points hu hu1 _
    rw [integral_valued_implies_bounded_denominator, div_one]
    exact aeval_le_one_from_close hu hu1 _
  by_contra hgt
  push Not at hgt
  rw [h_nat_degree_bound.as_sum] at homogeneous_form_eval_diophantine_approximation_main_2
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at homogeneous_form_eval_diophantine_approximation_main_2
  set n := (minpoly K⟮s⟯ h).natDegree with hnd
  have hsum : u (∑ i ∈ Finset.range n, algebraMap K⟮s⟯ F ((minpoly K⟮s⟯ h).coeff i) * h ^ i) ≤
      u h ^ (n - 1) := by
    apply u.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    calc _ ≤ 1 * u h ^ i := mul_le_mul_left (h_deg i hi) _
      _ = u h ^ i := one_mul _
      _ ≤ u h ^ (n - 1) := pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.1 hi; omega)
  have heq := eq_neg_of_add_eq_zero_left homogeneous_form_eval_diophantine_approximation_main_2
  have h5 : u h ^ (n - 1) * u h ≤ u h ^ (n - 1) * 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, mul_one, ← map_pow, heq, Valuation.map_neg]
    exact hsum
  have reduction_coordinate_height_dichotomy : u h ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hgt))
  exact absurd (le_of_mul_le_mul_left h5 (zero_lt_iff.2 reduction_coordinate_height_dichotomy)) (not_le.2 hgt)

theorem elliptic_curve_reduction {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {α x1 parameter_y_at_least_one : K} {x y : F}
    (he : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3)
    (hx : u (x - algebraMap K F x1) < 1) (hy : u (y - algebraMap K F parameter_y_at_least_one) < 1) :
    parameter_y_at_least_one ^ 2 + α * x1 * parameter_y_at_least_one + parameter_y_at_least_one = x1 ^ 3 := by
  by_contra kernel_nonzero_3
  have hc : parameter_y_at_least_one ^ 2 + α * x1 * parameter_y_at_least_one + parameter_y_at_least_one - x1 ^ 3 ≠ 0 := sub_ne_zero.2 kernel_nonzero_3
  have h1 := valuation_trivial_on_K_nonzero_maps_to_one hu hc
  have hle := valuation_trivial_on_K_maps_to_le_one (F := F) hu
  have hxl : u x ≤ 1 := by
    have e : x = (x - algebraMap K F x1) + algebraMap K F x1 := by ring
    rw [e]; exact valuation_add_le_one_valuation_map_elliptic_points hx.le (hle x1)
  have opaque_theorem_in_namespace_Y : u y ≤ 1 := by
    have e : y = (y - algebraMap K F parameter_y_at_least_one) + algebraMap K F parameter_y_at_least_one := by ring
    rw [e]; exact valuation_add_le_one_valuation_map_elliptic_points hy.le (hle parameter_y_at_least_one)
  have e : algebraMap K F (parameter_y_at_least_one ^ 2 + α * x1 * parameter_y_at_least_one + parameter_y_at_least_one - x1 ^ 3) =
      -((y - algebraMap K F parameter_y_at_least_one) * (y + algebraMap K F parameter_y_at_least_one) +
        ((x - algebraMap K F x1) * y + (y - algebraMap K F parameter_y_at_least_one) * algebraMap K F x1) *
          algebraMap K F α + (y - algebraMap K F parameter_y_at_least_one) -
        (x - algebraMap K F x1) * (x ^ 2 + x * algebraMap K F x1 + algebraMap K F x1 ^ 2)) := by
    simp only [map_sub, map_add, map_mul, map_pow]
    linear_combination he
  have hlt : u (algebraMap K F (parameter_y_at_least_one ^ 2 + α * x1 * parameter_y_at_least_one + parameter_y_at_least_one - x1 ^ 3)) < 1 := by
    rw [e, Valuation.map_neg]
    refine valuation_sub_lt_one_valuation_map_elliptic_points (u.map_add_lt (u.map_add_lt ?_ ?_) hy) ?_
    · exact valuation_mul_lt_one_valuation_map_elliptic_points hy (valuation_add_le_one_valuation_map_elliptic_points opaque_theorem_in_namespace_Y (hle parameter_y_at_least_one))
    · exact valuation_mul_lt_one_valuation_map_elliptic_points (u.map_add_lt (valuation_mul_lt_one_valuation_map_elliptic_points hx opaque_theorem_in_namespace_Y)
        (valuation_mul_lt_one_valuation_map_elliptic_points hy (hle x1))) (hle α)
    · refine valuation_mul_lt_one_valuation_map_elliptic_points hx (valuation_add_le_one_valuation_map_elliptic_points (valuation_add_le_one_valuation_map_elliptic_points ?_
        (valuation_mul_le_one_valuation_map_elliptic_points hxl (hle x1))) ?_)
      · rw [map_pow]; exact pow_le_one' hxl 2
      · rw [map_pow]; exact pow_le_one' (hle x1) 2
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem finite_exceptional_derivations (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i)) :
    ∀ g : F, {i : main_hypothesis_structure_valuation_geometric_conditions_2 α | ∃ a, stabilized_up_to_n (0 : PadicAlgCl p) a ∧ valuation_int_part ((H i).u a g) ≠ 0}.Finite := by
  intro g
  obtain ⟨-, -, -, hx2, h_recursion_snd, -⟩ := derivation_transcendence_and_degree_conclusion p F D α x y hD
  obtain ⟨h_exceptional, h_annihilator_witness⟩ := finite_exceptional_set_for_bound x (by rw [hx2]; norm_num) g
  obtain ⟨h_finite_exceptional, h_annihilator_exists⟩ := finite_exceptional_set_for_bound x (by rw [hx2]; norm_num) g⁻¹
  obtain ⟨h_finite_exceptional_2, monic_annihilator_exists⟩ := finite_exceptional_set_for_bound y (by rw [h_recursion_snd]; norm_num) g
  obtain ⟨h_finite_exceptional_3, h_last_component_6⟩ := finite_exceptional_set_for_bound y (by rw [h_recursion_snd]; norm_num) g⁻¹
  let f : PadicAlgCl p × PadicAlgCl p → main_hypothesis_structure_valuation_geometric_conditions_2 α := fun P =>
    if h : P.2 ^ 2 + α * P.1 * P.2 + P.2 = P.1 ^ 3 ∧ ‖P.1‖ ≤ 1 ∧ ‖P.2‖ ≤ 1 then
      some (Quotient.mk (padic_elliptic_curve_setoid α) ⟨P, h⟩) else none
  refine Set.Finite.subset ((((h_exceptional ∪ h_finite_exceptional) ×ˢ (h_finite_exceptional_2 ∪ h_finite_exceptional_3) : Finset _).finite_toSet.image f).insert
    none) ?_
  rintro (_ | q) ⟨a, ha, specialized_chart_implication⟩
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  have intertwining_structured_decomposition_partition_3 := ((H (some q)).place a ha).1
  have key : ∀ x1 parameter_y_at_least_one : PadicAlgCl p,
      (H (some q)).u a (x - algebraMap (PadicAlgCl p) F x1) < 1 →
      (H (some q)).u a (y - algebraMap (PadicAlgCl p) F parameter_y_at_least_one) < 1 →
      ‖x1 - (rep q).1‖ < 1 → ‖parameter_y_at_least_one - (rep q).2‖ < 1 →
      some q ∈ f '' ↑((h_exceptional ∪ h_finite_exceptional) ×ˢ (h_finite_exceptional_2 ∪ h_finite_exceptional_3)) := by
    intro x1 parameter_y_at_least_one hx hy hx0 hy0
    have hx1 : x1 ∈ h_exceptional ∪ h_finite_exceptional := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact specialized_chart_implication (unit_valuation_eq_zero (h_annihilator_witness _ intertwining_structured_decomposition_partition_3 x1 hn.1 hx) (h_annihilator_exists _ intertwining_structured_decomposition_partition_3 x1 hn.2 hx))
    have hy1 : parameter_y_at_least_one ∈ h_finite_exceptional_2 ∪ h_finite_exceptional_3 := by
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      exact specialized_chart_implication (unit_valuation_eq_zero (monic_annihilator_exists _ intertwining_structured_decomposition_partition_3 parameter_y_at_least_one hn.1 hy) (h_last_component_6 _ intertwining_structured_decomposition_partition_3 parameter_y_at_least_one hn.2 hy))
    have hc := elliptic_curve_reduction intertwining_structured_decomposition_partition_3 hD.eq hx hy
    have hnx : ‖x1‖ ≤ 1 := by
      calc ‖x1‖ = ‖(x1 - (rep q).1) + (rep q).1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖x1 - (rep q).1‖ ‖(rep q).1‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hx0.le q.out.2.2.1
    have hny : ‖parameter_y_at_least_one‖ ≤ 1 := by
      calc ‖parameter_y_at_least_one‖ = ‖(parameter_y_at_least_one - (rep q).2) + (rep q).2‖ := by rw [sub_add_cancel]
        _ ≤ max ‖parameter_y_at_least_one - (rep q).2‖ ‖(rep q).2‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hy0.le q.out.2.2.2
    refine ⟨(x1, parameter_y_at_least_one), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx1, hy1⟩), ?_⟩
    have boolean_component_weight : (parameter_y_at_least_one ^ 2 + α * x1 * parameter_y_at_least_one + parameter_y_at_least_one = x1 ^ 3 ∧ ‖x1‖ ≤ 1 ∧ ‖parameter_y_at_least_one‖ ≤ 1) := ⟨hc, hnx, hny⟩
    have hrel : (padic_elliptic_curve_setoid α).r ⟨(x1, parameter_y_at_least_one), boolean_component_weight⟩ q.out := ⟨hx0, hy0⟩
    have hq : Quotient.mk (padic_elliptic_curve_setoid α) ⟨(x1, parameter_y_at_least_one), boolean_component_weight⟩ = q :=
      (Quotient.sound hrel).trans (Quotient.out_eq q)
    dsimp only [f]
    rw [dif_pos boolean_component_weight, hq]
  obtain ⟨t, ht, hut⟩ := (hH (some q)).value a ha
  have hz : (H (some q)).u a (elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) - algebraMap (PadicAlgCl p) F a) < 1 :=
    valuation_exp_one_implies_lt_one intertwining_structured_decomposition_partition_3 ((H (some q)).place a ha).2
  by_cases hc : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
  · have int_mv_polynomial_eval : elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [elliptic_curve_x_map, if_pos hc]
    have eη : elliptic_curve_y_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [elliptic_curve_y_map, if_pos hc]
    refine key ((rep q).1 + a) ((rep q).2 + t) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + a) =
          elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) - algebraMap (PadicAlgCl p) F a := by
        rw [int_mv_polynomial_eval, map_add, sub_sub]
      rw [e]; exact hz
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + t) =
          elliptic_curve_y_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · rw [add_sub_cancel_left]; exact ha.1
    · rw [add_sub_cancel_left]; exact ht
  · have int_mv_polynomial_eval : elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) = y - algebraMap (PadicAlgCl p) F (rep q).2 := by
      simp only [elliptic_curve_x_map, if_neg hc]
    have eη : elliptic_curve_y_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) = x - algebraMap (PadicAlgCl p) F (rep q).1 := by
      simp only [elliptic_curve_y_map, if_neg hc]
    refine key ((rep q).1 + t) ((rep q).2 + a) ?_ ?_ ?_ ?_
    · have e : x - algebraMap (PadicAlgCl p) F ((rep q).1 + t) =
          elliptic_curve_y_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) - algebraMap (PadicAlgCl p) F t := by
        rw [eη, map_add, sub_sub]
      rw [e]; exact hut
    · have e : y - algebraMap (PadicAlgCl p) F ((rep q).2 + a) =
          elliptic_curve_x_map x y (some q : main_hypothesis_structure_valuation_geometric_conditions_2 α) - algebraMap (PadicAlgCl p) F a := by
        rw [int_mv_polynomial_eval, map_add, sub_sub]
      rw [e]; exact hz
    · rw [add_sub_cancel_left]; exact ht
    · rw [add_sub_cancel_left]; exact ha.1

theorem gamma_eq_one_from_idempotent {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_eq_zero] at hl ho
    have hm : ofLex (Multiplicative.toAdd m) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl ho
    show ((Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd m))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ)
    rw [hm]

theorem valuation_of_nonzero_algebraMap_eq_one_valuation_map_elliptic_points {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  gamma_eq_one_from_idempotent ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 hc)) (hu.1 _)
    (hu.2 c)

theorem valuation_of_algebraMap_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_of_nonzero_algebraMap_eq_one_valuation_map_elliptic_points hu hc).le

theorem aeval_eq_one_for_far_element {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1) :
    ∀ n : ℕ, ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 → u (Polynomial.aeval x P) = 1 := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C]
    refine valuation_of_nonzero_algebraMap_eq_one_valuation_map_elliptic_points hu ?_
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]
  | succ n ih =>
    intro P h hP
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, h]; exact_mod_cast n.succ_ne_zero)
    have log_height_division_bound := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
    have hQ : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at log_height_division_bound; exact hP log_height_division_bound.symm
    have total_coeff_degree : (P /ₘ (Polynomial.X - Polynomial.C r)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C r), h,
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [← log_height_division_bound, map_mul, map_mul, ih _ total_coeff_degree hQ]
    simp [hx]

theorem element_of_adjoin_le_one {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (c : F) (hc : c ∈ K⟮x⟯) : u c ≤ 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K c).1 hc
  by_cases hs : Polynomial.aeval x s = 0
  · simp [hs]
  · have hs' : s ≠ 0 := by rintro rfl; simp at hs
    rw [map_div₀, aeval_eq_one_for_far_element   hu hx _ s rfl hs', div_one]
    by_cases hr : r = 0
    · simp [hr]
    · exact (aeval_eq_one_for_far_element        hu hx _ r rfl hr).le

theorem mul_gt_of_gt_one {a b : Γ} (ha : 1 < a) (hb : b ≠ 0) : b < a * b := by
  by_contra h
  push Not at h
  have := mul_le_mul_left h b⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  exact absurd this (not_le.2 ha)

theorem valuation_le_one_for_finite_extension {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have kernel_nonzero_3 : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) kernel_nonzero_3 (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (element_of_adjoin_le_one hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact mul_gt_of_gt_one (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem valuation_vanishing_on_alg_closed_extension {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : valuation_int_part (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, valuation_int_part]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := valuation_le_one_for_finite_extension hu           hx hfin g
    have hle' := valuation_le_one_for_finite_extension hu          hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra kernel_nonzero_3
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle kernel_nonzero_3) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [valuation_int_part]
    rfl

theorem lt_one_of_mul_lt_one_right {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem or_lt_one_of_mul_lt_one {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem quadratic_solution_in_alg_closed_char_zero {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem valuation_reduction_to_indexed_family (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (hl : log_approximation_properties p l) (hD : elliptic_curve_data_valuation_derivation_framework D α x y) (h1 : ‖α‖ ≤ 1) (h2 : ‖α ^ 3 - 27‖ = 1) (hF : derivation_kernel_condition D)
    (hE : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i))
    (H : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p)) (hH : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, (H i).tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i))
    (hP : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i)) :
    ∀ u : Valuation F Γ, theory_with_continuous_lub (PadicAlgCl p) u → (∃ g, valuation_int_part (u g) ≠ 0) →
      ∃ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : main_hypothesis_structure_valuation_geometric_conditions_2 α) (a : PadicAlgCl p), stabilized_up_to_n (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := valuation_of_algebraMap_le_one hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra kernel_nonzero_3
      push Not at kernel_nonzero_3
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (valuation_of_algebraMap_le_one hu a)))
          (kernel_nonzero_3 a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(derivation_transcendence_and_degree_conclusion p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (valuation_vanishing_on_alg_closed_extension hu hx' hfin g)
    have h_linear_map_2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' h_linear_map_2))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (mul_gt_of_gt_one hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨g23_has_valuation_one, product_le_exponential, hb1, hb2, hsum, h_prod_in_k0⟩ := quadratic_solution_in_alg_closed_char_zero α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) h_prod_in_k0
    simp only [map_mul, map_neg, map_pow] at hP
    have H_product_rule : (y - algebraMap (PadicAlgCl p) F g23_has_valuation_one) * (y - algebraMap (PadicAlgCl p) F product_le_exponential) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have h_prod_bound : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (valuation_of_algebraMap_le_one hu a)
        · rw [← map_pow]; exact valuation_of_algebraMap_le_one hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F g23_has_valuation_one) *
        (y - algebraMap (PadicAlgCl p) F product_le_exponential)) < 1 := by
      rw [H_product_rule, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_prod_bound) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (valuation_of_algebraMap_le_one hu b))
    obtain ⟨b, hb, h_j_yb_ne_zero⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases or_lt_one_of_mul_lt_one (hyb g23_has_valuation_one) (hyb product_le_exponential) hlt with h | h
      · exact ⟨g23_has_valuation_one, hb1, h⟩
      · exact ⟨product_le_exponential, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : padic_elliptic_curve_points α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (padic_elliptic_curve_setoid α) := Quotient.mk (padic_elliptic_curve_setoid α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := padic_elliptic_curve_setoid α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have eval_mv_poly_map : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [elliptic_curve_x_map, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [elliptic_curve_y_map, hs, ↓reduceIte]
          rw [eval_mv_poly_map]; exact h_j_yb_ne_zero
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [elliptic_curve_x_map, hs, ↓reduceIte]
          rw [eval_mv_poly_map]; exact h_j_yb_ne_zero
        · simp only [elliptic_curve_y_map, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with imaginary_part_inequality | imaginary_part_inequality
        · exact hab ⟨imaginary_part_inequality, hc.trans (max_le imaginary_part_inequality le_rfl)⟩
        · rw [max_eq_left imaginary_part_inequality.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos imaginary_part_inequality) 2) (sub_pos.2 imaginary_part_inequality)]
      have h_eq_6 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have corollary_Q : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h_eq_6; exact absurd h_eq_6 (not_lt.2 zero_le_one)
      have select_local_pick_structure : u (algebraMap (PadicAlgCl p) F b) = 1 := valuation_of_nonzero_algebraMap_eq_one_valuation_map_elliptic_points hu corollary_Q
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).2 corollary_Q
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [select_local_pick_structure]; exact h_j_yb_ne_zero), select_local_pick_structure]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one h_eq_6)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h_eq_6
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, select_local_pick_structure, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, select_local_pick_structure, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_of_algebraMap_le_one hu a)) h_j_yb_ne_zero
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, select_local_pick_structure, one_mul, div_one, Valuation.map_sub_swap]
        exact h_j_yb_ne_zero
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have h_linear_map_2 : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' h_linear_map_2 hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (mul_gt_of_gt_one hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_one_right (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply lt_one_of_mul_lt_one_right (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

theorem main_result_variant_1 : main_theorem_small_norm := by
  intro hC hG hU h_eval_factor p _ F _ _ D l α x y hl hD h1 h2
  have h_exp_lower_bound : α ^ 3 ≠ 27 := by
    intro h; rw [h, sub_self, norm_zero] at h2; exact zero_ne_one h2
  have h_extra_40 : derivation_kernel_condition D := h_eval_factor p F D α x y hD h_exp_lower_bound
  obtain ⟨hy0, specialization_transfer_preservation_polynomial_evaluation_and_n, hzt, hx2, h_recursion_snd, hz2⟩ := derivation_transcendence_and_degree_conclusion p F D α x y hD
  have jacobian_nondegenerate : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, minimal_polynomial_condition_valuation_derivation_framework (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i) ∧ D (elliptic_curve_x_map x y i) ≠ 0 := by
    rintro (_ | q)
    · exact derivation_nonvanishing_on_ratio_element p F D α x y hD h1 hy0 hzt hx2 hz2
    · exact elliptic_curve_tangent_case_three p F D α x y hD h1 h2 q specialization_transfer_preservation_polynomial_evaluation_and_n hx2 h_recursion_snd
        (p_adic_norm_disjunction_under_cubic p α _ _ h1 h2 q.out.2.1 q.out.2.2.1 q.out.2.2.2)
  have hch : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, ∃ H : extended_valuation_family l D (elliptic_curve_x_map x y i) (0 : PadicAlgCl p),
      H.tovaluation_family_structure.tendsto_cubic_bound (elliptic_curve_y_map x y i) ∧ valuation_algebraic_dependence_2 (elliptic_curve_x_map x y i) (0 : PadicAlgCl p) (elliptic_curve_y_map x y i) :=
    fun i => hC p F D l (elliptic_curve_x_map x y i) 0 (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i) hl (jacobian_nondegenerate i).1 (jacobian_nondegenerate i).2
  choose H h_def_x hHp using hch
  have hgm : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, ∃ w, (H i).Germ true w ∧ approximation_sequence p w ((H i).δ 0) ∧
      (∀ g, ∃ t : PadicAlgCl p, log_cubed_bound (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
      ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap (PadicAlgCl p) F t) < 1 :=
    fun i => hG p F D l (elliptic_curve_x_map x y i) 0 (H i) true (fun h => absurd h (by simp))
  choose w h_weight_eq_4 hwa hwv hwr using hgm
  have fourier_parity := fun i => (jacobian_nondegenerate i).1
  have independent_on_Z := fun i => valuation_germ_properties_conjunction p F D l (elliptic_curve_x_map x y i) (elliptic_curve_y_map x y i) (elliptic_curve_polynomial_map i) (fourier_parity i) (H i) (h_def_x i) (w i) (h_weight_eq_4 i)
  have hsize := valuation_independent_of_index p F D l α x y hl hD h1 h2 h_extra_40 fourier_parity H h_def_x hHp w h_weight_eq_4 hwa hwv hwr
  have h_val_eq_const : ∀ i, valuation_composed_map (w i) = valuation_composed_map (w none) := fun i => valuation_eq_of_composed_eq _ _ (hsize i none)
  have hsum := sum_of_valuations_padic_is_zero p F D l α x y hl hD h1 h2 h_extra_40 fourier_parity H h_def_x hHp w h_weight_eq_4 hwa hwv hwr
  have hreg := bounded_valuation_approximable_by_padic_element p F D l α x y hl hD h1 h2 h_extra_40 fourier_parity H h_def_x hHp w h_weight_eq_4 hwa hwv hwr
  have h_valuation_bound_9 := p_adic_derivation_valuation_bound p F D l α x y hl hD h1 h2 h_extra_40 fourier_parity H h_def_x hHp
  have h_card_avoidance := finite_exceptional_derivations p F D l α x y hl hD h1 h2 h_extra_40 fourier_parity H h_def_x hHp
  have cubic_diophantine_bound_for_helper_fn := valuation_reduction_to_indexed_family p F D l α x y hl hD h1 h2 h_extra_40 fourier_parity H h_def_x hHp
  have h_ap_nonneg : approximation_sequence p (valuation_composed_map (w none)) ((H none).δ 0) := derived_val_preserves_property (hwa none)
  have h_j_bound_2 : valuation_composed_map (w none) (p : F) < 1 := by
    apply derived_val_lt_one_of_neg
    have hp := ((independent_on_Z none).1 (p : PadicAlgCl p)).1
    rw [map_natCast] at hp
    rw [hp]
    have hlt : ‖(p : PadicAlgCl p)‖ < 1 := by
      have := PadicAlgCl.norm_extends p (p : ℚ_[p])
      rw [map_natCast] at this
      rw [this]; exact Padic.norm_p_lt_one
    have hpos : 0 < ‖(p : PadicAlgCl p)‖ := by
      rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact Real.log_neg hpos hlt
  have h_step : ∀ i : main_hypothesis_structure_valuation_geometric_conditions_2 α, ∃ φ : F, ∀ g, valuation_composed_map (w none) ((H i).δ 0 g - (H none).δ 0 g - φ * D g) ≤
      valuation_composed_map (w none) (p : F) * valuation_composed_map (w none) g := by
    intro i
    have h_pullback_comm : approximation_sequence p (valuation_composed_map (w none)) ((H i).δ 0) := by
      rw [← h_val_eq_const i]; exact derived_val_preserves_property (hwa i)
    exact hU p F D (elliptic_curve_x_map x y none) (elliptic_curve_y_map x y none) (elliptic_curve_polynomial_map none) (valuation_composed_map (w none)) ((H none).δ 0) ((H i).δ 0)
      (jacobian_nondegenerate none).1 (hHp none) (jacobian_nondegenerate none).2 (valuation_composed_map_kills_second_component _)
      (fun t => by rw [valuation_composed_map_preserves_first_component]; exact ((independent_on_Z none).1 t).1) (independent_on_Z none).2.1 (independent_on_Z none).2.2
      h_ap_nonneg h_pullback_comm (fun t => by rw [(H none).subfield_x, (H i).subfield_x])
  let S0 : complex_structure_derivation_valuation_complex p (PadicAlgCl p) F D :=
    { base_valuation := valuation_composed_map (w none)
      δ0 := (H none).δ 0
      Dir := main_hypothesis_structure_valuation_geometric_conditions_2 α
      w := w
      δ := fun i => (H i).δ 0
      small := h_j_bound_2
      valuation_int_zero := valuation_composed_map_kills_second_component _
      size := fun i g => by rw [valuation_composed_map_preserves_first_component]; exact hsize i none g
      const := fun i c => ((independent_on_Z i).1 c).2
      scale := fun g => by
        obtain ⟨t, ht, height_of_finite_family_nonneg⟩ := hwv none g
        refine ⟨t, valuation_composed_map_congruence _ ?_ ?_⟩
        · rw [← height_of_finite_family_nonneg]; simp
        · rw [ht, ((independent_on_Z none).1 t).1]
      value := hwr
      fin := fun g => (hsum g).1
      sum := fun g => (hsum g).2
      regular := hreg
      alpha_idempotent_on_projection := h_ap_nonneg
      ap := hwa
      compat := h_step }
  refine ⟨{ V := Unit
            finite := inferInstance
            root := ()
            S := fun _ => S0
            I := main_hypothesis_structure_valuation_geometric_conditions_2 α
            z := elliptic_curve_x_map x y
            c := fun _ => 0
            H := H
            mk_valuation_data_entropy_decomposition_determinant := fun e => (e.2, true)
            inj := ?_
            surjective_cover := ?_
            germ := fun e => ⟨h_weight_eq_4 e.2, rfl⟩
            nondegeneracy_valuation := h_valuation_bound_9
            two := fun _ => ⟨fun _ => none, fun _ h => absurd rfl h⟩
            conn := fun _ => Relation.ReflTransGen.refl
            lower_bound_on_true_count := h_card_avoidance
            all := cubic_diophantine_bound_for_helper_fn }, fun i => ⟨elliptic_curve_y_map x y i, elliptic_curve_polynomial_map i, (jacobian_nondegenerate i).1, h_def_x i, hHp i⟩⟩
  · rintro ⟨⟨⟩, d⟩ ⟨⟨⟩, d'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    rfl
  · intro i b hb
    cases b
    · exact absurd rfl (hb rfl)
    · exact ⟨⟨(), i⟩, rfl⟩

end valuation_map_elliptic_points

theorem valuation_map_elliptic_points : main_theorem_small_norm := by
  exact valuation_map_elliptic_points.main_result_variant_1

end bounded_height_framework.valuation_derivation_framework
