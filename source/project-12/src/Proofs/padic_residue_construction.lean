import Proofs.valuation_tree_structure

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open bounded_height_framework.derivation_valuation_complex
open Classical


namespace cyclic_valuation_construction

def zero_int_component_hom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' zero_int_component_hom

theorem proj_monotone : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [zero_int_component_hom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def padic_unit_setoid (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def residue_class_quotient_type (p : ℕ) [Fact p.Prime] : Type := Quotient (padic_unit_setoid p)

def rep {p : ℕ} [Fact p.Prime] (q : residue_class_quotient_type p) : PadicAlgCl p := (Quotient.out q).1

theorem representative_norm_one {p : ℕ} [Fact p.Prime] (q : residue_class_quotient_type p) : ‖rep q‖ = 1 := (Quotient.out q).2

def one_2 (p : ℕ) [Fact p.Prime] : residue_class_quotient_type p := Quotient.mk _ ⟨1, norm_one⟩

structure derivation_on_polynomial_ring {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  imaginary_part_det : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def mass_construction {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def base_polynomial_cyclic_valuation_construction (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def shifted_polynomial_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def valuation_extension_condition_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : extended_valuation_family l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ approximation_sequence p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, log_cubed_bound (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure main_construction_data_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)) (zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3))
    (spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ) : Prop where
  cross_rel : log_approximation_properties p l
  flow : derivation_kernel_condition D
  sigma_tendsto_at_top : 1 < ‖α‖
  triangular_map : derivation_on_polynomial_ring D α X Y Z
  derivation_on_poly_ring : derivation_on_polynomial_ring D α Z X Y
  decomposition_identity_norm_automorphism_bounds : zp = Z / X
  tendsto_cubic_bound_2 : filtration_decomp.tovaluation_family_structure.tendsto_cubic_bound (Z / algebraMap (PadicAlgCl p) F α)
  valuation_dependence : valuation_algebraic_dependence_2 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  cubic_bound_2 : zp_filtration.tovaluation_family_structure.tendsto_cubic_bound (Y / algebraMap (PadicAlgCl p) F α)
  alg_dependence : valuation_algebraic_dependence_2 zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  tendsto_cubic_bound_3 : ∀ q, (spectral_sl2_analytic q).tovaluation_family_structure.tendsto_cubic_bound (Z / algebraMap (PadicAlgCl p) F α)
  alg_dependence_2 : ∀ q, valuation_algebraic_dependence_2 (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  analytic_extension_with_derivative_constraints : valuation_extension_condition_cyclic_valuation_construction filtration_decomp true (w none)
  valuation_ext_cond : valuation_extension_condition_cyclic_valuation_construction zp_filtration false (w (some none))
  valuation_extension : ∀ q, valuation_extension_condition_cyclic_valuation_construction (spectral_sl2_analytic q) true (w (some (some q)))

def base_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (one_2 p)))).map proj proj_monotone

def delta_selector {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)) (zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3))
    (spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (residue_class_quotient_type p)) → F → F
  | none => filtration_decomp.δ 0
  | some none => zp_filtration.δ 0
  | some (some q) => (spectral_sl2_analytic q).δ 0

def ratio_with_offset {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (residue_class_quotient_type p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def target_value_selector {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (residue_class_quotient_type p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def combined_derivation_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (filtration_decomp : ∀ j : Fin 3, extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (spectral_sl2_analytic : ∀ (j : Fin 3) (q : residue_class_quotient_type p), extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, extended_valuation_family l D (ratio_with_offset v i) (target_value_selector α i)
  | (j, none) => filtration_decomp j
  | (j, some q) => spectral_sl2_analytic j q

structure good_tuple_structure_truncated_gauge_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (filtration_decomp : ∀ j : Fin 3, extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (spectral_sl2_analytic : ∀ (j : Fin 3) (q : residue_class_quotient_type p), extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  cross_rel : log_approximation_properties p l
  flow : derivation_kernel_condition D
  sigma_tendsto_at_top : 1 < ‖α‖
  triangular_map : ∀ j, derivation_on_polynomial_ring D α (v j) (v (j + 1)) (v (j + 2))
  tendsto_cubic_bound_2 : ∀ j, (filtration_decomp j).tovaluation_family_structure.tendsto_cubic_bound (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  valuation_dependence : ∀ j, valuation_algebraic_dependence_2 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  tendsto_cubic_bound_3 : ∀ j q, (spectral_sl2_analytic j q).tovaluation_family_structure.tendsto_cubic_bound (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  alg_dependence_2 : ∀ j q, valuation_algebraic_dependence_2 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def cyclic_shift_option {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (residue_class_quotient_type p)) → (Fin 3 × Option (residue_class_quotient_type p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem cubic_polynomial_nonvanishing_cyclic_valuation_construction {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h_ne_zero_x : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have h_quotient_prop : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul h_ne_zero_x h_quotient_prop, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem transcendental_cubic_nonvanishing {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, cubic_polynomial_nonvanishing_cyclic_valuation_construction α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem root_of_cubic_from_sum_product {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (H_product_rule : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at H_product_rule
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, H_product_rule, sub_self, zero_div]

open Polynomial in
theorem existence_of_cubic_minpoly_candidate {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (H_product_rule : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := root_of_cubic_from_sum_product _ a b c hsum H_product_rule
    simpa [hg] using this
  · intro hs r hr
    apply transcendental_cubic_nonvanishing α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem degree_three_extension {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (H_product_rule : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, bounded_integral_power_and_root⟩ := existence_of_cubic_minpoly_candidate α a b c hsum H_product_rule
  have ha : a ≠ 0 := by rintro rfl; simp at H_product_rule
  have hb : b ≠ 0 := by rintro rfl; simp at H_product_rule
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (bounded_integral_power_and_root hs)
  have exists_orthogonal_nilpotent_element := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination H_product_rule)
    rw [hc']; field_simp
  have supported_by_k : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact supported_by_k
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← exists_orthogonal_nilpotent_element, hd]

theorem algebraic_from_ratio_algebraic {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (H_product_rule : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := existence_of_cubic_minpoly_candidate α a b c hsum H_product_rule
  have ha0 : a ≠ 0 := by rintro rfl; simp at H_product_rule
  have corollary_Q : b ≠ 0 := by rintro rfl; simp at H_product_rule
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ corollary_Q] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination H_product_rule)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem derivation_cyclic_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (H_product_rule : a * b * c = 1) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : D a = a * (c - b)) (fourier_transform_sum_b_identity : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at H_product_rule
  have hb : b ≠ 0 := by rintro rfl; simp at H_product_rule
  have h := congrArg D H_product_rule
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, fourier_transform_sum_b_identity] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem derivation_triple_contradiction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (H_product_rule : a * b * c = 1)
    (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : D a = a * (c - b)) (fourier_transform_sum_b_identity : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : derivation_on_polynomial_ring D α a b c :=
  have h_generic : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := algebraic_from_ratio_algebraic α a b c hsum H_product_rule hs
    exact halg h1 h2 h3
  { sum := hsum, prod := H_product_rule, dX := derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, imaginary_part_det := fourier_transform_sum_b_identity, gen := hgen, free := h_generic,
    deg := degree_three_extension α a b c hsum H_product_rule h_generic hgen }

open Polynomial in
theorem derivation_relation_y_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : elliptic_curve_data_valuation_derivation_framework D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have total_coeff_degree : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at total_coeff_degree
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem cyclic_triple_from_norm_gt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, derivation_on_polynomial_ring D α (mass_construction x y j) (mass_construction x y (j + 1)) (mass_construction x y (j + 2)) := by
  obtain ⟨hx, hy, h_d_eq_eval⟩ := derivation_relation_y_nonzero hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have H_product_rule : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, h_d_eq_eval, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have imaginary_part_det : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have single_derivation := derivation_cyclic_symmetry D _ _ _ H_product_rule dX imaginary_part_det
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have nilpotent_index_existence : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set schwarz_lemma_monotonicity := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have h_y_witness : y ∈ schwarz_lemma_monotonicity := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have morphism_evaluation_at_points : x ^ 2 / y ∈ schwarz_lemma_monotonicity := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ schwarz_lemma_monotonicity := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem h_y_witness morphism_evaluation_at_points
    have kernel_nonzero_3 : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ schwarz_lemma_monotonicity := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff kernel_nonzero_3]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem h_y_witness 2) h_y_witness)
        (sub_mem hx2 (mul_mem (schwarz_lemma_monotonicity.algebraMap_mem α) h_y_witness))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_y_witness
  have vanishing_of_homogeneous_polynomial_at_point : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set weighted_finsupp_sum_def := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ weighted_finsupp_sum_def := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have exponential_inverse_for_level_two : -y / x ∈ weighted_finsupp_sum_def := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ weighted_finsupp_sum_def := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem exponential_inverse_for_level_two hm1
    have kernel_nonzero_3 : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ weighted_finsupp_sum_def := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff kernel_nonzero_3, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 exponential_inverse_for_level_two)
        (sub_mem (pow_mem exponential_inverse_for_level_two 2) (mul_mem (weighted_finsupp_sum_def.algebraMap_mem α) exponential_inverse_for_level_two))
    have h_y_witness : y ∈ weighted_finsupp_sum_def := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem exponential_inverse_for_level_two) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_y_witness
  have pair_set_from_generators : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have exponential_inverse_for_level_two : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem exponential_inverse_for_level_two)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have kernel_nonzero_3 : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have h_y_witness : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff kernel_nonzero_3]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_y_witness
  have t0 : derivation_on_polynomial_ring D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    derivation_triple_contradiction D α _ _ _ hsum H_product_rule dX imaginary_part_det nilpotent_index_existence fun _ h _ => hY h
  have t1 : derivation_on_polynomial_ring D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    derivation_triple_contradiction D α _ _ _ (by linear_combination hsum) (by linear_combination H_product_rule)
      imaginary_part_det single_derivation vanishing_of_homogeneous_polynomial_at_point fun h _ _ => hY h
  have t2 : derivation_on_polynomial_ring D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    derivation_triple_contradiction D α _ _ _ (by linear_combination hsum) (by linear_combination H_product_rule)
      single_derivation dX pair_set_from_generators fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def padic_integer_ring_cyclic_valuation_construction (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem coeff_norm_bounded_by_one {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (padic_integer_ring_cyclic_valuation_construction p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (padic_integer_ring_cyclic_valuation_construction p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem coeff_single_eq_pderiv_const {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem valuation_and_nonvanishing_of_ratio {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : derivation_on_polynomial_ring D α X Y Z) (hα : 1 < ‖α‖) :
    minimal_polynomial_condition_valuation_derivation_framework (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (base_polynomial_cyclic_valuation_construction p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → minimal_polynomial_condition_valuation_derivation_framework (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (shifted_polynomial_cyclic_valuation_construction (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have h_generic := ht.free
  have total_coeff_degree := ht.deg
  rw [hsY] at hgen h_generic total_coeff_degree
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have graded_eigenvector_fixed : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, h_generic, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (padic_integer_ring_cyclic_valuation_construction p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        base_polynomial_cyclic_valuation_construction p := by
      simp [base_polynomial_cyclic_valuation_construction]
    rw [← h]
    exact coeff_norm_bounded_by_one _ m
  · show ‖MvPolynomial.constantCoeff (base_polynomial_cyclic_valuation_construction p)‖ < 1
    simp [base_polynomial_cyclic_valuation_construction]
  · rw [coeff_single_eq_pderiv_const]
    simp [base_polynomial_cyclic_valuation_construction]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, graded_eigenvector_fixed]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [base_polynomial_cyclic_valuation_construction, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [total_coeff_degree]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [base_polynomial_cyclic_valuation_construction, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have h_partition : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have witness_exists_3 : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := h_generic.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (padic_integer_ring_cyclic_valuation_construction p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, witness_exists_3⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = shifted_polynomial_cyclic_valuation_construction (α⁻¹ ^ 3) a := by
        simp [shifted_polynomial_cyclic_valuation_construction]
      rw [← h]
      exact coeff_norm_bounded_by_one _ m
    · have h : MvPolynomial.constantCoeff (shifted_polynomial_cyclic_valuation_construction (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [shifted_polynomial_cyclic_valuation_construction]
      show ‖MvPolynomial.constantCoeff (shifted_polynomial_cyclic_valuation_construction (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) witness_exists_3)).trans_lt hca
    · rw [coeff_single_eq_pderiv_const]
      simp [shifted_polynomial_cyclic_valuation_construction]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ h_partition
      simp only [shifted_polynomial_cyclic_valuation_construction, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * graded_eigenvector_fixed -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, total_coeff_degree]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ h_partition, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero h_partition) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [shifted_polynomial_cyclic_valuation_construction, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.imaginary_part_det, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have ratio_bilinear_derivation_difference : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have bounded_rational_projection_from_linear_map : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -ratio_bilinear_derivation_difference + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at bounded_rational_projection_from_linear_map
      exact hA bounded_rational_projection_from_linear_map.symm
    have morphism_evaluation_at_points : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination bounded_rational_projection_from_linear_map
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [morphism_evaluation_at_points]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at total_coeff_degree
    norm_num at total_coeff_degree

theorem gamma_decomposition_cyclic_valuation_construction (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem neg_val_implies_lt_one_cyclic_valuation_construction {γ : Γ} (hl : log_cubed_bound γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [gamma_decomposition_cyclic_valuation_construction γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (log_cubed_bound γ, -valuation_int_part γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem zero_w_and_nonpos_val_implies_le_one {γ : Γ} (ho : valuation_int_part γ = 0) (hl : log_cubed_bound γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [gamma_decomposition_cyclic_valuation_construction γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (log_cubed_bound γ, -valuation_int_part γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem derivation_norm_preservation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => neg_val_implies_lt_one_cyclic_valuation_construction ?_,
    fun ht => zero_w_and_nonpos_val_implies_le_one (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem derivation_quotient_formula_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : derivation_on_polynomial_ring D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.imaginary_part_det] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem derivation_quotient_valuation_cases {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : derivation_on_polynomial_ring D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3), H.tovaluation_family_structure.tendsto_cubic_bound (Z / algebraMap (PadicAlgCl p) F α) → H.valuation_level_and_approximation) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.tovaluation_family_structure.tendsto_cubic_bound (Z / algebraMap (PadicAlgCl p) F α) → H.valuation_level_and_approximation := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have h_map_ne_zero_2 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := derivation_quotient_formula_cyclic_valuation_construction ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((derivation_norm_preservation H.tovaluation_family_structure a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have h_partition : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := derivation_norm_preservation H.tovaluation_family_structure b ρ
    have det_nonzero : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [det_nonzero, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.iterated_derivation_evaluation b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem exists_padic_norm_between_zero_and_one {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have h_last_bound : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have l_ne_one : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_last_bound (max_lt hA one_pos)
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem valuation_of_algebraic_image {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have iota_algebra_map : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ iota_algebra_map
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) +
        valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ sigma_a_def decomp_partition
    have h_conj_apply : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) sigma_a_def
    have r_sig_le_one : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) sigma_a_def
    have h_sigma_exists : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h_conj_apply
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : good_sequence_properties c 0 σ := ⟨Or.inr rfl, h_sigma_exists, decomp_partition, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact h_conj_apply⟩
      have h1 := hr σ hadm (by simpa using r_sig_le_one)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have pos_diff_sum : 0 < ‖σ‖ := norm_pos_iff.mpr h_sigma_exists
      have log_height_division_bound : c / (c / σ) = σ := by field_simp
      have hadm : good_sequence_properties c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc h_sigma_exists, ?_, ?_⟩
        · rw [norm_div, div_lt_one pos_diff_sum]; exact h_conj_apply
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ pos_diff_sum]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [log_height_division_bound] using r_sig_le_one)
      rw [H.norm] at h1
      simpa [log_height_division_bound] using h1
  obtain ⟨σ1, witness_exists_3, h1b⟩ := exists_padic_norm_between_zero_and_one (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, h_abs_bound_2, h2b⟩ := exists_padic_norm_between_zero_and_one (p := p) ‖σ1‖ h1b
  have product_le_c_m_sq_both_le_m := key σ1 witness_exists_3 h1b
  have product_le_c_m_sq_one_le_cm := key σ2 (lt_trans witness_exists_3 h_abs_bound_2) h2b
  have pow_pow_pos : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) witness_exists_3
  have nonvanishing_log_representation : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log pow_pow_pos h_abs_bound_2
  have ho : (valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at product_le_c_m_sq_both_le_m
  linarith

theorem proj_formula (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, zero_int_component_hom, log_cubed_bound, WithZero.unzero_coe]

theorem proj_is_zero (γ : Γ) : valuation_int_part (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [valuation_int_part]
  · rw [proj_formula γ h]
    simp [valuation_int_part, WithZero.unzero_coe]

theorem valuation_construction_main {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) :
    base_valuation w (p : F) < 1 ∧ (∀ g, valuation_int_part (base_valuation w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, base_valuation w g = base_valuation w (algebraMap (PadicAlgCl p) F c)) ∧
    approximation_sequence p (base_valuation w) ((spectral_sl2_analytic (one_2 p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), valuation_int_part (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have wronskian_valuation_bounds_2 := h.valuation_extension (one_2 p)
  have hw0 : ∀ g, base_valuation w g = proj (w (some (some (one_2 p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → valuation_int_part (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      log_cubed_bound (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact valuation_of_algebraic_image _ _ _ h.analytic_extension_with_derivative_constraints.1 t ht
    · exact valuation_of_algebraic_image _ _ _ h.valuation_ext_cond.1 t ht
    · exact valuation_of_algebraic_image _ _ _ (h.valuation_extension q).1 t ht
  have h_c_prime : ∀ g g', g ≠ 0 → g' ≠ 0 → log_cubed_bound (w (some (some (one_2 p))) g) =
      log_cubed_bound (w (some (some (one_2 p))) g') →
      base_valuation w g = base_valuation w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, proj_formula _ ((Valuation.ne_zero_iff _).mpr hg),
      proj_formula _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => proj_is_zero _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have uniformizer_prop : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (one_2 p))) _ hp0).2
    have kernel_nonzero_3 : w (some (some (one_2 p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [uniformizer_prop, hw0, proj_formula _ kernel_nonzero_3,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, height_eq_one_when_in_ring, height_of_pair_u_one⟩ := wronskian_valuation_bounds_2.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have height_of_finite_family_nonneg : t = 0 := height_of_pair_u_one.mpr hg
      simp [hg, height_of_finite_family_nonneg]
    · have height_of_finite_family_nonneg : t ≠ 0 := fun h0 => hg (height_of_pair_u_one.mp h0)
      apply h_c_prime _ _ hg ((map_ne_zero _).mpr height_of_finite_family_nonneg)
      rw [height_eq_one_when_in_ring, (hconst (some (some (one_2 p))) t height_of_finite_family_nonneg).2]
  · have hA := wronskian_valuation_bounds_2.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (one_2 p))) _)
          ≤ proj (w (some (some (one_2 p))) (p : F) *
            max (w (some (some (one_2 p))) g) (w (some (some (one_2 p))) g')) :=
            proj_monotone (hA.add g g')
        _ = _ := by rw [map_mul, proj_monotone.map_max]
    · simp only [hw0]
      calc proj (w (some (some (one_2 p))) _)
          ≤ proj (w (some (some (one_2 p))) (p : F) *
            (w (some (some (one_2 p))) g * w (some (some (one_2 p))) g')) :=
            proj_monotone (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (one_2 p))) _)
          ≤ proj (w (some (some (one_2 p))) (p : F) * w (some (some (one_2 p))) (p : F)) :=
            proj_monotone hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, valuation_int_part]
    · exact (hconst d t ht).1


theorem nonzero_decomposition_exists (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem of_multiplicative_cyclic_valuation_construction_2 (r : ℝ) (k : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [log_cubed_bound]

theorem of_multiplicative_cyclic_valuation_construction_3 (r : ℝ) (k : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [valuation_int_part]

theorem mul_cyclic_valuation_construction_2 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : log_cubed_bound (γ * δ) = log_cubed_bound γ + log_cubed_bound δ := by
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  obtain ⟨r', k', rfl⟩ := nonzero_decomposition_exists δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, of_multiplicative_cyclic_valuation_construction_2]

theorem mul_cyclic_valuation_construction_3 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  obtain ⟨r', k', rfl⟩ := nonzero_decomposition_exists δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, of_multiplicative_cyclic_valuation_construction_3]
  ring

theorem inv_cyclic_valuation_construction (γ : Γ) : log_cubed_bound γ⁻¹ = -log_cubed_bound γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [log_cubed_bound]
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, of_multiplicative_cyclic_valuation_construction_2]

theorem valuation_log_pow_cyclic_valuation_construction (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : log_cubed_bound (γ ^ n) = n * log_cubed_bound γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact of_multiplicative_cyclic_valuation_construction_2 0 0
  | succ n ih =>
    rw [pow_succ, mul_cyclic_valuation_construction_2 _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem valuation_order_preserving_cyclic_valuation_construction (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : valuation_int_part γ = 0) (h2 : valuation_int_part δ = 0) :
    γ < δ ↔ log_cubed_bound γ < log_cubed_bound δ := by
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  obtain ⟨r', k', rfl⟩ := nonzero_decomposition_exists δ hδ
  rw [of_multiplicative_cyclic_valuation_construction_3] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [of_multiplicative_cyclic_valuation_construction_2, of_multiplicative_cyclic_valuation_construction_2, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem valuation_injective_zero_residue (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : valuation_int_part γ = 0) (h2 : valuation_int_part δ = 0)
    (h : log_cubed_bound γ = log_cubed_bound δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  obtain ⟨r', k', rfl⟩ := nonzero_decomposition_exists δ hδ
  rw [of_multiplicative_cyclic_valuation_construction_3] at h1 h2
  rw [of_multiplicative_cyclic_valuation_construction_2, of_multiplicative_cyclic_valuation_construction_2] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem valuation_log_proj_eq (γ : Γ) : log_cubed_bound (proj γ) = log_cubed_bound γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [log_cubed_bound]
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  simp [proj, zero_int_component_hom, log_cubed_bound]

theorem valuation_residue_proj_zero (γ : Γ) : valuation_int_part (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [valuation_int_part]
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  simp [proj, zero_int_component_hom, valuation_int_part]

theorem valuation_log_one_zero : log_cubed_bound (1 : Γ) = 0 := of_multiplicative_cyclic_valuation_construction_2 0 0

theorem valuation_residue_one_zero : valuation_int_part (1 : Γ) = 0 := by
  exact of_multiplicative_cyclic_valuation_construction_3 0 0

theorem valuation_lt_one_criterion (γ : Γ) (hγ : γ ≠ 0) (h : log_cubed_bound γ < 0 ∨ (log_cubed_bound γ = 0 ∧ 0 < valuation_int_part γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := nonzero_decomposition_exists γ hγ
  rw [of_multiplicative_cyclic_valuation_construction_2, of_multiplicative_cyclic_valuation_construction_3] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem asymptotic_linear_coefficient_identification (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem germ_valuation_asymptotic_expansion_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : extended_valuation_family l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, good_sequence_properties c 0 (ρ n))
    (multi_index_state_construction : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, log_cubed_bound (H.v 0 (ρ n) g) = log_cubed_bound (w g) + valuation_int_part (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := multi_index_state_construction n
    have kernel_nonzero_3 : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm kernel_nonzero_3))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), multi_index_state_construction n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, multi_index_state_construction n]

theorem valuation_max_property_zero_residue {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : log_cubed_bound (v y) ≠ log_cubed_bound (v u)) :
    log_cubed_bound (v (y - u)) = max (log_cubed_bound (v y)) (log_cubed_bound (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (valuation_order_preserving_cyclic_valuation_construction _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (valuation_order_preserving_cyclic_valuation_construction _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem valuation_shift_log_max {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, valuation_int_part (v n g) = 0)
    (hk : ∀ n t, log_cubed_bound (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (from_membership : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, log_cubed_bound (v n y) = k * (L / (n + 1)))
    (kernel_nonzero_3 : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, log_cubed_bound (v n g) = log_cubed_bound (w g) + valuation_int_part (w g) * (L / (n + 1))) :
    ∀ t, log_cubed_bound (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (kernel_nonzero_3 t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using kernel_nonzero_3 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact asymptotic_linear_coefficient_identification _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      log_cubed_bound (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [valuation_max_property_zero_residue (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have h_t_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff h_t_pos).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine asymptotic_linear_coefficient_identification (log_cubed_bound (w (y - algebraMap (PadicAlgCl p) F t))) (valuation_int_part (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hm_root : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases from_membership with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt h_t_pos)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases from_membership with rfl | rfl
    · refine asymptotic_linear_coefficient_identification (log_cubed_bound (w (y - algebraMap (PadicAlgCl p) F t))) (valuation_int_part (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine asymptotic_linear_coefficient_identification (log_cubed_bound (w (y - algebraMap (PadicAlgCl p) F t))) (valuation_int_part (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff h_t_pos.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine asymptotic_linear_coefficient_identification (log_cubed_bound (w (y - algebraMap (PadicAlgCl p) F t))) (valuation_int_part (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hm_root : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases from_membership with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem valuation_limit_below_one {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, valuation_int_part (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, log_cubed_bound (v n g) = log_cubed_bound (w g) + valuation_int_part (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, log_cubed_bound (w g) + valuation_int_part (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (valuation_order_preserving_cyclic_valuation_construction _ _ h0 one_ne_zero (hr n g) valuation_residue_one_zero).mp (hlt n)
    rwa [valuation_log_one_zero] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply valuation_lt_one_criterion _ hw
  rcases lt_trichotomy (log_cubed_bound (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < valuation_int_part (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(valuation_int_part (w g) : ℝ) * L| / log_cubed_bound (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have h_power_ineq_3 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(valuation_int_part (w g) : ℝ) * L| < log_cubed_bound (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(valuation_int_part (w g) : ℝ) * L| ≤ (valuation_int_part (w g) : ℝ) * L := neg_abs_le _
    have h4 : (valuation_int_part (w g) : ℝ) * (L / (n + 1)) = (valuation_int_part (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (valuation_int_part (w g) : ℝ) * L / (n + 1) * (n + 1) = (valuation_int_part (w g) : ℝ) * L := by field_simp
    nlinarith

theorem valuation_fixed_point_identity {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (h_cc_nonzero : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have v_sub_eta_le : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have cons_le_sum_pairs : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr h_cc_nonzero
  have aeval_homogeneous_scaling_span_integrality_transcendence : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl v_sub_eta_le
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr cons_le_sum_pairs)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v aeval_homogeneous_scaling_span_integrality_transcendence]

theorem derivation_valuation_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (ρ : PadicAlgCl p) (h : good_sequence_properties c 0 ρ) : log_cubed_bound (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.iterated_derivation_evaluation 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem valuation_s_zeta_properties {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hk : ∀ t, log_cubed_bound (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (h_z_pow_eq : log_cubed_bound (v zp) = Real.log ‖ρ‖) (rho_cont_diff : ‖ρ‖ < 1)
    (h_delta_bound_4 : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (h_cc_nonzero : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    log_cubed_bound (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_delta_bound_4
  have h_apply_2 : Real.log ‖ρ‖ < 0 := Real.log_neg rho_pos rho_cont_diff
  have zp_ne_zero : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at h_z_pow_eq
    have : log_cubed_bound (0 : Γ) = 0 := by simp [log_cubed_bound]
    linarith
  have h_val_bound_11 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr zp_ne_zero
  have h_val_lt_one_2 : v zp < 1 := (valuation_order_preserving_cyclic_valuation_construction _ _ h_val_bound_11 one_ne_zero (hr _)
      valuation_residue_one_zero).mpr
    (by rw [h_z_pow_eq, valuation_log_one_zero]; exact h_apply_2)
  have h_v_one_add : v (1 + zp) = 1 := v.map_one_add_of_lt h_val_lt_one_2
  have v_eta_prime : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have bounded_integral_power_and_root := valuation_fixed_point_identity v η' _ hη h_cc_nonzero heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have valuation_eq_one : log_cubed_bound (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [bounded_integral_power_and_root, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, h_v_one_add, one_pow, mul_one,
      div_eq_mul_inv, mul_cyclic_valuation_construction_2 _ _ hvc (inv_ne_zero h_val_bound_11), inv_cyclic_valuation_construction, hk,
          h_z_pow_eq]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, h_v_one_add, v_eta_prime, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have h_val_ne_zero_7 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr h_cc_nonzero
  have hsum := congrArg log_cubed_bound hs'
  rw [mul_cyclic_valuation_construction_2 _ _ hvs h_val_ne_zero_7, valuation_log_one_zero, valuation_eq_one] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, h_v_one_add, v_eta_prime, mul_one, mul_one] at this
  rw [this]; exact h_val_lt_one_2

theorem valuation_agrees_on_algebra_map_cyclic_valuation_construction_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, log_cubed_bound (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, log_cubed_bound (v n g) = log_cubed_bound (w g) + valuation_int_part (w g) * (L / (n + 1))) :
    ∀ t, log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [log_cubed_bound]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact asymptotic_linear_coefficient_identification (log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)))
    (valuation_int_part (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem valuation_of_eta_equals_log_norm_c {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, log_cubed_bound (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (kernel_nonzero_3 : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (h_cc_nonzero : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    log_cubed_bound (w η) = Real.log ‖c‖ := by
  have bounded_integral_power_and_root := valuation_fixed_point_identity w η _ hη h_cc_nonzero heq
  have hs0 : s ≠ 0 := by simpa using kernel_nonzero_3 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have one_plus_s_ne_zero : 1 + s ≠ 0 := by rw [h1s]; exact kernel_nonzero_3 _
  have hls : log_cubed_bound (w s) = 0 := by simpa using hS 0
  have log_cubed_at_one_plus_s : log_cubed_bound (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have h_val_ne_zero_4 : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr one_plus_s_ne_zero
  rw [bounded_integral_power_and_root, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    mul_cyclic_valuation_construction_2 _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ h_val_ne_zero_4),
    mul_cyclic_valuation_construction_2 _ _ hvc (inv_ne_zero hws), inv_cyclic_valuation_construction,
    valuation_log_pow_cyclic_valuation_construction _ h_val_ne_zero_4, hC, hls, log_cubed_at_one_plus_s]
  ring

theorem max_one_norm_t_minus_unit {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem field_identity_sum_decomposition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem field_identity_sum_decomposition_alt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem log_valuation_of_one_is_zero : log_cubed_bound (1 : Γ) = 0 :=
  show log_cubed_bound ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    of_multiplicative_cyclic_valuation_construction_2 0 0

theorem of_one_is_zero_cyclic_valuation_construction : valuation_int_part (1 : Γ) = 0 := by
  have h := of_multiplicative_cyclic_valuation_construction_3 0 0
  rw [neg_zero] at h
  exact h

theorem nonpositive_log_valuation_implies_le_one {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, valuation_int_part (ω g) = 0) (x : F) (h : log_cubed_bound (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (valuation_order_preserving_cyclic_valuation_construction 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    of_one_is_zero_cyclic_valuation_construction (hr x)).mp hc
  rw [log_valuation_of_one_is_zero] at h'
  linarith

theorem negative_log_valuation_implies_lt_one {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, valuation_int_part (ω g) = 0) (x : F) (h : log_cubed_bound (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (valuation_order_preserving_cyclic_valuation_construction (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    of_one_is_zero_cyclic_valuation_construction).mpr (by rw [log_valuation_of_one_is_zero]; exact h)

theorem valuations_agree_from_log_equality {F : Type} [Field F] (omega_embed_inl_zero omega_embed_inr_inl_one : Valuation F Γ)
    (hr1 : ∀ g, valuation_int_part (omega_embed_inl_zero g) = 0) (norm_inv_two_real_le_one : ∀ g, valuation_int_part (omega_embed_inr_inl_one g) = 0) (x : F)
    (h : log_cubed_bound (omega_embed_inl_zero x) = log_cubed_bound (omega_embed_inr_inl_one x)) : omega_embed_inl_zero x = omega_embed_inr_inl_one x := by
  by_cases hx : x = 0
  · simp [hx]
  exact valuation_injective_zero_residue _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (norm_inv_two_real_le_one x) h

theorem valuations_agree_on_aeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (omega_embed_inl_zero omega_embed_inr_inl_one : Valuation F Γ)
    (hk : ∀ t, omega_embed_inl_zero (algebraMap (PadicAlgCl p) F t) = omega_embed_inr_inl_one (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, omega_embed_inl_zero (s - algebraMap (PadicAlgCl p) F t) = omega_embed_inr_inl_one (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : omega_embed_inl_zero (Polynomial.aeval s P) = omega_embed_inr_inl_one (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem valuations_agree_on_adjoin {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (omega_embed_inl_zero omega_embed_inr_inl_one : Valuation F Γ)
    (hk : ∀ t, omega_embed_inl_zero (algebraMap (PadicAlgCl p) F t) = omega_embed_inr_inl_one (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, omega_embed_inl_zero (s - algebraMap (PadicAlgCl p) F t) = omega_embed_inr_inl_one (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : omega_embed_inl_zero g = omega_embed_inr_inl_one g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, valuations_agree_on_aeval s omega_embed_inl_zero omega_embed_inr_inl_one hk hs r,
    valuations_agree_on_aeval s omega_embed_inl_zero omega_embed_inr_inl_one hk hs q]

def iterate_a_plus_two_sq_minus_cube {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * iterate_a_plus_two_sq_minus_cube a n ^ 2 - iterate_a_plus_two_sq_minus_cube a n ^ 3

theorem iterate_stays_in_subfield {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : iterate_a_plus_two_sq_minus_cube a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem power_le_self_for_le_one (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem difference_of_powers_bound {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem valuation_prod_power_diff_le_delta {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (difference_of_powers_bound ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem valuation_mv_poly_aeval_diff_le_delta {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (valuation_prod_power_diff_le_delta ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem aeval_mem_intermediate_field_cyclic_valuation_construction {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem approx_sequence_valuation_bound {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (bounded_integral_power_and_root : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (iterate_a_plus_two_sq_minus_cube a n) ≤ ω η ∧ ω (η - iterate_a_plus_two_sq_minus_cube a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact power_le_self_for_le_one _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (power_le_self_for_le_one _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -bounded_integral_power_and_root
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [iterate_a_plus_two_sq_minus_cube, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := iterate_a_plus_two_sq_minus_cube a n with he
    have is_match_at : iterate_a_plus_two_sq_minus_cube a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [is_match_at]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination bounded_integral_power_and_root
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have h_eta_cont_diff : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have hsq_sum : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (power_le_self_for_le_one _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (hsq_sum η le_rfl) h_eta_cont_diff) (hsq_sum e ih1)

theorem valuation_power_tendsto_zero {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, valuation_int_part (ω g) = 0) (x z : F) (hx : log_cubed_bound (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have z_decomposition : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr z_decomposition
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (log_cubed_bound (ω z) / log_cubed_bound (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, valuation_order_preserving_cyclic_valuation_construction _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    z_decomposition (hr _) (hr _), ω.map_pow, valuation_log_pow_cyclic_valuation_construction _ hxz]
  have h_n_inl : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : log_cubed_bound (ω z) / log_cubed_bound (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem transcendental_element_valuation_properties {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (h_generic : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, valuation_int_part (ω g) = 0) (hk : ∀ t, log_cubed_bound (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, log_cubed_bound (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : log_cubed_bound (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h_generic (isAlgebraic_zero)
  have log_height_upper_bound_height_bounds_and_monotonicity : log_cubed_bound (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := valuation_injective_zero_residue _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) of_one_is_zero_cyclic_valuation_construction (by rw [log_height_upper_bound_height_bounds_and_monotonicity, log_valuation_of_one_is_zero])
  have from_membership : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    nonpositive_log_valuation_implies_le_one ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, from_membership, ?_, (negative_log_valuation_implies_lt_one ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact from_membership c hc.le

theorem approximation_error_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (h_generic : Transcendental (PadicAlgCl p) s)
    (bounded_integral_power_and_root : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, valuation_int_part (ω g) = 0) (hk : ∀ t, log_cubed_bound (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, log_cubed_bound (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : log_cubed_bound (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        iterate_a_plus_two_sq_minus_cube (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, from_membership, hcs, hη⟩ := transcendental_element_valuation_properties hc h_generic ω hr hk hs he
  obtain ⟨h_g_le_g_prime, h_approx_bound_11⟩ := approx_sequence_valuation_bound ω _ η bounded_integral_power_and_root hη N
  apply valuation_mv_poly_aeval_diff_le_delta ω from_membership M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using h_g_le_g_prime.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using h_approx_bound_11

theorem valuation_uniqueness_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (h_generic : Transcendental (PadicAlgCl p) s)
    (bounded_integral_power_and_root : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (hypothesis_x : valuation_algebraic_dependence_2 s c η) (omega_embed_inl_zero omega_embed_inr_inl_one : Valuation F Γ)
    (hr1 : ∀ g, valuation_int_part (omega_embed_inl_zero g) = 0) (from_membership : ∀ t, log_cubed_bound (omega_embed_inl_zero (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, log_cubed_bound (omega_embed_inl_zero (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : log_cubed_bound (omega_embed_inl_zero η) < 0)
    (norm_inv_two_real_le_one : ∀ g, valuation_int_part (omega_embed_inr_inl_one g) = 0) (transfer_prop_a : ∀ t, log_cubed_bound (omega_embed_inr_inl_one (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (pfaffian_as_determinant_of_submatrix : ∀ t, log_cubed_bound (omega_embed_inr_inl_one (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (e2_intertwining : log_cubed_bound (omega_embed_inr_inl_one η) < 0) :
    ∀ g, omega_embed_inl_zero g = omega_embed_inr_inl_one g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, omega_embed_inl_zero (algebraMap (PadicAlgCl p) F t) = omega_embed_inr_inl_one (algebraMap (PadicAlgCl p) F t) :=
    fun t => valuations_agree_from_log_equality omega_embed_inl_zero omega_embed_inr_inl_one hr1 norm_inv_two_real_le_one _ (by rw [from_membership, transfer_prop_a])
  have hs : ∀ t, omega_embed_inl_zero (s - algebraMap (PadicAlgCl p) F t) = omega_embed_inr_inl_one (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => valuations_agree_from_log_equality omega_embed_inl_zero omega_embed_inr_inl_one hr1 norm_inv_two_real_le_one _ (by rw [hs1, pfaffian_as_determinant_of_submatrix])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := hypothesis_x g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => h_generic ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => h_generic ⟨Q, hQ, h⟩
  have kernel_nonzero_3 : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact kernel_nonzero_3 hAB
  have hb_ne_zero : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact kernel_nonzero_3 hAB
  have h_estimate : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have h_s_exists : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have h_c_div_s_in_adjoin : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) h_s_exists
  have h_pair_3 : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem h_c_div_s_in_adjoin (pow_mem (add_mem (one_mem _) h_s_exists) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → omega_embed_inl_zero (MvPolynomial.aeval x M) = omega_embed_inr_inl_one (MvPolynomial.aeval x M) := by
    intro M hM h_eval_eq_zero
    obtain ⟨height_bound_implications, hN1⟩ := valuation_power_tendsto_zero omega_embed_inl_zero hr1 η _ he1 h_eval_eq_zero
    obtain ⟨N2, hN2⟩ := valuation_power_tendsto_zero omega_embed_inr_inl_one norm_inv_two_real_le_one η _ e2_intertwining h_eval_eq_zero
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      iterate_a_plus_two_sq_minus_cube (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max height_bound_implications N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply aeval_mem_intermediate_field_cyclic_valuation_construction
      intro i
      fin_cases i
      · simpa [hy] using h_s_exists
      · simpa [hy] using h_c_div_s_in_adjoin
      · simpa [hy] using iterate_stays_in_subfield _ _ h_pair_3 (max height_bound_implications N2)
    have c1 := approximation_error_valuation_bound hc h_generic bounded_integral_power_and_root omega_embed_inl_zero hr1 from_membership hs1 he1 M hM (max height_bound_implications N2)
    have c2 := approximation_error_valuation_bound hc h_generic bounded_integral_power_and_root omega_embed_inr_inl_one norm_inv_two_real_le_one transfer_prop_a pfaffian_as_determinant_of_submatrix e2_intertwining M hM (max height_bound_implications N2)
    have e1 : omega_embed_inl_zero (MvPolynomial.aeval y M) = omega_embed_inl_zero (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact omega_embed_inl_zero.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : omega_embed_inr_inl_one (MvPolynomial.aeval y M) = omega_embed_inr_inl_one (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact omega_embed_inr_inl_one.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact valuations_agree_on_adjoin s omega_embed_inl_zero omega_embed_inr_inl_one hk hs _ hyS
  rw [h_estimate, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB hb_ne_zero, valuations_agree_on_aeval s omega_embed_inl_zero omega_embed_inr_inl_one hk hs P,
    valuations_agree_on_aeval s omega_embed_inl_zero omega_embed_inr_inl_one hk hs Q]

theorem valuation_log_scale_consistency {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) :
    ∀ d g, log_cubed_bound (w d g) = log_cubed_bound (base_valuation w g) := by
  intro d g
  have hB := valuation_and_nonvanishing_of_ratio h.triangular_map h.sigma_tendsto_at_top
  have d_pow_d_pos := valuation_and_nonvanishing_of_ratio h.derivation_on_poly_ring h.sigma_tendsto_at_top
  have hα0 : α ≠ 0 := by rintro rfl; have := h.sigma_tendsto_at_top; rw [norm_zero] at this; linarith
  have h_log_height_nonneg_3 : X ≠ 0 := by intro h0; have := h.triangular_map.prod; rw [h0] at this; simp at this
  have log_height_nonneg_2 : Y ≠ 0 := by intro h0; have := h.triangular_map.prod; rw [h0] at this; simp at this
  have h_z_nonneg : Z ≠ 0 := by intro h0; have := h.triangular_map.prod; rw [h0] at this; simp at this
  have h_map_ne_zero_2 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.sigma_tendsto_at_top
  have h_exp_pos : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg h_exp_pos he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have h_pi_pow_ne_zero : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have pi_ne_zero_2 : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have h_level_bound : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [h_pi_pow_ne_zero n]; exact he1)
  have h_valuation_eq_4 : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← h_pi_pow_ne_zero n]; exact pow_le_of_le_one (norm_nonneg _) (h_level_bound n).le (Nat.succ_ne_zero n)
  have log_norm_eq_x : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (h_pi_pow_ne_zero n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ h_exp_pos he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have good_seq_inv_cube : ∀ n, good_sequence_properties (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, pi_ne_zero_2 n, h_level_bound n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (h_valuation_eq_4 n)⟩
  have good_seq_properties : ∀ n, good_sequence_properties (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, pi_ne_zero_2 n, h_level_bound n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (pi_ne_zero_2 n)⟩
  have good_seq_prop : ∀ n, good_sequence_properties (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (pi_ne_zero_2 n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (pi_ne_zero_2 n))]; exact lt_of_lt_of_le hc3 (h_valuation_eq_4 n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (pi_ne_zero_2 n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [h_level_bound n]
  have bound_q_P := germ_valuation_asymptotic_expansion_cyclic_valuation_construction filtration_decomp true (w none) h.analytic_extension_with_derivative_constraints.1 π _ hL good_seq_inv_cube
    (fun n => by simpa using log_norm_eq_x n)
  have diff_times_count := fun q => germ_valuation_asymptotic_expansion_cyclic_valuation_construction (spectral_sl2_analytic q) true (w (some (some q))) (h.valuation_extension q).1 π _ hL
    good_seq_properties (fun n => by simpa using log_norm_eq_x n)
  have seq_E2_toM := germ_valuation_asymptotic_expansion_cyclic_valuation_construction zp_filtration false (w (some none)) h.valuation_ext_cond.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL good_seq_prop (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact log_norm_eq_x n)
  have h_generic := hB.1.free
  have kernel_nonzero_3 : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply h_generic; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have h_cc_nonzero : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_z_nonneg h_map_ne_zero_2
  have bounded_integral_power_and_root : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [base_polynomial_cyclic_valuation_construction, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, log_cubed_bound (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, log_cubed_bound (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨valuation_agrees_on_algebra_map_cyclic_valuation_construction_2 (fun n => filtration_decomp.v 0 (π n)) _ _ hL (fun n t => filtration_decomp.norm 0 (π n)
        t) bound_q_P,
        valuation_shift_log_max (fun n => filtration_decomp.v 0 (π n)) _ _ hL (fun n g => filtration_decomp.real 0 (π n) g)
          (fun n t => filtration_decomp.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (derivation_valuation_log_norm filtration_decomp.tovaluation_family_structure (π n) (good_seq_inv_cube n)).trans
                         (log_norm_eq_x n))
          kernel_nonzero_3 bound_q_P, ?_⟩
      obtain ⟨N, hN⟩ := bound_q_P _ h_cc_nonzero
      exact valuation_limit_below_one (fun n => filtration_decomp.v 0 (π n)) _ _ hL (fun n g => filtration_decomp.real 0 (π n) g) _
        h_cc_nonzero N hN (fun n => h.tendsto_cubic_bound_2.small 0 (π n) (good_seq_inv_cube n))
    · have log_height_bound_3 := d_pow_d_pos.1.root
      simp only [base_polynomial_cyclic_valuation_construction, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at log_height_bound_3
      rw [← h.decomposition_identity_norm_automorphism_bounds, ← map_pow] at log_height_bound_3
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero log_height_nonneg_2 h_map_ne_zero_2
      have hsum := h.triangular_map.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.decomposition_identity_norm_automorphism_bounds]; exact field_identity_sum_decomposition X Y Z α h_log_height_nonneg_3 log_height_nonneg_2 h_map_ne_zero_2 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.decomposition_identity_norm_automorphism_bounds]; exact field_identity_sum_decomposition_alt X Y Z α h_log_height_nonneg_3 h_map_ne_zero_2 hsum
      have opaque_X_property_from_group_data := fun n : ℕ => valuation_s_zeta_properties (zp_filtration.v 0 (α⁻¹ ^ 3 / π n)) (zp_filtration.real 0 _)
        (zp_filtration.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (derivation_valuation_log_norm zp_filtration.tovaluation_family_structure _ (good_seq_prop n)) (good_seq_prop n).2.2.1 (good_seq_prop n).2.1 hc0
        (h.cubic_bound_2.small 0 _ (good_seq_prop n)) hY' log_height_bound_3 hs hζ
      have hy : ∀ n : ℕ, log_cubed_bound (zp_filtration.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(opaque_X_property_from_group_data n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (pi_ne_zero_2
            n)),
          log_norm_eq_x]
        ring
      refine ⟨valuation_agrees_on_algebra_map_cyclic_valuation_construction_2 (fun n => zp_filtration.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => zp_filtration.norm 0 _ t) seq_E2_toM,
        valuation_shift_log_max (fun n => zp_filtration.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => zp_filtration.real 0 _
            g)
          (fun n t => zp_filtration.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy kernel_nonzero_3 seq_E2_toM, ?_⟩
      obtain ⟨N, hN⟩ := seq_E2_toM _ h_cc_nonzero
      exact valuation_limit_below_one (fun n => zp_filtration.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => zp_filtration.real
          0 _ g) _
        h_cc_nonzero N hN (fun n => (opaque_X_property_from_group_data n).2)
    · have hy : ∀ n : ℕ, log_cubed_bound ((spectral_sl2_analytic q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (derivation_valuation_log_norm (spectral_sl2_analytic q).tovaluation_family_structure (π n) (good_seq_properties n)).trans (log_norm_eq_x n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact kernel_nonzero_3 _
      have hS := valuation_shift_log_max (fun n => (spectral_sl2_analytic q).v 0 (π n)) _ _ hL
        (fun n g => (spectral_sl2_analytic q).real 0 (π n) g) (fun n t => (spectral_sl2_analytic q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (diff_times_count q)
      refine ⟨valuation_agrees_on_algebra_map_cyclic_valuation_construction_2 (fun n => (spectral_sl2_analytic q).v 0 (π n)) _ _ hL (fun n t => (spectral_sl2_analytic q).norm 0 (π
          n) t)
        (diff_times_count q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, max_one_norm_t_minus_unit _ _ (representative_norm_one q)]
      · obtain ⟨N, hN⟩ := diff_times_count q _ h_cc_nonzero
        exact valuation_limit_below_one (fun n => (spectral_sl2_analytic q).v 0 (π n)) _ _ hL (fun n g => (spectral_sl2_analytic q).real 0 (π
            n) g) _
          h_cc_nonzero N hN (fun n => (h.tendsto_cubic_bound_3 q).small 0 (π n) (good_seq_properties n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, valuation_int_part ((w d).map proj proj_monotone g) = 0) ∧
      (∀ t, log_cubed_bound ((w d).map proj proj_monotone (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, log_cubed_bound ((w d).map proj proj_monotone (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      log_cubed_bound ((w d).map proj proj_monotone (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact valuation_residue_proj_zero _,
      fun t => by rw [Valuation.map_apply, valuation_log_proj_eq]; exact hC t,
      fun t => by rw [Valuation.map_apply, valuation_log_proj_eq]; exact hS t, ?_⟩
    rw [Valuation.map_apply, valuation_log_proj_eq,
      valuation_of_eta_equals_log_norm_c (w d) _ _ _ hc0 hC hS kernel_nonzero_3 hE h_cc_nonzero bounded_integral_power_and_root]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := nice d
  obtain ⟨g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := nice (some (some (one_2 p)))
  have e := congrArg log_cubed_bound (valuation_uniqueness_cyclic_valuation_construction hc h_generic bounded_integral_power_and_root h.valuation_dependence _ _ a1 a2 a3 a_le_t_minus_invR_times_J_with_Q g23_has_valuation_one product_le_exponential card_le_two_pow_threshold complex_expression_le_bound g)
  rw [Valuation.map_apply, Valuation.map_apply, valuation_log_proj_eq, valuation_log_proj_eq] at e
  rw [show base_valuation w g = proj (w (some (some (one_2 p))) g) from rfl, valuation_log_proj_eq]
  exact e

def embed_real_into_valuation_group (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem embed_real_log_eq_id (r : ℝ) : log_cubed_bound (embed_real_into_valuation_group r) = r := by
  simp [log_cubed_bound, embed_real_into_valuation_group]

theorem embed_real_ne_zero_cyclic_valuation_construction (r : ℝ) : embed_real_into_valuation_group r ≠ 0 := WithZero.coe_ne_zero

theorem value_group_divisible_element_is_embedded_real {a : Γ} (ha : a ≠ 0) (h : valuation_int_part a = 0) :
    a = embed_real_into_valuation_group (log_cubed_bound a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [valuation_int_part, log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold embed_real_into_valuation_group
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem embed_real_le_iff {r s : ℝ} : embed_real_into_valuation_group r ≤ embed_real_into_valuation_group s ↔ r ≤ s := by
  unfold embed_real_into_valuation_group
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem embed_real_lt_iff {r s : ℝ} : embed_real_into_valuation_group r < embed_real_into_valuation_group s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, embed_real_le_iff]

theorem embed_real_zero_eq_one : embed_real_into_valuation_group 0 = 1 := rfl

theorem proj_eq_exp_of_log {a : Γ} (ha : a ≠ 0) : proj a = embed_real_into_valuation_group (log_cubed_bound a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, zero_int_component_hom, log_cubed_bound, embed_real_into_valuation_group]

theorem log_proj_eq_log (a : Γ) : log_cubed_bound (proj a) = log_cubed_bound a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [proj_eq_exp_of_log ha, embed_real_log_eq_id]

theorem arch_component_proj_zero (a : Γ) : valuation_int_part (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [valuation_int_part]
  · rw [proj_eq_exp_of_log ha]; simp [valuation_int_part, embed_real_into_valuation_group]

theorem exists_small_padic_norm (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)]; exact_mod_cast quadratic_form_real_part_nonnegativity)
  have rho_pow_pos : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, rho_pow_pos]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow quadratic_form_real_part_nonnegativity] at rho_pow_pos
    exact hpn rho_pow_pos.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem infinitesimal_valuation_bound {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    good_sequence_properties (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem valuation_of_algebraMap_eq_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (specialized_chart_implication : ∀ g, valuation_int_part (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, log_cubed_bound (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = embed_real_into_valuation_group (Real.log ‖t‖) := by
  rw [← hlg t]
  exact value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (specialized_chart_implication _)

theorem valuation_monotone_in_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (specialized_chart_implication : ∀ g, valuation_int_part (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, log_cubed_bound (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [valuation_of_algebraMap_eq_log_norm specialized_chart_implication hlg hs, valuation_of_algebraMap_eq_log_norm specialized_chart_implication hlg ht, embed_real_le_iff]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem germ_valuation_upper_bound_cyclic_valuation_construction_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : extended_valuation_family l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, good_sequence_properties (0 : PadicAlgCl p) 0 ρ → log_cubed_bound (H.v 0 ρ g) ≤ B) : log_cubed_bound (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (valuation_int_part (W g) : ℝ)
  set ε : ℝ := (log_cubed_bound (W g) - B) / (|k| + 1) with h_epsilon_def
  have from_membership : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) from_membership
  obtain ⟨ρ, h_delta_bound_4, rho_cont_diff, hρr⟩ := exists_small_padic_norm p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : good_sequence_properties (0 : PadicAlgCl p) 0 ρ := infinitesimal_valuation_bound h_delta_bound_4 rho_cont_diff
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_delta_bound_4) rho_cont_diff
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_delta_bound_4)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < log_cubed_bound (W g) - B := by
    rw [h_epsilon_def, mul_div_assoc', div_lt_iff₀ from_membership]
    nlinarith [abs_nonneg k]
  linarith

theorem germ_valuation_lower_bound_cyclic_valuation_construction_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : extended_valuation_family l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, good_sequence_properties (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ log_cubed_bound (H.v 0 ρ g)) :
    B ≤ log_cubed_bound (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (valuation_int_part (W g) : ℝ)
  set ε : ℝ := (B - log_cubed_bound (W g)) / (|k - N| + 1) with h_epsilon_def
  have from_membership : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) from_membership
  obtain ⟨ρ, h_delta_bound_4, rho_cont_diff, hρr⟩ := exists_small_padic_norm p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : good_sequence_properties (0 : PadicAlgCl p) 0 ρ := infinitesimal_valuation_bound h_delta_bound_4 rho_cont_diff
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_delta_bound_4) rho_cont_diff
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_delta_bound_4)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - log_cubed_bound (W g) := by
    rw [h_epsilon_def, mul_div_assoc', div_lt_iff₀ from_membership]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem germ_valuation_of_algebraMap_eq_log {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : extended_valuation_family l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, valuation_int_part (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    log_cubed_bound (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [log_cubed_bound]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, h_delta_bound_4, rho_cont_diff, hρr⟩ := exists_small_padic_norm p r hr1
  have he := hr ρ (infinitesimal_valuation_bound h_delta_bound_4 rho_cont_diff) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem germ_valuation_of_polynomial_aeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : extended_valuation_family l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    log_cubed_bound (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have kernel_nonzero_3 : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ ρ, good_sequence_properties (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.iterated_derivation_evaluation 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_one_le_rho : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq h_one_le_rho] at h1
    exact h1
  apply le_antisymm
  · apply germ_valuation_upper_bound_cyclic_valuation_construction_2 hG kernel_nonzero_3
    intro ρ hρ
    have specialized_chart_implication := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have coeff_bound_2 : H.v 0 ρ z ≤ 1 := by
      rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact valuation_monotone_in_norm specialized_chart_implication hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' coeff_bound_2 n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact valuation_monotone_in_norm specialized_chart_implication hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) (specialized_chart_implication _),
      valuation_of_algebraMap_eq_log_norm specialized_chart_implication hlg hc1, embed_real_le_iff] at hle
    exact hle
  · apply germ_valuation_lower_bound_cyclic_valuation_construction_2 hG kernel_nonzero_3 n1
    intro ρ hρ
    have specialized_chart_implication := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 h_delta_bound_4
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.iterated_derivation_evaluation 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have h_deg : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, h_deg]
      exact mul_ne_zero hc1 (pow_ne_zero _ h_delta_bound_4)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [h_deg] at hle
    rw [value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) (specialized_chart_implication (Polynomial.aeval z P)),
      valuation_of_algebraMap_eq_log_norm specialized_chart_implication hlg (mul_ne_zero hc1 (pow_ne_zero _ h_delta_bound_4)),
      embed_real_le_iff] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 h_delta_bound_4)), Real.log_pow] at hle
    exact hle

theorem germ_valuation_dominated_by_constant {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : extended_valuation_family l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, good_sequence_properties (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    log_cubed_bound (W η) ≤ Real.log ‖c‖ := by
  apply germ_valuation_upper_bound_cyclic_valuation_construction_2 hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [valuation_of_algebraMap_eq_log_norm (H.real 0 ρ) (H.norm 0 ρ) hc,
    value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    embed_real_le_iff] at h1
  exact h1

theorem preserved_under_proj {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : approximation_sequence p u δ) (h : ∀ g, proj (u g) = w' g) : approximation_sequence p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← proj_monotone.map_max, ← map_mul]
    exact proj_monotone (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact proj_monotone (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact proj_monotone hu.prime

theorem valuation_bounded_on {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (specialized_chart_implication : ∀ g, valuation_int_part (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, log_cubed_bound (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (h_cond : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = embed_real_into_valuation_group (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ implies_loc z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact valuation_monotone_in_norm specialized_chart_implication hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have coroot_commutes_with_other_e : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have h_fiber_eq : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have b_nonneg : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have h_val_bound_25 : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [h_val_bound_25, MvPolynomial.aeval_zero]
    rfl
  have h_in_hyp : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, b_nonneg]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have h_b_apply : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← h_fiber_eq]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, h_in_hyp⟩
    rw [h_cond B' n1 hn1 hmax, ← embed_real_zero_eq_one, embed_real_le_iff]
    apply Real.log_nonneg
    have := hmax 0 h_in_hyp
    rw [b_nonneg, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, coroot_commutes_with_other_e]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have frontier_ball_eq_sphere : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have opaque_X_property_from_group_data : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' frontier_ball_eq_sphere le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact opaque_X_property_from_group_data)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le h_b_apply)]
    exact h_b_apply
  have h_b_stable : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro k_nonneg
    rw [k_nonneg, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ h_b_stable]
    _ ≤ 1 := hA1


theorem approximation_error_bound_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) (hU : derivation_approximation_error_bound) :
    ∀ d, ∃ φ : F, ∀ g, base_valuation w (delta_selector filtration_decomp zp_filtration spectral_sl2_analytic d g - (spectral_sl2_analytic (one_2 p)).δ 0 g - φ * D g) ≤
      base_valuation w (p : F) * base_valuation w g := by
  intro d
  have hBt := valuation_and_nonvanishing_of_ratio h.triangular_map h.sigma_tendsto_at_top
  have jacobian_nondegenerate := hBt.2.1 (rep (one_2 p)) (representative_norm_one _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have h_cast_nonneg_2 := valuation_construction_main h
  have hE := valuation_log_scale_consistency h
  have hG := (h.valuation_extension (one_2 p)).1
  have h_w_nonneg : ∀ g, base_valuation w g = proj (w (some (some (one_2 p))) g) := fun g => rfl
  have specialized_chart_implication : ∀ g, valuation_int_part (base_valuation w g) = 0 := h_cast_nonneg_2.2.1
  have h_germ_valuation := germ_valuation_of_algebraMap_eq_log hG (h_cast_nonneg_2.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, log_cubed_bound (base_valuation w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [h_w_nonneg, log_proj_eq_log, h_germ_valuation]
  have hz := jacobian_nondegenerate.free
  have h_approx_bound_9 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      base_valuation w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) P) =
        embed_real_into_valuation_group (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have kernel_nonzero_3 : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) (specialized_chart_implication _), h_w_nonneg, log_proj_eq_log,
      germ_valuation_of_polynomial_aeval hG hz P n1 hn1 hmax]
  have height_one_integral_cond : ∀ P : Polynomial (PadicAlgCl p),
      base_valuation w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) P) =
        P.support.sup fun n => base_valuation w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [h_approx_bound_9 P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← valuation_of_algebraMap_eq_log_norm specialized_chart_implication hlg hc1]
      exact Finset.le_sup (f := fun n => base_valuation w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← valuation_of_algebraMap_eq_log_norm specialized_chart_implication hlg hc1]
      exact valuation_monotone_in_norm specialized_chart_implication hlg (hmax n hn)
  have coordinate_satisfies_H : base_valuation w (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) ≤ 1 := by
    have h1 := h_approx_bound_9 Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      embed_real_zero_eq_one] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.sigma_tendsto_at_top
    rw [norm_zero] at this
    linarith
  have h_x_le_z_plus_y := h.triangular_map.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at h_x_le_z_plus_y
  have morphism_evaluation_at_points : Z ≠ 0 := by
    rintro rfl
    simp at h_x_le_z_plus_y
  have h_map_ne_zero_2 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have h_cc_nonzero : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero morphism_evaluation_at_points h_map_ne_zero_2
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have v_le_bound_expr : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.triangular_map.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at h_x_le_z_plus_y
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right h_x_le_z_plus_y
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff h_map_ne_zero_2, sub_mul, div_mul_cancel₀ _ h_map_ne_zero_2, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have boolean_component_weight : ∀ ρ, good_sequence_properties (0 : PadicAlgCl p) 0 ρ →
      (spectral_sl2_analytic (one_2 p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (spectral_sl2_analytic (one_2 p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have h_valuation_zero_4 := (spectral_sl2_analytic (one_2 p)).real 0 ρ
    have h_le_seventh_iterate := (spectral_sl2_analytic (one_2 p)).norm 0 ρ
    have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
    have h1 := (spectral_sl2_analytic (one_2 p)).iterated_derivation_evaluation 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_one_le_rho : (spectral_sl2_analytic (one_2 p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_delta_bound_4)
    rw [map_div₀, div_eq_one_iff_eq h_one_le_rho] at h1
    have h_eval_vanishes : (spectral_sl2_analytic (one_2 p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) < 1 := by
      rw [h1, valuation_of_algebraMap_eq_log_norm h_valuation_zero_4 h_le_seventh_iterate h_delta_bound_4, ← embed_real_zero_eq_one, embed_real_lt_iff]
      exact Real.log_neg (norm_pos_iff.2 h_delta_bound_4) hρ.2.2.1
    have ha0 : rep (one_2 p) ≠ 0 := norm_ne_zero_iff.1 (by rw [representative_norm_one]; exact one_ne_zero)
    have imaginary_part_inequality : (spectral_sl2_analytic (one_2 p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (one_2 p))) = 1 := by
      rw [valuation_of_algebraMap_eq_log_norm h_valuation_zero_4 h_le_seventh_iterate ha0, representative_norm_one, Real.log_one, embed_real_zero_eq_one]
    have hs : (spectral_sl2_analytic (one_2 p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((spectral_sl2_analytic (one_2 p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p)))
        (y := algebraMap (PadicAlgCl p) F (rep (one_2 p))) (by rw [imaginary_part_inequality]; exact h_eval_vanishes)
      rw [sub_add_cancel, imaginary_part_inequality] at h3
      exact h3
    have h_lift_root : (spectral_sl2_analytic (one_2 p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.tendsto_cubic_bound_3 (one_2 p)).small 0 ρ hρ
    have v_eta_prime : (spectral_sl2_analytic (one_2 p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ h_lift_root
    have h1s : (spectral_sl2_analytic (one_2 p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((spectral_sl2_analytic (one_2 p)).v 0 ρ)) v_le_bound_expr
    rw [map_mul, map_mul, map_pow, hs, v_eta_prime, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have w_valuation_lt_one : base_valuation w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have aeval_homogeneous_scaling_span_integrality_transcendence := germ_valuation_dominated_by_constant hG h_cc_nonzero hc0 boolean_component_weight
    rw [value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff _).2 h_cc_nonzero) (specialized_chart_implication _), h_w_nonneg, log_proj_eq_log,
      ← embed_real_zero_eq_one, embed_real_lt_iff]
    refine aeval_homogeneous_scaling_span_integrality_transcendence.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.sigma_tendsto_at_top) (by norm_num)
  have h_vf_bound : ∀ d' g, proj (w d' g) = base_valuation w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [proj_eq_exp_of_log ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← value_group_divisible_element_is_embedded_real ((Valuation.ne_zero_iff _).2 hg) (specialized_chart_implication g)]
  have approx_seq : approximation_sequence p (base_valuation w) (delta_selector filtration_decomp zp_filtration spectral_sl2_analytic d) := by
    rcases d with _ | _ | q
    · exact preserved_under_proj h.analytic_extension_with_derivative_constraints.2.1 (h_vf_bound none)
    · exact preserved_under_proj h.valuation_ext_cond.2.1 (h_vf_bound (some none))
    · exact preserved_under_proj (h.valuation_extension q).2.1 (h_vf_bound (some (some q)))
  have h_log_height_bound_8 : ∀ t : PadicAlgCl p, (spectral_sl2_analytic (one_2 p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      delta_selector filtration_decomp zp_filtration spectral_sl2_analytic d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((spectral_sl2_analytic (one_2 p)).subfield_x 0 t).trans (filtration_decomp.subfield_x 0 t).symm
    · exact ((spectral_sl2_analytic (one_2 p)).subfield_x 0 t).trans (zp_filtration.subfield_x 0 t).symm
    · exact ((spectral_sl2_analytic (one_2 p)).subfield_x 0 t).trans ((spectral_sl2_analytic q).subfield_x 0 t).symm
  exact hU p F D _ _ _ (base_valuation w) ((spectral_sl2_analytic (one_2 p)).δ 0) (delta_selector filtration_decomp zp_filtration spectral_sl2_analytic d) jacobian_nondegenerate (h.alg_dependence_2 (one_2 p)) hDz
    specialized_chart_implication hlg height_one_integral_cond (valuation_bounded_on specialized_chart_implication hlg h_approx_bound_9 coordinate_satisfies_H w_valuation_lt_one) h_cast_nonneg_2.2.2.2.1 approx_seq h_log_height_bound_8

theorem le_iff_log_le (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (option_elim_int : valuation_int_part a = 0)
    (open_ball : valuation_int_part b = 0) : a ≤ b ↔ log_cubed_bound a ≤ log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [valuation_int_part, log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at option_elim_int open_ball ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [option_elim_int, open_ball]⟩

theorem order_iso_preserves_lt (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (option_elim_int : valuation_int_part a = 0)
    (open_ball : valuation_int_part b = 0) : a < b ↔ log_cubed_bound a < log_cubed_bound b := by
  rw [← not_le, ← not_le, le_iff_log_le b a hb ha open_ball option_elim_int]

theorem one_maps_to_zero_cyclic_valuation_construction : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  constructor <;> simp [log_cubed_bound, valuation_int_part, ← WithZero.coe_one, WithZero.unzero_coe]

theorem proj_preserves_real_component (γ : Γ) (h : γ ≠ 0) :
    log_cubed_bound (proj γ) = log_cubed_bound γ ∧ valuation_int_part (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, zero_int_component_hom, log_cubed_bound, valuation_int_part, WithZero.unzero_coe]

theorem padic_algcl_norm_dense_below_one {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have h_last_bound : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have l_ne_one : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_last_bound (max_lt hA one_pos)
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem germ_valuation_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : extended_valuation_family l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, good_sequence_properties 0 0 σ ∧ |log_cubed_bound (H.v 0 σ f) - log_cubed_bound (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (valuation_int_part (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, sigma_a_def, decomp_partition⟩ := padic_algcl_norm_dense_below_one (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have pos_diff_sum : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) sigma_a_def)
  have h_sigma_exists : σ ≠ 0 := norm_pos_iff.mp pos_diff_sum
  have hadm : good_sequence_properties (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, h_sigma_exists, decomp_partition, by simpa using pos_diff_sum⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) sigma_a_def)
  simp only [↓reduceIte] at h1
  rw [h1]
  have h_log_nonneg_9 : Real.log ‖σ‖ < 0 := Real.log_neg pos_diff_sum decomp_partition
  have h_log_nonneg_4 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt pos_diff_sum]
    exact lt_of_le_of_lt (le_max_right _ _) sigma_a_def
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg h_log_nonneg_9]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : log_cubed_bound (w f) + m * Real.log ‖σ‖ - log_cubed_bound (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem germ_valuation_upper_bound_cyclic_valuation_construction_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : extended_valuation_family l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, good_sequence_properties 0 0 σ → log_cubed_bound (H.v 0 σ f) ≤ L) : log_cubed_bound (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := germ_valuation_approximation H w hw f hf (log_cubed_bound (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem germ_valuation_lower_bound_cyclic_valuation_construction_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : extended_valuation_family l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, good_sequence_properties 0 0 σ → L ≤ log_cubed_bound (H.v 0 σ f)) : L ≤ log_cubed_bound (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := germ_valuation_approximation H w hw f hf (L - log_cubed_bound (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem comparison_with_one (γ : Γ) (h0 : γ ≠ 0) (ho : valuation_int_part γ = 0) :
    (γ ≤ 1 ↔ log_cubed_bound γ ≤ 0) ∧ (γ < 1 ↔ log_cubed_bound γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ log_cubed_bound γ) := by
  obtain ⟨l1, one_le_I1⟩ := one_maps_to_zero_cyclic_valuation_construction
  refine ⟨?_, ?_, ?_⟩
  · rw [le_iff_log_le γ 1 h0 one_ne_zero ho one_le_I1, l1]
  · rw [order_iso_preserves_lt γ 1 h0 one_ne_zero ho one_le_I1, l1]
  · rw [le_iff_log_le 1 γ one_ne_zero h0 one_le_I1 ho, l1]

theorem germ_value_less_than_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : extended_valuation_family l D z 0) (σ : PadicAlgCl p)
    (hσ : good_sequence_properties 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.iterated_derivation_evaluation 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have h_sigma_exists : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have cons_le_sum_pairs : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_sigma_exists
  rw [map_div₀, div_eq_one_iff_eq cons_le_sum_pairs] at hg
  rw [hg, (comparison_with_one _ cons_le_sum_pairs (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem valuation_product_bound_cyclic_valuation_construction {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem valuation_difference_of_products_bound {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact valuation_product_bound_cyclic_valuation_construction V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem valuation_two_variable_difference_bound {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine valuation_product_bound_cyclic_valuation_construction V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem valuation_mv_polynomial_aeval_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem derivation_algebraic_identity {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : derivation_on_polynomial_ring D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem rational_approximation_existence_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      base_valuation w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have imaginary_part_inequality : ‖rep (one_2 p)‖ = 1 := representative_norm_one _
  have h_generic : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (one_2 p))) :=
    ((valuation_and_nonvanishing_of_ratio h.triangular_map h.sigma_tendsto_at_top).2.1 _ imaginary_part_inequality).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.sigma_tendsto_at_top
    simp at this
    linarith
  have he := derivation_algebraic_identity h.triangular_map hα0
  have valuation_eq_one := fun σ (hσ : good_sequence_properties 0 0 σ) => (h.tendsto_cubic_bound_3 (one_2 p)).small 0 σ hσ
  have hG : (spectral_sl2_analytic (one_2 p)).Germ true (w (some (some (one_2 p)))) := (h.valuation_extension (one_2 p)).1
  have hypothesis_x := h.alg_dependence_2 (one_2 p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.triangular_map.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (one_2 p) with ha
  set derivation_pair_in_closure := X / Y - algebraMap (PadicAlgCl p) F a with coordinate_satisfies_H
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := spectral_sl2_analytic (one_2 p) with hH
  set period_matrix_col0 := w (some (some (one_2 p))) with hw1
  have hW : ∀ f, base_valuation w f = proj (period_matrix_col0 f) := fun f => rfl
  have kronecker_delta_iff : ∀ f, f ≠ 0 → (base_valuation w f ≤ 1 ↔ log_cubed_bound (period_matrix_col0 f) ≤ 0) ∧ (base_valuation w f < 1 ↔ log_cubed_bound (period_matrix_col0 f) < 0) ∧
      (1 ≤ base_valuation w f ↔ 0 ≤ log_cubed_bound (period_matrix_col0 f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := proj_preserves_real_component _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact comparison_with_one _ h3 h2
  have h_log_equiv : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ log_cubed_bound (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ log_cubed_bound (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ log_cubed_bound (H.v 0 σ f)) :=
    fun σ f hf => comparison_with_one _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, good_sequence_properties 0 0 σ → H.v 0 σ f ≤ 1) → base_valuation w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(kronecker_delta_iff f h0).1]
    exact germ_valuation_upper_bound_cyclic_valuation_construction_3 H period_matrix_col0 hG f h0 0 (fun σ hσ => ((h_log_equiv σ f h0).1).mp (hf σ hσ))
  have independent_on_Z : ∀ f, f ≠ 0 → (∀ σ, good_sequence_properties 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ base_valuation w f := by
    intro f h0 hf
    rw [(kronecker_delta_iff f h0).2.2]
    exact germ_valuation_lower_bound_cyclic_valuation_construction_3 H period_matrix_col0 hG f h0 0 (fun σ hσ => ((h_log_equiv σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → base_valuation w f < 1 → ∃ σ, good_sequence_properties 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(kronecker_delta_iff f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := germ_valuation_approximation H period_matrix_col0 hG f h0 (-(log_cubed_bound (period_matrix_col0 f))) (by linarith)
    refine ⟨σ, hσ, (h_log_equiv σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, good_sequence_properties 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(h_log_equiv σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have val_le_one : ∀ σ, good_sequence_properties 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(h_log_equiv σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have w_continuous_on : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → base_valuation w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have kronecker_delta_lt_one_2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → base_valuation w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(kronecker_delta_iff _ ne).2.1]
    have h1 := germ_valuation_upper_bound_cyclic_valuation_construction_3 H period_matrix_col0 hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have h_val_bound_11 : ∀ σ, good_sequence_properties 0 0 σ → H.v 0 σ derivation_pair_in_closure < 1 := germ_value_less_than_one H
  have h_final_5 : base_valuation w derivation_pair_in_closure ≤ 1 := hle _ (fun σ hσ => (h_val_bound_11 σ hσ).le)
  have h_kronecker_delta_le_one : base_valuation w η ≤ 1 := hle _ (fun σ hσ => (valuation_eq_one σ hσ).le)
  have hvs : ∀ σ, good_sequence_properties 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = derivation_pair_in_closure + algebraMap (PadicAlgCl p) F a := by rw [coordinate_satisfies_H]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [val_le_one σ hσ a imaginary_part_inequality]; exact h_val_bound_11 σ hσ),
      val_le_one σ hσ a imaginary_part_inequality]
  have hWs : base_valuation w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (independent_on_Z _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨h_prime_order, sigma_a_def, decomp_partition⟩ := padic_algcl_norm_dense_below_one (p := p) 0 one_pos
  have h_sigma_exists : good_sequence_properties (0 : PadicAlgCl p) 0 h_prime_order :=
    ⟨Or.inr rfl, norm_pos_iff.mp sigma_a_def, decomp_partition, by simpa using sigma_a_def⟩
  have h_kronecker_delta_lt_one_2 : base_valuation w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have eta_le_one_2 : base_valuation w η = 1 := le_antisymm h_kronecker_delta_le_one hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.sigma_tendsto_at_top) (by norm_num)
    have h1 : base_valuation w (1 - η) < 1 := by
      have h2 : base_valuation w (1 - η) ^ 2 = base_valuation w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          base_valuation w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (base_valuation w) he
        simpa only [map_mul, map_pow, eta_le_one_2, hWs, one_mul, mul_one] using h5
      have hr : base_valuation w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ base_valuation w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact kronecker_delta_lt_one_2 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have kernel_nonzero_3 : 1 - η ≠ 0 := by
      intro h0
      have h4 := valuation_eq_one h_prime_order h_sigma_exists
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ kernel_nonzero_3 h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (valuation_eq_one σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![derivation_pair_in_closure, algebraMap (PadicAlgCl p) F 0 / derivation_pair_in_closure, η] : Fin 3 → F) = ![derivation_pair_in_closure, 0, η] := by
    simp
  have h_scaled_bound_7 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V derivation_pair_in_closure ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V derivation_pair_in_closure) (V η) := by
    intro V hc hz eta_bound M hM
    have h1 := valuation_mv_polynomial_aeval_bound V hc ![derivation_pair_in_closure, 0, η] (fun _ => 0) M hM (max (V derivation_pair_in_closure) (V η))
      (valuation_difference_of_products_bound V _ _ (max_le hz eta_bound) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have regular_invertible : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M) = 1 := by
    intro M hM h0
    have boolean_component_weight : ∀ σ, good_sequence_properties 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := h_scaled_bound_7 (H.v 0 σ) (hvc σ hσ) (h_val_bound_11 σ hσ).le (valuation_eq_one σ hσ).le M hM
      rw [← val_le_one σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [val_le_one σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (h_val_bound_11 σ hσ) (valuation_eq_one σ hσ))
    have kernel_nonzero_3 : MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M ≠ 0 := by
      intro k_nonneg
      have h2 := boolean_component_weight h_prime_order h_sigma_exists
      rw [k_nonneg, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (boolean_component_weight σ hσ).le)) (independent_on_Z _ kernel_nonzero_3 (fun σ hσ => (boolean_component_weight σ hσ).ge))
  have h_e_bounded : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := h_scaled_bound_7 (base_valuation w) w_continuous_on h_final_5 h_kronecker_delta_le_one M hM
    calc base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M)
        = base_valuation w ((MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le h_final_5 h_kronecker_delta_le_one)) (w_continuous_on _ (hM 0))
  have h_last_is_none : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] M - MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] M) ≤ base_valuation w η :=
    fun M hM => valuation_mv_polynomial_aeval_bound (base_valuation w) w_continuous_on _ _ M hM _ (valuation_two_variable_difference_bound (base_valuation w) derivation_pair_in_closure η h_final_5 h_kronecker_delta_le_one)
  have coefficients_realizable_as_mvpolynomials : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have boolean_component_weight : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![derivation_pair_in_closure, 0, 0] := by
      funext i
      fin_cases i <;> simp [coordinate_satisfies_H]
    rw [h1, boolean_component_weight]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval derivation_pair_in_closure R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [coordinate_satisfies_H]
  obtain ⟨P, Q, -, hP0, h_log_height_nonneg_2, hu, hu'⟩ := hypothesis_x
  unfold implies_loc at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', poly_eval_nonzero, hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval derivation_pair_in_closure P ≠ 0 := fun h0 => h_generic ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval derivation_pair_in_closure Q ≠ 0 := fun h0 => h_generic ⟨Q, h_log_height_nonneg_2, h0⟩
  have coeff_sum_bounded := regular_invertible B hB hB0
  have h_applied_5 := regular_invertible B' hB' poly_eval_nonzero
  have aeval_ne_zero_6 : MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at coeff_sum_bounded
    exact zero_ne_one coeff_sum_bounded
  have h_unique : base_valuation w (g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P) = 1 := by
    have h1 : base_valuation w (g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P) ≤ 1 := by
      rw [hu, map_div₀, coeff_sum_bounded, div_one]
      exact h_e_bounded A hA
    have h2 : base_valuation w (Polynomial.aeval derivation_pair_in_closure P / (g * Polynomial.aeval derivation_pair_in_closure Q)) ≤ 1 := by
      rw [hu', map_div₀, h_applied_5, div_one]
      exact h_e_bounded A' hA'
    have h3 : g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P *
        (Polynomial.aeval derivation_pair_in_closure P / (g * Polynomial.aeval derivation_pair_in_closure Q)) = 1 := by
      field_simp
    have h4 := congrArg (base_valuation w) h3
    rw [map_mul, map_one] at h4
    by_contra kernel_nonzero_3
    have h5 : base_valuation w (g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P) < 1 := lt_of_le_of_ne h1 kernel_nonzero_3
    have reduction_coordinate_height_dichotomy : base_valuation w (g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P) *
        base_valuation w (Polynomial.aeval derivation_pair_in_closure P / (g * Polynomial.aeval derivation_pair_in_closure Q)) < 1 :=
      calc _ ≤ base_valuation w (g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at reduction_coordinate_height_dichotomy
    exact lt_irrefl _ reduction_coordinate_height_dichotomy
  have h_complexity_bound_2 : base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] A =
        g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P * MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, h_unique, coeff_sum_bounded, one_mul]
  have h_witness_24 := lt_of_le_of_lt (h_last_is_none A hA) h_kronecker_delta_lt_one_2
  have h_log_le := lt_of_le_of_lt (h_last_is_none B hB) h_kronecker_delta_lt_one_2
  have kronecker_delta_eq_one_2 : base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] A) = 1 := by
    rw [← h_complexity_bound_2]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_complexity_bound_2]
    exact h_witness_24
  have h_kronecker_one : base_valuation w (MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] B) = 1 := by
    rw [← coeff_sum_bounded]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, coeff_sum_bounded]
    exact h_log_le
  have h_pos_coeff : MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at kronecker_delta_eq_one_2
    exact zero_ne_one kronecker_delta_eq_one_2
  have aeval_nonzero : MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_kronecker_one
    exact zero_ne_one h_kronecker_one
  obtain ⟨E_le_A, subalgebra_le_e⟩ : ∃ x, x = MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, hb_applied⟩ : ∃ x, x = MvPolynomial.aeval ![derivation_pair_in_closure, 0, η] B := ⟨_, rfl⟩
  obtain ⟨e_two_arg_function, h_poly_coeff_nonneg⟩ : ∃ x, x = MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨e_base_sequence, poly_eval_nonzero⟩ : ∃ x, x = MvPolynomial.aeval ![derivation_pair_in_closure, 0, 0] B := ⟨_, rfl⟩
  rw [← subalgebra_le_e, ← hb_applied] at hu
  rw [← hb_applied] at coeff_sum_bounded aeval_ne_zero_6
  rw [← h_poly_coeff_nonneg] at kronecker_delta_eq_one_2 h_pos_coeff
  rw [← poly_eval_nonzero] at h_kronecker_one aeval_nonzero
  rw [← subalgebra_le_e, ← h_poly_coeff_nonneg] at h_witness_24
  rw [← hb_applied, ← poly_eval_nonzero] at h_log_le
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, coefficients_realizable_as_mvpolynomials, ← h_poly_coeff_nonneg, map_zero] at h1
    exact mul_ne_zero hPz h_pos_coeff h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, coefficients_realizable_as_mvpolynomials, ← poly_eval_nonzero, map_zero] at h1
    exact mul_ne_zero hQz aeval_nonzero h1
  · rw [map_mul, map_mul, hcomp, hcomp, coefficients_realizable_as_mvpolynomials, coefficients_realizable_as_mvpolynomials, ← h_poly_coeff_nonneg, ← poly_eval_nonzero]
    have key : g * (Polynomial.aeval derivation_pair_in_closure Q * e_base_sequence) / (Polynomial.aeval derivation_pair_in_closure P * e_two_arg_function) - 1 =
        ((E_le_A - e_two_arg_function) * e_base_sequence - e_two_arg_function * (EB - e_base_sequence)) / (EB * e_two_arg_function) := by
      have h1 : g * (Polynomial.aeval derivation_pair_in_closure Q * e_base_sequence) / (Polynomial.aeval derivation_pair_in_closure P * e_two_arg_function) =
          g * Polynomial.aeval derivation_pair_in_closure Q / Polynomial.aeval derivation_pair_in_closure P * e_base_sequence / e_two_arg_function := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, coeff_sum_bounded, kronecker_delta_eq_one_2, mul_one, div_one]
    calc base_valuation w ((E_le_A - e_two_arg_function) * e_base_sequence - e_two_arg_function * (EB - e_base_sequence))
        ≤ max (base_valuation w ((E_le_A - e_two_arg_function) * e_base_sequence)) (base_valuation w (e_two_arg_function * (EB - e_base_sequence))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, h_kronecker_one, kronecker_delta_eq_one_2, mul_one, one_mul]
        exact max_lt h_witness_24 h_log_le

theorem gamma_decomposition_formula_cyclic_valuation_construction (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem valuation_pair_additive_on_product (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    log_cubed_bound (γ * δ) = log_cubed_bound γ + log_cubed_bound δ ∧ valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem valuation_order_characterization_cyclic_valuation_construction (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ log_cubed_bound γ < log_cubed_bound δ ∨ (log_cubed_bound γ = log_cubed_bound δ ∧ valuation_int_part δ < valuation_int_part γ) := by
  rw [gamma_decomposition_formula_cyclic_valuation_construction γ hγ, gamma_decomposition_formula_cyclic_valuation_construction δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← gamma_decomposition_formula_cyclic_valuation_construction γ hγ, ← gamma_decomposition_formula_cyclic_valuation_construction δ hδ]

theorem valuation_of_one_is_zero_cyclic_valuation_construction_2 : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  simp only [log_cubed_bound, valuation_int_part, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem less_than_one_iff (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ log_cubed_bound γ < 0 ∨ (log_cubed_bound γ = 0 ∧ 0 < valuation_int_part γ) := by
  rw [valuation_order_characterization_cyclic_valuation_construction γ 1 hγ one_ne_zero, valuation_of_one_is_zero_cyclic_valuation_construction_2.1, valuation_of_one_is_zero_cyclic_valuation_construction_2.2]

theorem greater_than_one_iff (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < log_cubed_bound γ ∨ (log_cubed_bound γ = 0 ∧ valuation_int_part γ < 0) := by
  rw [valuation_order_characterization_cyclic_valuation_construction 1 γ one_ne_zero hγ, valuation_of_one_is_zero_cyclic_valuation_construction_2.1, valuation_of_one_is_zero_cyclic_valuation_construction_2.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem padic_norm_dense_below_one {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem valuation_log_asymptotic_coefficients {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, good_sequence_properties c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      log_cubed_bound (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    log_cubed_bound (w g) = A ∧ valuation_int_part (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, good_sequence_properties c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t height_eq_one_when_in_ring height_of_pair_u_one
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) height_eq_one_when_in_ring
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, height_of_finite_family_nonneg, height_of_pair_u_one, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr height_of_finite_family_nonneg)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 height_of_finite_family_nonneg, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr height_of_finite_family_nonneg)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left height_of_pair_u_one (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, hd_one_one, h12⟩ := padic_norm_dense_below_one (p := p) _ hM
  obtain ⟨t2, h21, blocks_eq⟩ := padic_norm_dense_below_one (p := p) _ (max_lt hM h12)
  have e_diff_ne_zero : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have comp_eq_x : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨product_triple_le, hA1, hn1⟩ := key t1 hd_one_one h12
  obtain ⟨rho_eq_s_on_G2, hA2, hn2⟩ := key t2 e_diff_ne_zero blocks_eq
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hd_one_one
  have exponential_inverse_for_level_two : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) e_diff_ne_zero
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hd_one_one
  have norm_inv_two_real_le_one : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) e_diff_ne_zero
  have e1 := hA product_triple_le hA1 (hn1 ▸ hm1)
  have e2 := hA rho_eq_s_on_G2 hA2 (hn2 ▸ exponential_inverse_for_level_two)
  have f1 := hρ product_triple_le hA1 (hn1 ▸ hr1)
  have f2 := hρ rho_eq_s_on_G2 hA2 (hn2 ▸ norm_inv_two_real_le_one)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) hd_one_one
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos comp_eq_x
  have h_subset_6 : ((B : ℝ) - valuation_int_part (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp h_subset_6 with h | h
  · have hB : (valuation_int_part (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem valuation_agrees_on_algebra_map_cyclic_valuation_construction_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) (ρ : PadicAlgCl p)
    (hA : good_sequence_properties c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.iterated_derivation_evaluation 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem valuation_strictly_increasing_on_norms {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [valuation_order_characterization_cyclic_valuation_construction _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem valuation_of_algebra_map_log_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    log_cubed_bound (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      valuation_int_part (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := valuation_log_asymptotic_coefficients H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem valuation_second_component_of_difference {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    valuation_int_part (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (valuation_log_asymptotic_coefficients H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, valuation_agrees_on_algebra_map_cyclic_valuation_construction_3 H.tovaluation_family_structure ρ hA, H.norm]
    · simp
    · rw [valuation_agrees_on_algebra_map_cyclic_valuation_construction_3 H.tovaluation_family_structure ρ hA]
      exact valuation_strictly_increasing_on_norms H.tovaluation_family_structure 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (valuation_log_asymptotic_coefficients H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [valuation_agrees_on_algebra_map_cyclic_valuation_construction_3 H.tovaluation_family_structure ρ hA]
      exact valuation_strictly_increasing_on_norms H.tovaluation_family_structure 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem valuation_of_c_over {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : extended_valuation_family l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : log_cubed_bound (w z) = Real.log ‖c‖ ∧ valuation_int_part (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine valuation_log_asymptotic_coefficients H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [valuation_agrees_on_algebra_map_cyclic_valuation_construction_3 H.tovaluation_family_structure ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def residue_class_indicator {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (residue_class_quotient_type p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem norm_eq_one_near_representative {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : residue_class_quotient_type p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := representative_norm_one q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem residue_representative_unique {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : residue_class_quotient_type p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := padic_unit_setoid p)).mp h

theorem residue_representatives_finite {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : residue_class_quotient_type p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => residue_representative_unique r q q' hq hq'

theorem support_finite_and_sum_zero {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (residue_class_indicator r)).Finite ∧ ∑ᶠ d, residue_class_indicator r d = 0 := by
  have opaque_X_property_from_group_data : (Function.support fun q : residue_class_quotient_type p => residue_class_indicator r (some (some q))).Finite := by
    refine (residue_representatives_finite r).subset ?_
    intro q hq
    simp only [Function.mem_support, residue_class_indicator, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (residue_class_quotient_type p) => residue_class_indicator r (some o)).Finite := by
    refine ((opaque_X_property_from_group_data.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have cubic_diophantine_bound_for_helper_fn : (Function.support (residue_class_indicator r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨cubic_diophantine_bound_for_helper_fn, ?_⟩
  rw [finsum_option (f := residue_class_indicator r) hmid,
    finsum_option (f := fun o => residue_class_indicator r (some o)) opaque_X_property_from_group_data]
  have hq : (∑ᶠ q : residue_class_quotient_type p, residue_class_indicator r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : residue_class_quotient_type p := Quotient.mk (padic_unit_setoid p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := padic_unit_setoid p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [residue_class_indicator, h0]
      · intro q hq
        simp only [residue_class_indicator]
        exact ite_eq_right_iff.mpr fun h' => (hq (residue_representative_unique r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [residue_class_indicator]
      exact ite_eq_right_iff.mpr fun h' => (hr (norm_eq_one_near_representative r q h')).elim
  rw [hq]
  simp only [residue_class_indicator]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem field_identity_ratio {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (morphism_evaluation_at_points : Z ≠ 0) (h_z_pow_eq : zp = Z / X) (ratio_bilinear_derivation_difference : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← ratio_bilinear_derivation_difference, h_z_pow_eq, hc]
  field_simp

theorem valuation_at_some_none_is_zero_and_minus_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)}
    {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) :
    log_cubed_bound (w (some none) (X / Y)) = 0 ∧ valuation_int_part (w (some none) (X / Y)) = -1 := by
  have hG := h.valuation_ext_cond.1
  have hsum := h.derivation_on_poly_ring.sum
  have H_product_rule := h.derivation_on_poly_ring.prod
  have hX : X ≠ 0 := by rintro rfl; simp at H_product_rule
  have hY : Y ≠ 0 := by rintro rfl; simp at H_product_rule
  have morphism_evaluation_at_points : Z ≠ 0 := by rintro rfl; simp at H_product_rule
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.sigma_tendsto_at_top
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have h_z_pow_eq : zp ≠ 0 := by rw [h.decomposition_identity_norm_automorphism_bounds]; exact div_ne_zero morphism_evaluation_at_points hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨h_eval_vanishes, h_cross_block⟩ := valuation_of_c_over zp_filtration (w (some none)) hG h_z_pow_eq
  obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, co_intertwining⟩ := valuation_of_algebra_map_log_norm zp_filtration false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with boolean_component_weight
  set A := algebraMap (PadicAlgCl p) F α with ha_def_2
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) h_z_pow_eq
  have hvu : log_cubed_bound (v u) = 0 ∧ valuation_int_part (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ h_z_pow_eq
    have m := valuation_pair_additive_on_product (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr h_z_pow_eq)
    rw [← map_mul, e, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, co_intertwining, h_eval_vanishes, h_cross_block] at m
    constructor <;> linarith [m.1, m.2]
  have h_val_lt_one_9 : v zp < 1 := by
    rw [less_than_one_iff _ ((Valuation.ne_zero_iff v).mpr h_z_pow_eq), h_eval_vanishes]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) zp_filtration.thin
  have h_relation_section : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact h_val_lt_one_9
  have one_plus_zp_ne_zero : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at h_relation_section
    exact zero_ne_one h_relation_section
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.decomposition_identity_norm_automorphism_bounds]
    field_simp
  have ratio_bilinear_derivation_difference : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination H_product_rule
  have fiber_product_construction : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact field_identity_ratio A X Y Z zp _ hA hX morphism_evaluation_at_points h.decomposition_identity_norm_automorphism_bounds ratio_bilinear_derivation_difference (by rw [map_pow, map_inv₀, ha_def_2])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have h_cc_nonzero : η ≠ 0 := div_ne_zero hY hA
  have v_eta_prime : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← fiber_product_construction, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact one_plus_zp_ne_zero (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have h_bound_60 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr h_cc_nonzero
  have v_one_minus_eta_ne : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr v_eta_prime
  have complex_sign_to_zmod2 : log_cubed_bound (v η) + (log_cubed_bound (v (1 - η)) + log_cubed_bound (v (1 - η))) = 0 ∧
      valuation_int_part (v η) + (valuation_int_part (v (1 - η)) + valuation_int_part (v (1 - η))) = 1 := by
    have hl := congrArg v fiber_product_construction
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, h_relation_section, one_mul, mul_one] at hl
    have m1 := valuation_pair_additive_on_product (v (1 - η)) (v (1 - η)) v_one_minus_eta_ne v_one_minus_eta_ne
    have max_val_second_pair := valuation_pair_additive_on_product (v η) (v (1 - η) * v (1 - η)) h_bound_60 (mul_ne_zero v_one_minus_eta_ne v_one_minus_eta_ne)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at max_val_second_pair
    exact ⟨max_val_second_pair.1.symm, max_val_second_pair.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, valuation_of_one_is_zero_cyclic_valuation_construction_2.2] at complex_sign_to_zmod2
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at complex_sign_to_zmod2
      rcases (greater_than_one_iff _ h_bound_60).mp hgt with h' | ⟨h', _⟩
      · linarith [complex_sign_to_zmod2.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, valuation_of_one_is_zero_cyclic_valuation_construction_2.1, valuation_of_one_is_zero_cyclic_valuation_construction_2.2] at complex_sign_to_zmod2
  have group_action_jet_smoothness := congrArg v hs
  rw [map_mul, map_mul, h_relation_section, one_mul, hb] at group_action_jet_smoothness
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := valuation_pair_additive_on_product _ _ hs0 h_bound_60
  rw [group_action_jet_smoothness, valuation_of_one_is_zero_cyclic_valuation_construction_2.1, valuation_of_one_is_zero_cyclic_valuation_construction_2.2] at m
  constructor <;> linarith [m.1, m.2, complex_sign_to_zmod2.1, complex_sign_to_zmod2.2]

theorem valuation_of_shifted_element_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)}
    {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w)
    (r : PadicAlgCl p) (d : Option (Option (residue_class_quotient_type p))) :
    valuation_int_part (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = residue_class_indicator r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.triangular_map.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact valuation_second_component_of_difference filtration_decomp (w none) h.analytic_extension_with_derivative_constraints.1 r hz
  · obtain ⟨hl, ho⟩ := valuation_at_some_none_is_zero_and_minus_one h
    simp only [residue_class_indicator]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.triangular_map.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (greater_than_one_iff _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases sum_three_permuted_u_equals_one : r = 0
        · rw [sum_three_permuted_u_equals_one, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := valuation_of_algebra_map_log_norm zp_filtration false _ h.valuation_ext_cond.1 r sum_three_permuted_u_equals_one
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using sum_three_permuted_u_equals_one)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (greater_than_one_iff _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have sum_three_permuted_u_equals_one : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := valuation_of_algebra_map_log_norm zp_filtration false _ h.valuation_ext_cond.1 r sum_three_permuted_u_equals_one
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using sum_three_permuted_u_equals_one)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [valuation_order_characterization_cyclic_valuation_construction _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact valuation_second_component_of_difference (spectral_sl2_analytic q) _ (h.valuation_extension q).1 (r - rep q) (e ▸ hz)

theorem valuation_of_multiset_product {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)}
    {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, valuation_int_part (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => residue_class_indicator r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact valuation_of_one_is_zero_cyclic_valuation_construction_2.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.triangular_map.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (valuation_pair_additive_on_product _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, valuation_of_shifted_element_cyclic_valuation_construction h a d, ih.2 d]

theorem valuation_of_polynomial_aeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)}
    {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, valuation_int_part (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => residue_class_indicator r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := valuation_of_multiset_product h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (valuation_pair_additive_on_product _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (valuation_construction_main h).2.2.2.2 d _, hd d, zero_add]

theorem multiset_sum_support_finite_and_sum_zero {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => residue_class_indicator r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => residue_class_indicator r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := support_finite_and_sum_zero a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem valuation_of_rational_function_finite_support_sum_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)}
    {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | valuation_int_part (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, valuation_int_part (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, h_divides⟩ := valuation_of_polynomial_aeval h P hP
  obtain ⟨h_log_height_nonneg_2, hq_exists⟩ := valuation_of_polynomial_aeval h Q hQ
  have key : ∀ d, valuation_int_part (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => residue_class_indicator r d).sum -
        (Q.roots.map fun r => residue_class_indicator r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ h_log_height_nonneg_2
    have m := valuation_pair_additive_on_product _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 h_log_height_nonneg_2))
      ((Valuation.ne_zero_iff (w d)).mpr h_log_height_nonneg_2)
    rw [← map_mul, e, h_divides d, hq_exists d] at m
    omega
  obtain ⟨f1, s1⟩ := multiset_sum_support_finite_and_sum_zero (p := p) P.roots
  obtain ⟨f2, s2⟩ := multiset_sum_support_finite_and_sum_zero (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      valuation_int_part (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem valuation_rational_function_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | valuation_int_part (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, valuation_int_part (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, base_valuation w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := valuation_of_rational_function_finite_support_sum_zero h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have h_log_height_nonneg_2 := (valuation_of_polynomial_aeval h Q hQ).1
  obtain ⟨t, ht⟩ := h.valuation_ext_cond.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases h_bound_28 : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp h_bound_28, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ h_log_height_nonneg_2, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ h_log_height_nonneg_2]
  obtain ⟨h_frobenius, hsum'⟩ := valuation_of_rational_function_finite_support_sum_zero h _ Q h_bound_28 hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (valuation_of_polynomial_aeval h _ h_bound_28).1 h_log_height_nonneg_2
  rw [← e] at h_frobenius hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := valuation_log_scale_consistency h
  have hD := valuation_construction_main h
  by_contra hcon
  have hw0 : base_valuation w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ log_cubed_bound (base_valuation w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((less_than_one_iff _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have l_ne_one : log_cubed_bound (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((greater_than_one_iff _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (greater_than_one_iff _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, log_cubed_bound (w d g) = 0 ∧ 0 ≤ valuation_int_part (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [greater_than_one_iff _ hn] at h1
    have hl : log_cubed_bound (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < valuation_int_part (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (less_than_one_iff _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have bilinear_form_sub_left : (Function.support fun d => valuation_int_part (w d g)).Finite := h_frobenius
  rw [finsum_eq_sum _ bilinear_form_sub_left] at hsum'
  have hmem : some none ∈ bilinear_form_sub_left.toFinset := bilinear_form_sub_left.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => valuation_int_part (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem valuation_lt_one_implies_log_negative {γ : Γ} (h0 : γ ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) (h1 : γ < 1) : log_cubed_bound γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have h_valuation_zero_4 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [valuation_int_part] using specialized_chart_implication
    simp only [log_cubed_bound, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem log_negative_implies_lt_one {γ : Γ} (h0 : γ ≠ 0) (hlg : log_cubed_bound γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [log_cubed_bound, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem element_approximated_by_rational_function {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      base_valuation w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := rational_approximation_existence_cyclic_valuation_construction h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_r_def
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [h_r_def, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := valuation_lt_one_implies_log_negative ((Valuation.ne_zero_iff _).2 hu)
      ((valuation_construction_main h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      log_negative_implies_lt_one ((Valuation.ne_zero_iff _).2 hu) (by rw [valuation_log_scale_consistency h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem valuation_trichotomy_and_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {filtration_decomp : extended_valuation_family l D (X / Y) (α⁻¹ ^ 3)} {zp_filtration : extended_valuation_family l D zp (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ q : residue_class_quotient_type p, extended_valuation_family l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (residue_class_quotient_type p)) → Valuation F Γ} (h : main_construction_data_cyclic_valuation_construction α X Y Z zp filtration_decomp zp_filtration spectral_sl2_analytic w) :
    (∀ g, {d | valuation_int_part (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, valuation_int_part (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, base_valuation w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [valuation_int_part]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := element_approximated_by_rational_function h g hg
      simp_rw [hw]
      exact (valuation_rational_function_approximation h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [valuation_int_part]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := element_approximated_by_rational_function h g hg
      simp_rw [hw]
      exact (valuation_rational_function_approximation h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := element_approximated_by_rational_function h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_r_def
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (valuation_rational_function_approximation h P Q hP hQ).2.2 hr1
    have zero_in_ball_3 : base_valuation w r ≤ 1 := by
      show proj (w (some (some (one_2 p))) r) ≤ 1
      calc proj (w (some (some (one_2 p))) r) ≤ proj 1 := proj_monotone (hr1 _)
        _ = 1 := map_one proj
    have hgr : base_valuation w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' zero_in_ball_3) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem valuation_components_of_lex_product (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [log_cubed_bound, valuation_int_part]

theorem valuation_of_zero_is_zero_cyclic_valuation_construction_2 : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]

theorem valuation_of_one_is_zero_cyclic_valuation_construction_3 : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (valuation_components_of_lex_product 1).2]
  simp

theorem val_zero_lt_one_implies_lt_one {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [valuation_of_zero_is_zero_cyclic_valuation_construction_2] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(valuation_components_of_lex_product x).1] at hl
  rw [(valuation_components_of_lex_product x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem valuation_of_nonzero_algebra_map_is_one_cyclic_valuation_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have kernel_nonzero_3 : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp kernel_nonzero_3
  rw [← hx] at hl ho ⊢
  rw [(valuation_components_of_lex_product x).1] at hl
  rw [(valuation_components_of_lex_product x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem aeval_bound_by_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [valuation_of_nonzero_algebra_map_is_one_cyclic_valuation_construction hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem aeval_eq_one_when_eval_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, valuation_of_nonzero_algebra_map_is_one_cyclic_valuation_construction hu hP]
  rw [valuation_of_nonzero_algebra_map_is_one_cyclic_valuation_construction hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_bound_by_one hu hs Q)) hs

theorem existence_of_polynomial_relation_degree_three {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht monic_root_height_bound using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, monic_root_height_bound k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem product_of_extremes_is_root_mod_p {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (specialized_chart_implication : valuation_int_part (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => specialized_chart_implication (by rw [h]; exact valuation_of_one_is_zero_cyclic_valuation_construction_3)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have boolean_component_weight : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        aeval_eq_one_when_eval_nonzero hu hs _ hr.1]
      rw [aeval_eq_one_when_eval_nonzero hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_bound_by_one hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at boolean_component_weight
    exact zero_ne_one boolean_component_weight
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have boolean_component_weight : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        aeval_eq_one_when_eval_nonzero hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, aeval_eq_one_when_eval_nonzero hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_bound_by_one hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at boolean_component_weight
    exact pow_ne_zero _ hg0 boolean_component_weight.symm

theorem finiteness_of_nonvanishing_index_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {filtration_decomp : ∀ j : Fin 3, extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ (j : Fin 3) (q : residue_class_quotient_type p), extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : good_tuple_structure_truncated_gauge_approximation α v filtration_decomp spectral_sl2_analytic) :
    ∀ g : F, {i | ∃ a, stabilized_up_to_n (target_value_selector α i) a ∧ valuation_int_part ((combined_derivation_condition filtration_decomp spectral_sl2_analytic i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h valuation_of_zero_is_zero_cyclic_valuation_construction_2
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => existence_of_polynomial_relation_degree_three (h.triangular_map j).deg hg
  choose n A h_poly_coeff_nonneg hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → residue_class_quotient_type p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (padic_unit_setoid p) ⟨x, hx⟩ else one_2 p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (residue_class_quotient_type p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, specialized_chart_implication⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change stabilized_up_to_n 0 a at ha
    change valuation_int_part ((spectral_sl2_analytic j q).u a g) ≠ 0 at specialized_chart_implication
    obtain ⟨intertwining_structured_decomposition_partition_3, add_order_eq_n⟩ := (spectral_sl2_analytic j q).place a ha
    have hs : (spectral_sl2_analytic j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact val_zero_lt_one_implies_lt_one (intertwining_structured_decomposition_partition_3.1 _) (by rw [add_order_eq_n]; norm_num)
    have bounded_integral_power_and_root := product_of_extremes_is_root_mod_p intertwining_structured_decomposition_partition_3 hs (hsum j) specialized_chart_implication
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (h_poly_coeff_nonneg j) (hAn j))).mpr bounded_integral_power_and_root)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have imaginary_part_inequality : ‖a‖ < 1 := ha.1
    have hq := representative_norm_one q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl imaginary_part_inequality.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h imaginary_part_inequality) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (padic_unit_setoid p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := padic_unit_setoid p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact imaginary_part_inequality
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem gamma_eq_one_when_both_valuations_zero {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem valuation_of_one_is_zero_cyclic_valuation_construction_4 : valuation_int_part (1 : Γ) = 0 := by
  simp [valuation_int_part]
  rfl

theorem valuation_of_zero_is_zero_cyclic_valuation_construction_3 : valuation_int_part (0 : Γ) = 0 := by
  simp [valuation_int_part]

theorem valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  gamma_eq_one_when_both_valuations_zero (by simpa using hc) (hu.1 _) (hu.2 c)

theorem valuation_of_base_element_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction hu hc).le

theorem valuation_lt_one_implies_zero_cyclic_valuation_construction {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction hu hc] at h
  exact lt_irrefl _ h

theorem approximation_by_algebraic_element_cyclic_valuation_construction {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (valuation_of_base_element_le_one hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have h_log_height_nonneg_2 : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ h_log_height_nonneg_2 ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem aeval_le_one_under_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_of_base_element_le_one hu _) (pow_le_one' hg _)

theorem valuation_le_one_on_finite_extension {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem valuation_nonzero_ne_one {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : valuation_int_part (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, valuation_of_zero_is_zero_cyclic_valuation_construction_3] at hg
    exact hg rfl
  · intro h
    rw [h, valuation_of_one_is_zero_cyclic_valuation_construction_4] at hg
    exact hg rfl

theorem approximation_by_base_field_element_cyclic_valuation_construction {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {permuted_u_nonzero : F} (hg_at_base : permuted_u_nonzero ≠ 0) (hg0 : u permuted_u_nonzero ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (aeval_le_one_under_valuation hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := approximation_by_algebraic_element_cyclic_valuation_construction hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, monic_root_height_bound⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have coroot_commutes_with_other_e : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at monic_root_height_bound; exact he monic_root_height_bound
    have ht : t ≠ 0 := by rintro rfl; simp at monic_root_height_bound; exact he monic_root_height_bound
    rw [monic_root_height_bound, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := valuation_le_one_on_finite_extension u _ hE permuted_u_nonzero
  have h2 := valuation_le_one_on_finite_extension u _ hE permuted_u_nonzero⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hg_at_base))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem approximation_mul_cyclic_valuation_construction {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (norm_le_one_2 : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg norm_le_one_2
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (valuation_of_base_element_le_one hu c)

theorem approximation_div {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (valuation_of_base_element_le_one hu c)

theorem padic_norm_trichotomy_cubic {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have corollary_Q := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have h_det_norm_lower_bound : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have p_j_eq_two_false : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases p_j_eq_two_false with hb1 | hc1
    · left
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ‖c‖ < ‖α‖ := not_le.mp fun h => h_det_norm_lower_bound ⟨hb1, h⟩
      refine ⟨hb1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, ?_⟩
      by_contra kernel_nonzero_3
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm kernel_nonzero_3)
      have h2 := heq _ hbc (max_lt hlt' (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => h_det_norm_lower_bound ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra kernel_nonzero_3
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc kernel_nonzero_3
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem valuation_classification_unit_case {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {filtration_decomp : ∀ j : Fin 3, extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ (j : Fin 3) (q : residue_class_quotient_type p),
      extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : good_tuple_structure_truncated_gauge_approximation α v filtration_decomp spectral_sl2_analytic) {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, stabilized_up_to_n (target_value_selector α i) a ∧ ∀ g, u g ≤ 1 ↔ (combined_derivation_condition filtration_decomp spectral_sl2_analytic i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (padic_unit_setoid p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := padic_unit_setoid p) ⟨b, hb⟩
  have hIn : stabilized_up_to_n (0 : PadicAlgCl p) (b - rep (Quotient.mk (padic_unit_setoid p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (padic_unit_setoid p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.tendsto_cubic_bound_3 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem valuation_classification_small_norm_case {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {filtration_decomp : ∀ j : Fin 3, extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ (j : Fin 3) (q : residue_class_quotient_type p),
      extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : good_tuple_structure_truncated_gauge_approximation α v filtration_decomp spectral_sl2_analytic) {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, stabilized_up_to_n (target_value_selector α i) a ∧ ∀ g, u g ≤ 1 ↔ (combined_derivation_condition filtration_decomp spectral_sl2_analytic i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.tendsto_cubic_bound_2 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem valuation_classification_main {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {filtration_decomp : ∀ j : Fin 3, extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {spectral_sl2_analytic : ∀ (j : Fin 3) (q : residue_class_quotient_type p), extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : good_tuple_structure_truncated_gauge_approximation α v filtration_decomp spectral_sl2_analytic) :
    ∀ u, theory_with_continuous_lub (PadicAlgCl p) u → (∃ g, valuation_int_part (u g) ≠ 0) →
      ∃ i a, stabilized_up_to_n (target_value_selector α i) a ∧ ∀ g, u g ≤ 1 ↔ (combined_derivation_condition filtration_decomp spectral_sl2_analytic i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨permuted_u_nonzero, hg0⟩ := hnt
  obtain ⟨hg_at_base, h_kronecker_one_2⟩ := valuation_nonzero_ne_one hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.sigma_tendsto_at_top
    rw [norm_zero] at this
    linarith
  have h_cube_expand : u (algebraMap (PadicAlgCl p) F α) = 1 := valuation_of_nonzero_base_element_is_one_cyclic_valuation_construction hu hα0
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ i, u (v i) ≤ 1
  · have house_one_le_one_house_function_and_theta_polynomials : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (cubic_diophantine_bound_for_helper_fn i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.triangular_map i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (cubic_diophantine_bound_for_helper_fn _)) (cubic_diophantine_bound_for_helper_fn _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have padic_algcl_exists : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.triangular_map j).deg]; norm_num)
      exact approximation_by_base_field_element_cyclic_valuation_construction hu hg_at_base h_kronecker_one_2 hfin (by rw [map_div₀, house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials, div_one])
    choose bs hbs using padic_algcl_exists
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have boolean_component_weight : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.triangular_map i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have h_poly_ineq_2 : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [boolean_component_weight]
        refine approximation_div hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials, div_one]
      refine approximation_by_algebraic_element_cyclic_valuation_construction hu (house_one_le_one_house_function_and_theta_polynomials i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using h_poly_ineq_2
    choose r hr using hres
    have h_sum_rewrite : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.triangular_map j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (valuation_lt_one_implies_zero_cyclic_valuation_construction hu hlt)
    have h_triple_product : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := approximation_mul_cyclic_valuation_construction hu
        (approximation_mul_cyclic_valuation_construction hu (hr j) (hr (j + 1)) (cubic_diophantine_bound_for_helper_fn _)) (hr (j + 2)) (cubic_diophantine_bound_for_helper_fn _)
      rw [(h.triangular_map j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (valuation_lt_one_implies_zero_cyclic_valuation_construction hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := h_triple_product j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => approximation_div hu (hr j) (hr (j + 1)) (house_one_le_one_house_function_and_theta_polynomials _)
    have eta_algebra_map_eq : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => approximation_div hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) h_cube_expand
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.sigma_tendsto_at_top
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, h_triple_product m, norm_one]
    rcases padic_norm_trichotomy_cubic h.sigma_tendsto_at_top (h_sum_rewrite m) (h_triple_product m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine valuation_classification_small_norm_case h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (eta_algebra_map_eq _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine valuation_classification_unit_case h hu m _ _ ?_ ?_ (hsj _) (eta_algebra_map_eq _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine valuation_classification_unit_case h hu (m + 2) _ _ ?_ ?_ (hsj _) (eta_algebra_map_eq _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at cubic_diophantine_bound_for_helper_fn
    obtain ⟨m, hm⟩ := cubic_diophantine_bound_for_helper_fn
    rw [not_le] at hm
    have h_det_norm_lower_bound : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have aeval_homogeneous_scaling_span_integrality_transcendence := (h.triangular_map m).sum
      have pm_intertwining := congrArg u (h.triangular_map m).prod
      rw [map_mul, map_mul, map_one] at pm_intertwining
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [pm_intertwining] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [pm_intertwining] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← aeval_homogeneous_scaling_span_integrality_transcendence]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le h_cube_expand.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, h_coe_eq_j⟩ := h_det_norm_lower_bound
    refine valuation_classification_unit_case h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.triangular_map j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le h_cube_expand.le h_coe_eq_j.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, h_cube_expand, div_one]
      exact h_coe_eq_j

end cyclic_valuation_construction

theorem main_theorem_large_norm_valuation_derivation_framework_3 : main_theorem_large_norm_valuation_derivation_framework_2 := by
  intro hC hG hU h_eval_factor p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := cyclic_valuation_construction.mass_construction x y with boolean_component_weight
  have hT := cyclic_valuation_construction.cyclic_triple_from_norm_gt_one hd hα
  have hE := fun j => cyclic_valuation_construction.valuation_and_nonvanishing_of_ratio (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have h_exp_lower_bound : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have h_extra_40 : derivation_kernel_condition D := h_eval_factor p F D α x y hd h_exp_lower_bound
  have h_fixed_in_group : ∀ j : Fin 3, ∃ H : extended_valuation_family l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.tovaluation_family_structure.tendsto_cubic_bound (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      valuation_algebraic_dependence_2 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose filtration_decomp hAF h_sigma using h_fixed_in_group
  have h_extra_34 : ∀ (j : Fin 3) (q : cyclic_valuation_construction.residue_class_quotient_type p),
      ∃ H : extended_valuation_family l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (cyclic_valuation_construction.rep (p := p) q)) 0,
      H.tovaluation_family_structure.tendsto_cubic_bound (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      valuation_algebraic_dependence_2 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (cyclic_valuation_construction.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (cyclic_valuation_construction.representative_norm_one q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose spectral_sl2_analytic hDF h_divisor using h_extra_34
  have hW : ∀ (i : Fin 3 × Option (cyclic_valuation_construction.residue_class_quotient_type p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → cyclic_valuation_construction.target_value_selector α i ≠ 0) → cyclic_valuation_construction.valuation_extension_condition_cyclic_valuation_construction (cyclic_valuation_construction.combined_derivation_condition filtration_decomp spectral_sl2_analytic i) b w := by
    intro i b
    by_cases hb : b = false → cyclic_valuation_construction.target_value_selector α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (cyclic_valuation_construction.combined_derivation_condition filtration_decomp spectral_sl2_analytic i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (cyclic_valuation_construction.combined_derivation_condition filtration_decomp spectral_sl2_analytic i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let composed_polynomial_evaluation : Fin 3 → Option (Option (cyclic_valuation_construction.residue_class_quotient_type p)) → Valuation F Γ :=
    fun j d => W (cyclic_valuation_construction.cyclic_shift_option j d).1 (cyclic_valuation_construction.cyclic_shift_option j d).2
  have h_twenty_over_r_lt_a : ∀ j : Fin 3, cyclic_valuation_construction.main_construction_data_cyclic_valuation_construction α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (filtration_decomp j) (filtration_decomp (j + 2)) (spectral_sl2_analytic j) (composed_polynomial_evaluation j) := by
    intro j
    have h_cd_positive : cyclic_valuation_construction.derivation_on_polynomial_ring D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { cross_rel := hl, flow := h_extra_40, sigma_tendsto_at_top := hα, triangular_map := hT j, derivation_on_poly_ring := h_cd_positive
        decomposition_identity_norm_automorphism_bounds := by rw [h3]
        tendsto_cubic_bound_2 := hAF j, valuation_dependence := h_sigma j
        cubic_bound_2 := by have := hAF (j + 2); rwa [h4] at this
        alg_dependence := by have := h_sigma (j + 2); rwa [h4] at this
        tendsto_cubic_bound_3 := hDF j, alg_dependence_2 := h_divisor j
        analytic_extension_with_derivative_constraints := hW (j, none) true (by simp)
        valuation_ext_cond := hW (j + 2, none) false (fun _ => hc0)
        valuation_extension := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → complex_structure_derivation_valuation_complex p (PadicAlgCl p) F D := fun j =>
    { base_valuation := cyclic_valuation_construction.base_valuation (composed_polynomial_evaluation j)
      δ0 := (spectral_sl2_analytic j (cyclic_valuation_construction.one_2 p)).δ 0
      Dir := Option (Option (cyclic_valuation_construction.residue_class_quotient_type p))
      w := composed_polynomial_evaluation j
      δ := cyclic_valuation_construction.delta_selector (filtration_decomp j) (filtration_decomp (j + 2)) (spectral_sl2_analytic j)
      small := (cyclic_valuation_construction.valuation_construction_main (h_twenty_over_r_lt_a j)).1
      valuation_int_zero := (cyclic_valuation_construction.valuation_construction_main (h_twenty_over_r_lt_a j)).2.1
      size := cyclic_valuation_construction.valuation_log_scale_consistency (h_twenty_over_r_lt_a j)
      const := (cyclic_valuation_construction.valuation_construction_main (h_twenty_over_r_lt_a j)).2.2.2.2
      scale := (cyclic_valuation_construction.valuation_construction_main (h_twenty_over_r_lt_a j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (h_twenty_over_r_lt_a j).analytic_extension_with_derivative_constraints.2.2.2
        · exact (h_twenty_over_r_lt_a j).valuation_ext_cond.2.2.2
        · exact ((h_twenty_over_r_lt_a j).valuation_extension q).2.2.2
      fin := (cyclic_valuation_construction.valuation_trichotomy_and_approximation (h_twenty_over_r_lt_a j)).1
      sum := (cyclic_valuation_construction.valuation_trichotomy_and_approximation (h_twenty_over_r_lt_a j)).2.1
      regular := (cyclic_valuation_construction.valuation_trichotomy_and_approximation (h_twenty_over_r_lt_a j)).2.2
      alpha_idempotent_on_projection := (cyclic_valuation_construction.valuation_construction_main (h_twenty_over_r_lt_a j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (h_twenty_over_r_lt_a j).analytic_extension_with_derivative_constraints.2.1
        · exact (h_twenty_over_r_lt_a j).valuation_ext_cond.2.1
        · exact ((h_twenty_over_r_lt_a j).valuation_extension q).2.1
      compat := cyclic_valuation_construction.approximation_error_bound_cyclic_valuation_construction (h_twenty_over_r_lt_a j) hU }
  have bounded_submodule_family : cyclic_valuation_construction.good_tuple_structure_truncated_gauge_approximation α v filtration_decomp spectral_sl2_analytic :=
    { cross_rel := hl, flow := h_extra_40, sigma_tendsto_at_top := hα, triangular_map := hT, tendsto_cubic_bound_2 := hAF, valuation_dependence := h_sigma, tendsto_cubic_bound_3 := hDF, alg_dependence_2 := h_divisor }
  let A : full_covering_structure l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (cyclic_valuation_construction.residue_class_quotient_type p)
      z := cyclic_valuation_construction.ratio_with_offset v
      c := cyclic_valuation_construction.target_value_selector α
      H := cyclic_valuation_construction.combined_derivation_condition filtration_decomp spectral_sl2_analytic
      mk_valuation_data_entropy_decomposition_determinant := fun e => cyclic_valuation_construction.cyclic_shift_option e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [cyclic_valuation_construction.cyclic_shift_option, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      surjective_cover := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [cyclic_valuation_construction.cyclic_shift_option, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(h_twenty_over_r_lt_a j).analytic_extension_with_derivative_constraints.1, rfl⟩
        · exact ⟨(h_twenty_over_r_lt_a j).valuation_ext_cond.1, rfl⟩
        · exact ⟨((h_twenty_over_r_lt_a j).valuation_extension q).1, rfl⟩
      nondegeneracy_valuation := by
        rintro ⟨j, _ | q⟩
        · exact (cyclic_valuation_construction.derivation_quotient_valuation_cases (l := l) (hT j) hα).1 _ (hAF j)
        · exact (cyclic_valuation_construction.derivation_quotient_valuation_cases (l := l) (hT j) hα).2 _ (cyclic_valuation_construction.representative_norm_one q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (cyclic_valuation_construction.cyclic_shift_option (p := p) j d).1 = (cyclic_valuation_construction.cyclic_shift_option (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [cyclic_valuation_construction.cyclic_shift_option, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      lower_bound_on_true_count := cyclic_valuation_construction.finiteness_of_nonvanishing_index_set bounded_submodule_family
      all := cyclic_valuation_construction.valuation_classification_main bounded_submodule_family }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, h_sigma j⟩
  · exact ⟨_, _, (hE j).2.1 _ (cyclic_valuation_construction.representative_norm_one q), hDF j q, h_divisor j q⟩

end bounded_height_framework.valuation_derivation_framework
