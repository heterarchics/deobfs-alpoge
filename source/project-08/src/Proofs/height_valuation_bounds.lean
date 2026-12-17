module
public import Proofs.derivation_matrix_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.height_valuation_derivations
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler


theorem matrix_determinant_nonzero_via_rank_condition {ν F : Type} [Fintype ν] [DecidableEq ν] [Field F]
    (A : Matrix ν ν F) (rk : ν → ℕ) (hoff : ∀ r j, j ≠ r → rk r ≤ rk j → A r j = 0)
    (hdiag : ∀ r, A r r ≠ 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hw0
  have key : ∀ n, ∀ r, rk r = n → w r = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro r hr
      have height_bound_bilinear := congrFun hw r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at height_bound_bilinear
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at height_bound_bilinear
      have h_prod_bound : ∑ j ∈ Finset.univ.erase r, A r j * w j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have iterated_ratio_eq_g : j ≠ r := Finset.ne_of_mem_erase hj
        by_cases hlt : rk j < n
        · rw [ih (rk j) hlt j rfl, mul_zero]
        · rw [hoff r j iterated_ratio_eq_g (by omega), zero_mul]
      rw [h_prod_bound, add_zero] at height_bound_bilinear
      exact (mul_eq_zero.mp height_bound_bilinear).resolve_left (hdiag r)
  funext r
  exact key _ r rfl

theorem derivative_nonvanishing_at_separable_root {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P₀ : F[X][X]} {t y : K} (h : entropy_axioms_full P₀ t y) :
    (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set E : IntermediateField F K := IntermediateField.adjoin F {t} with hE
  let cartan_element_bracket_action : E := ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
  let φ : F[X] →+* E := (Polynomial.aeval cartan_element_bracket_action : F[X] →ₐ[F] E).toRingHom
  have hcomp : (algebraMap E K).comp φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ, cartan_element_bracket_action]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have : aeval t f = 0 := by
      have := congrArg (algebraMap E K) hf
      rw [map_zero] at this
      rw [← this]
      exact (RingHom.congr_fun hcomp f).symm
    by_contra kernel_nonzero
    exact h.transcendental ⟨f, kernel_nonzero, this⟩
  set p : E[X] := P₀.map φ with hp
  have total_coeff_degree : p.natDegree = P₀.natDegree := Polynomial.natDegree_map_eq_of_injective hinj _
  have hfin : Module.finrank E K = P₀.natDegree := h.natDegree_eq.symm
  have : FiniteDimensional E K := Module.finite_of_finrank_pos (by rw [hfin]; exact h.natDegree_pos)
  have hint : IsIntegral E y := IsIntegral.of_finite E y
  have homogeneous_poly_deriv_at_zero : aeval y (derivative p) = 0 := by
    rw [hp, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h0
  have h_det_ne_zero_9 : derivative p ≠ 0 := by
    intro hz
    have := Polynomial.derivative_eq_zero.mp hz
    rw [total_coeff_degree] at this
    exact (Nat.pos_iff_ne_zero.mp h.natDegree_pos) this
  have hdvd := minpoly.dvd E y homogeneous_poly_deriv_at_zero
  have hle := Polynomial.natDegree_le_of_dvd hdvd h_det_ne_zero_9
  have hlt : (derivative p).natDegree < p.natDegree :=
    Polynomial.natDegree_derivative_lt (by rw [total_coeff_degree]; exact Nat.pos_iff_ne_zero.mp h.natDegree_pos)
  have htop : IntermediateField.adjoin E {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact h.adjoin_eq
  have exists_orthogonal_nilpotent_element : (minpoly E y).natDegree = Module.finrank E K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  omega

theorem finrank_positive_height_bounds_and_valuations_2 (L : Type) [Field L] [NumberField L] : (0 : ℝ) < finrank ℚ L := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg_heights_valuations_kahler_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrank_positive_height_bounds_and_valuations_2 F).le

theorem ht_mul_le_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (finrank_positive_height_bounds_and_valuations_2 F).le

theorem height_inv_eq_height_valuation_derivations_3 {F : Type} [Field F] [NumberField F] (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

theorem ht_add_le_log2_add {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ ht x + ht y + 1 := by
  have hd := finrank_positive_height_bounds_and_valuations_2 F
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  unfold ht
  calc Height.logHeight₁ (x + y) / (finrank ℚ F : ℝ)
      ≤ ((finrank ℚ F : ℝ) * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) /
          finrank ℚ F :=
        div_le_div_of_nonneg_right h hd.le
    _ = Height.logHeight₁ x / finrank ℚ F + Height.logHeight₁ y / finrank ℚ F + Real.log 2 := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hd.ne']; ring
    _ ≤ _ := by linarith

theorem height_zero_one {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 ∧ ht (1 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, Height.logHeight₁_one, zero_div]
  exact ⟨rfl, rfl⟩

theorem ht_le_log_bound {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [height_zero_one.1]
  | succ n ih =>
    have h := ht_add_le_log2_add (n : F) 1
    rw [height_zero_one.2] at h
    push_cast
    linarith

theorem height_nat_mul_le {F : Type} [Field F] [NumberField F] (n : ℕ) (x : F) :
    ht ((n : F) * x) ≤ n + ht x := by
  have := ht_mul_le_valuation_height_bounds_5 (n : F) x
  have := ht_le_log_bound (F := F) n
  linarith

theorem derivation_aeval_chain_rule_height_valuation_derivations_3 {k L ι : Type} [CommRing k] [CommRing L] [Algebra k L] [Fintype ι]
    (d : Derivation k L L) (w : ι → L) (q : MvPolynomial ι ℤ) :
    d (MvPolynomial.aeval w q) =
      ∑ l, MvPolynomial.aeval w (MvPolynomial.pderiv l q) * d (w l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C n =>
    have h : d ((n : ℤ) : L) = 0 := by
      rw [← zsmul_one, d.map_smul_of_tower, d.map_one_eq_zero, smul_zero]
    simp [h]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have e : ∀ l, MvPolynomial.aeval w (MvPolynomial.pderiv l (p * MvPolynomial.X i)) * d (w l) =
        w i * (MvPolynomial.aeval w (MvPolynomial.pderiv l p) * d (w l)) +
          (if l = i then MvPolynomial.aeval w p * d (w i) else 0) := by
      intro l
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : l = i
      · subst h; simp; ring
      · simp [h]; ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz]
    ring

theorem val_coe_eq_phi {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) (a : z.A) : z.val a = z.φ a := by
  simp [valuation_data_diophantine_approximation_framework_2.val]

theorem val_aeval_on_A {L F κ : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) (w : κ → L)
    (hw : ∀ k, w k ∈ z.A) (q : MvPolynomial κ ℤ) :
    MvPolynomial.aeval w q ∈ z.A ∧
      z.val (MvPolynomial.aeval w q) = MvPolynomial.aeval (fun k => z.val (w k)) q := by
  have F_a_relation : z.φ (MvPolynomial.aeval (fun k => (⟨w k, hw k⟩ : z.A)) q) =
      MvPolynomial.aeval (fun k => z.val (w k)) q := by
    have hf : (fun k => z.val (w k)) = fun k => z.φ ⟨w k, hw k⟩ :=
      funext fun k => val_coe_eq_phi z ⟨w k, hw k⟩
    rw [hf]
    induction q using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have key : MvPolynomial.aeval w q =
      ((MvPolynomial.aeval (fun k => (⟨w k, hw k⟩ : z.A)) q : z.A) : L) := by
    clear F_a_relation
    induction q using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, Subring.coe_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Subring.coe_mul]
  refine ⟨key ▸ Subtype.property _, ?_⟩
  rw [key, val_coe_eq_phi, F_a_relation]

theorem val_finite_sum_product {L F ι : Type} [Field L] [Field F] [Fintype ι] (z : valuation_data_diophantine_approximation_framework_2 L F)
    (a b : ι → L)
    (ha : ∀ l, a l ∈ z.A) (hb : ∀ l, b l ∈ z.A) :
    z.val (∑ l, a l * b l) = ∑ l, z.val (a l) * z.val (b l) := by
  have e : ∑ l, a l * b l = ((∑ l, (⟨a l, ha l⟩ : z.A) * ⟨b l, hb l⟩ : z.A) : L) := by
    simp
  rw [e, val_coe_eq_phi, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ← val_coe_eq_phi, ← val_coe_eq_phi]

theorem val_preserves_zero_one {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) :
    z.val 0 = 0 ∧ z.val 1 = 1 := by
  constructor
  · have := val_coe_eq_phi z 0
    simpa using this
  · have := val_coe_eq_phi z 1
    simpa using this

theorem implicit_function_jacobian_criterion {Z M ν L F : Type} [Finite Z] [Fintype M] [DecidableEq M] [Fintype ν]
    [DecidableEq ν] [Field L] [Field F] [Algebra F L] (z : valuation_data_diophantine_approximation_framework_2 L F)
    (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
    (c : Z → F) (W : M ⊕ ν → L) (d : M → Derivation F L L)
    (hc : ∀ j, algebraMap F L (c j) ∈ z.A ∧ z.val (algebraMap F L (c j)) = c j)
    (hW : ∀ l, W l ∈ z.A) (total_degree_le_n : ∀ s l, d s (W l) ∈ z.A)
    (h_generic : ∀ s t, d s (W (.inl t)) = if s = t then 1 else 0)
    (heq : ∀ i, MvPolynomial.aeval (Sum.elim (fun j => algebraMap F L (c j)) W) (ρ i) = 0)
    (det_bound_divisibility : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim c fun l => z.val (W l))
      (MvPolynomial.pderiv (.inr (.inr j)) (ρ i))).det ≠ 0) :
    implicit_point_condition ρ c (fun l => z.val (W l)) (fun s l => z.val (d s (W l))) := by
  have := Fintype.ofFinite Z
  set w : Z ⊕ M ⊕ ν → L := Sum.elim (fun j => algebraMap F L (c j)) W with h_w_def
  have h_w_ne_zero : ∀ k, w k ∈ z.A := by
    rintro (j | l)
    · exact (hc j).1
    · exact hW l
  have hwv : (fun k => z.val (w k)) = Sum.elim c fun l => z.val (W l) := by
    funext k
    rcases k with j | l
    · exact (hc j).2
    · rfl
  have complex_sign_to_zmod2 : ∀ q : MvPolynomial (Z ⊕ M ⊕ ν) ℤ,
      z.val (MvPolynomial.aeval w q) = MvPolynomial.aeval (Sum.elim c fun l => z.val (W l)) q := by
    intro q
    rw [(val_aeval_on_A z w h_w_ne_zero q).2, hwv]
  refine ⟨fun i => ?_, det_bound_divisibility, fun s t => ?_, fun s i => ?_⟩
  · rw [← complex_sign_to_zmod2, heq i, (val_preserves_zero_one z).1]
  · change z.val (d s (W (.inl t))) = _
    rw [h_generic s t]
    split_ifs
    · exact (val_preserves_zero_one z).2
    · exact (val_preserves_zero_one z).1
  · have h0 := derivation_aeval_chain_rule_height_valuation_derivations_3 (d s) w (ρ i)
    rw [heq i, map_zero, Fintype.sum_sum_type] at h0
    have morphism_evaluation_at_points : ∑ j : Z, MvPolynomial.aeval w (MvPolynomial.pderiv (Sum.inl j) (ρ i)) *
        d s (w (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [w, Derivation.map_algebraMap]
    rw [morphism_evaluation_at_points, zero_add] at h0
    have h1 := congrArg z.val h0
    rw [(val_preserves_zero_one z).1,
      val_finite_sum_product z (fun l => MvPolynomial.aeval w (MvPolynomial.pderiv (Sum.inr l) (ρ i)))
        (fun l => d s (w (Sum.inr l))) (fun l => (val_aeval_on_A z w h_w_ne_zero _).1) (fun l => total_degree_le_n s l)] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [complex_sign_to_zmod2, mul_comm]
    rfl

theorem aeval_univ_poly_sum {F R : Type} [Field F] [CommRing R] [Algebra F R] (B : F[X]) (g : ℕ)
    (h : B.natDegree ≤ g) (T : R) :
    ∑ b : Fin (g + 1), algebraMap F R (B.coeff b) * T ^ (b : ℕ) = aeval T B := by
  rw [aeval_eq_sum_range' (n := g + 1) (by omega),
    ← Fin.sum_univ_eq_sum_range (fun b => B.coeff b • T ^ b)]
  simp [Algebra.smul_def]

theorem bivariate_poly_eval2_sum {F R : Type} [Field F] [CommRing R] [Algebra F R] (P₀ : F[X][X]) (g : ℕ)
    (h : bounded_bivariate_polynomial P₀ g) (T Y : R) :
    ∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1),
      algebraMap F R ((P₀.coeff index_map_fin2_to_fin7.1).coeff index_map_fin2_to_fin7.2) * T ^ (index_map_fin2_to_fin7.2 : ℕ) * Y ^ (index_map_fin2_to_fin7.1 : ℕ) =
        P₀.eval₂ (aeval T : F[X] →ₐ[F] R).toRingHom Y := by
  rw [Fintype.sum_prod_type, eval₂_eq_sum_range' _ (n := g + 1) (by have := h.1; omega),
    ← Fin.sum_univ_eq_sum_range
      (fun a => (aeval T : F[X] →ₐ[F] R).toRingHom (P₀.coeff a) * Y ^ a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_univ_poly_sum _ g (h.2 a) T,
    Finset.sum_mul]

theorem derivative_degree_bound_coefficient {F : Type} [Field F] (P₀ : F[X][X]) (g : ℕ) (h : bounded_bivariate_polynomial P₀ g) :
    bounded_bivariate_polynomial (derivative P₀) g ∧ ∀ a b, ((derivative P₀).coeff a).coeff b =
      ((P₀.coeff (a + 1)).coeff b) * ((a + 1 : ℕ) : F) := by
  have hc : ∀ a, (derivative P₀).coeff a = P₀.coeff (a + 1) * C ((a + 1 : ℕ) : F) := by
    intro a
    rw [coeff_derivative]
    congr 1
    simp
  refine ⟨⟨(natDegree_derivative_le P₀).trans (by have := h.1; omega), fun i => ?_⟩,
    fun a b => ?_⟩
  · rw [hc]
    exact (natDegree_mul_C_le _ _).trans (h.2 _)
  · rw [hc, coeff_mul_C]

theorem derivative_bivariate_eval2_sum {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (P₀ : F[X][X]) (g : ℕ) (h : bounded_bivariate_polynomial P₀ g) (T Y : R) :
    ∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1), algebraMap F R ((P₀.coeff index_map_fin2_to_fin7.1).coeff index_map_fin2_to_fin7.2) *
      T ^ (index_map_fin2_to_fin7.2 : ℕ) * (((index_map_fin2_to_fin7.1 : ℕ) : R) * Y ^ ((index_map_fin2_to_fin7.1 : ℕ) - 1)) =
        (derivative P₀).eval₂ (aeval T : F[X] →ₐ[F] R).toRingHom Y := by
  have hd := derivative_degree_bound_coefficient P₀ g h
  rw [Fintype.sum_prod_type, eval₂_eq_sum_range' _ (n := g + 1) (by have := hd.1.1; omega)]
  have hl : ∀ a : Fin (g + 1), ∑ b : Fin (g + 1), algebraMap F R ((P₀.coeff a).coeff b) *
      T ^ (b : ℕ) * (((a : ℕ) : R) * Y ^ ((a : ℕ) - 1)) =
        aeval T (P₀.coeff a) * (((a : ℕ) : R) * Y ^ ((a : ℕ) - 1)) := by
    intro a
    rw [← aeval_univ_poly_sum _ g (h.2 a) T, Finset.sum_mul]
  simp_rw [hl]
  rw [Fin.sum_univ_eq_sum_range (fun a => aeval T (P₀.coeff a) * (((a : ℕ) : R) * Y ^ (a - 1))),
    Finset.sum_range_succ', Finset.sum_range_succ]
  have htop : P₀.coeff (g + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)
  simp only [coeff_derivative, htop, zero_mul, map_zero, add_zero, Nat.cast_zero, zero_mul,
    mul_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_natCast, map_one,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem aeval_univ_poly_sum_repeat {F R : Type} [Field F] [CommRing R] [Algebra F R] (B : F[X]) (g : ℕ)
    (h : B.natDegree ≤ g) (T : R) :
    ∑ b : Fin (g + 1), algebraMap F R (B.coeff b) * T ^ (b : ℕ) = aeval T B :=
  aeval_univ_poly_sum B g h T

theorem encard_union_bound_height_valuation_derivations_3 {α ι : Type} [Fintype ι] (s : ι → Set α) (n : ℕ∞)
    (h : ∀ i, (s i).encard ≤ n) :
    (⋃ i, s i).encard ≤ Fintype.card ι * n := by
  classical
  have key : ∀ t : Finset ι, (⋃ i ∈ t, s i).encard ≤ t.card * n := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
      calc (s a ∪ ⋃ i ∈ t, s i).encard ≤ (s a).encard + (⋃ i ∈ t, s i).encard :=
            Set.encard_union_le _ _
        _ ≤ n + t.card * n := add_le_add (h a) ih
        _ = ((t.card + 1 : ℕ) : ℕ∞) * n := by push_cast; ring
  simpa using key Finset.univ

theorem val_mul_on_A_heights_valuations_kahler {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  simp only [ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem nonneg_approximation_height_valuation {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ bounded_level_bound P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _

theorem coeff_height_le_bound {F : Type} [Field F] [NumberField F] (P : F[X][X]) (i j : ℕ) :
    ht ((P.coeff i).coeff j) ≤ bounded_level_bound P := by
  by_cases hi : P.coeff i = 0
  · rw [hi, Polynomial.coeff_zero, (height_zero_one).1]; exact nonneg_approximation_height_valuation P
  by_cases hj : (P.coeff i).coeff j = 0
  · rw [hj, (height_zero_one).1]; exact nonneg_approximation_height_valuation P
  exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
    (fun _ _ => ht_nonneg_heights_valuations_kahler_3 _) (Polynomial.mem_support_iff.mpr hj)) (Finset.single_le_sum
      (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _) (Polynomial.mem_support_iff.mpr hi))

theorem iterate_growth_bounds_height_valuation_derivations_3 (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    g ≤ G^[3] g ∧ G g ≤ G^[3] g ∧ 10 ^ 9 ≤ G^[3] g ∧ (G^[3] g) ^ 8 ≤ G^[40] g := by
  obtain ⟨-, -, -, h4, h5, reduction_coordinate_height_dichotomy, -⟩ := h_alg_indep_basis G hG
  have hT := reduction_coordinate_height_dichotomy g
  refine ⟨h4 0 3 g g (by norm_num) le_rfl, h4 1 3 g g (by norm_num) le_rfl, hT, ?_⟩
  set T := G^[3] g with ht_def
  have z_sub_x_ne_zero : 8 ≤ T := le_trans (by norm_num) hT
  calc T ^ 8 ≤ T ^ T := Nat.pow_le_pow_right (by omega) z_sub_x_ne_zero
    _ ≤ G^[3 + 1] g := (h5 3 g T T le_rfl le_rfl).2.2.1
    _ ≤ G^[40] g := h4 4 40 g g (by norm_num) le_rfl

theorem poly_bound_by_power (m T : ℕ) (hm : m ≤ T) (hT : 10 ^ 9 ≤ T) : 100 * (m + 2) ^ 5 ≤ T ^ 8 := by
  have h3 : 3200 ≤ T ^ 3 := le_trans (le_trans (by norm_num) hT) (Nat.le_self_pow (by norm_num) T)
  calc 100 * (m + 2) ^ 5 ≤ 100 * (2 * T) ^ 5 := by gcongr; omega
    _ = 3200 * T ^ 5 := by ring
    _ ≤ T ^ 3 * T ^ 5 := by gcongr
    _ = T ^ 8 := by ring

theorem sum_bound_by_product {M φ U : Type} [Fintype M] [Fintype φ] [Fintype U] (g Gg : ℕ) (H : ℝ)
    (hM : Fintype.card M ≤ g) (hφ : Fintype.card φ ≤ g) (hU : Fintype.card U ≤ g) (hH : 0 ≤ H)
    (cylinder_indicator eval_mv_poly_map : M → ℝ) (phi_equiv_frame : M × φ → ℝ) (exists_derivative_operator : U → ℝ) (het : ∀ i, 0 ≤ cylinder_indicator i) (h_vanishing_3 : ∀ i, 0 ≤ eval_mv_poly_map i)
    (hΦ : ∀ p, phi_equiv_frame p ≤ Gg * (1 + H + (cylinder_indicator p.1 + eval_mv_poly_map p.1)))
    (hu : ∀ u, exists_derivative_operator u ≤ 2 * (g * (1 + ∑ p, phi_equiv_frame p))) :
    ∑ i, cylinder_indicator i + (0 + (∑ i, eval_mv_poly_map i + (∑ p, phi_equiv_frame p + ∑ u, exists_derivative_operator u))) ≤
      ((1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) : ℕ) : ℝ) * (1 + H + ∑ i, (cylinder_indicator i + eval_mv_poly_map i)) := by
  set E := ∑ i, (cylinder_indicator i + eval_mv_poly_map i) with hE
  have h_e_eq_zero : 0 ≤ E := Finset.sum_nonneg fun i _ => add_nonneg (het i) (h_vanishing_3 i)
  have hR : 1 ≤ 1 + H + E := by linarith
  have hsplit : ∑ i, cylinder_indicator i + ∑ i, eval_mv_poly_map i = E := by rw [hE, Finset.sum_add_distrib]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_thousand_le : (0 : ℝ) ≤ Gg := Nat.cast_nonneg Gg
  have r_nonneg : 0 ≤ 1 + H + E := by linarith
  have diagonalize_cover_result : ∀ p, phi_equiv_frame p ≤ Gg * (1 + H + E) := by
    intro p
    have : cylinder_indicator p.1 + eval_mv_poly_map p.1 ≤ E := Finset.single_le_sum (f := fun i => cylinder_indicator i + eval_mv_poly_map i)
      (fun i _ => add_nonneg (het i) (h_vanishing_3 i)) (Finset.mem_univ p.1)
    calc phi_equiv_frame p ≤ Gg * (1 + H + (cylinder_indicator p.1 + eval_mv_poly_map p.1)) := hΦ p
      _ ≤ Gg * (1 + H + E) := by gcongr
  have h_card_bound : ((Fintype.card (M × φ) : ℕ) : ℝ) ≤ g * g := by
    rw [Fintype.card_prod]; push_cast
    exact mul_le_mul (by exact_mod_cast hM) (by exact_mod_cast hφ) (Nat.cast_nonneg _) hg
  have h_sum_bound_5 : ∑ p, phi_equiv_frame p ≤ g * g * Gg * (1 + H + E) := by
    calc ∑ p, phi_equiv_frame p ≤ ∑ _p : M × φ, Gg * (1 + H + E) := Finset.sum_le_sum fun p _ => diagonalize_cover_result p
      _ = (Fintype.card (M × φ) : ℝ) * (Gg * (1 + H + E)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (g * g) * (Gg * (1 + H + E)) := by gcongr
      _ = g * g * Gg * (1 + H + E) := by ring
  have hu' : ∀ u, exists_derivative_operator u ≤ 2 * g * (1 + g * g * Gg) * (1 + H + E) := by
    intro u
    have h1 : 2 * (g * (1 + ∑ p, phi_equiv_frame p)) ≤ 2 * (g * (1 + g * g * Gg * (1 + H + E))) := by gcongr
    have h2 : (2 * g : ℝ) * 1 ≤ 2 * g * (1 + H + E) := mul_le_mul_of_nonneg_left hR (by positivity)
    nlinarith [hu u]
  have h_sum_eq : ∑ u, exists_derivative_operator u ≤ g * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
    calc ∑ u, exists_derivative_operator u ≤ ∑ _u : U, 2 * g * (1 + g * g * Gg) * (1 + H + E) :=
          Finset.sum_le_sum fun u _ => hu' u
      _ = (Fintype.card U : ℝ) * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
          gcongr
  have hcast : ((1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) : ℕ) : ℝ) =
      1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) := by push_cast; ring
  rw [hcast]
  have h_e_bounded : E ≤ 1 + H + E := by linarith
  nlinarith [hsplit, h_sum_bound_5, h_sum_eq, h_e_bounded]

theorem height_bound_chain_height_valuation_derivations_3 (g Gg T a b c d N : ℕ) (habcd : a + b + c + d ≤ g) (h_cutoff_estimate : g ≤ T) (subordinate_pair_2 : Gg ≤ T)
    (hT : 10 ^ 9 ≤ T) (hN : T ^ 8 ≤ N) :
    (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d + a + (a + a * b + c + 1) ≤ N ∧
    3 * (g + 2) ^ 2 ≤ N ∧ Gg + Gg + b * (Gg + Gg) ≤ N ∧ c + c ≤ N ∧ g ≤ N ∧
    1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) ≤ N ∧
    (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d ≤ N := by
  have hP := poly_bound_by_power T T le_rfl hT
  have ha : a ≤ T := by omega
  have hb : b ≤ T := by omega
  have hc : c ≤ T := by omega
  have hd : d ≤ T := by omega
  have hQ : 100 * (T + 2) ^ 5 ≤ N := hP.trans hN
  have bounded_height_and_index_main_implication : (T + 2) ^ 5 = T ^ 5 + 10 * T ^ 4 + 40 * T ^ 3 + 80 * T ^ 2 + 80 * T + 32 := by ring
  have h1 : (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d + a +
      (a + a * b + c + 1) ≤
      (T + 1) * (T + 1) + T * ((T + 1) * (T + 1)) + T * (T + 1) + T + T + (T + T * T + T + 1) := by
    gcongr
  have h2 : 3 * (g + 2) ^ 2 ≤ 3 * (T + 2) ^ 2 := by gcongr
  have h3 : Gg + Gg + b * (Gg + Gg) ≤ T + T + T * (T + T) := by gcongr
  have reduction_coordinate_height_dichotomy : 1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) ≤
      1 + T * T * T + 2 * T * T * (1 + T * T * T) := by
    gcongr
  have h7 : (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d ≤
      (T + 1) * (T + 1) + T * ((T + 1) * (T + 1)) + T * (T + 1) + T := by gcongr
  have n1 := Nat.zero_le T
  have shift_two := Nat.zero_le (T ^ 2)
  have degree_triple := Nat.zero_le (T ^ 3)
  have square_cubic_bound := Nat.zero_le (T ^ 4)
  have triple_product_cubic_bound := Nat.zero_le (T ^ 5)
  have product_bound_cubic_analytic_iteration_bounds := Nat.zero_le (T ^ 6)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h1.trans (le_trans ?_ hQ); rw [bounded_height_and_index_main_implication]; ring_nf; linarith
  · refine h2.trans (le_trans ?_ hQ); rw [bounded_height_and_index_main_implication]; ring_nf; linarith
  · refine h3.trans (le_trans ?_ hQ); rw [bounded_height_and_index_main_implication]; ring_nf; linarith
  · refine le_trans ?_ hQ; rw [bounded_height_and_index_main_implication]; linarith
  · refine le_trans ?_ hQ; rw [bounded_height_and_index_main_implication]; linarith
  · refine reduction_coordinate_height_dichotomy.trans (le_trans ?_ hQ); rw [bounded_height_and_index_main_implication]; ring_nf; linarith
  · refine h7.trans (le_trans ?_ hQ); rw [bounded_height_and_index_main_implication]; ring_nf; linarith

theorem map_total_degree_leq {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

end valuation_height_bounds_4.heights_valuations_kahler.height_valuation_derivations
