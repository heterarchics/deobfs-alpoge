module
public import Proofs.germ_approximation_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Fintype (card)
open bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

private def pair_matrix {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (t k) / t k

private def corrected_derivations {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (i : Fin r) : Derivation ℚ K K :=
  ∑ b, (pair_matrix v t)⁻¹ i b • v b

private theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {K ι : Type} [Field K] [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (g : K) : (∑ b ∈ s, D b) g = ∑ b ∈ s, D b g := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) D s) g
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]

private theorem nonzero_determinant_implies_nonzero_entries {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : wronskian_determinant_diophantine_approximation_framework_2_2 v t ≠ 0) (k : Fin r) : t k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem wronskian_diag_eval {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : wronskian_determinant_diophantine_approximation_framework_2_2 v t ≠ 0) (i k : Fin r) :
    corrected_derivations v t i (t k) = if i = k then t k else 0 := by
  have det_bound_divisibility : IsUnit (pair_matrix v t).det := isUnit_iff_ne_zero.mpr h
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul _ det_bound_divisibility) i) k
  have hk := nonzero_determinant_implies_nonzero_entries v t h k
  have : corrected_derivations v t i (t k) = ((pair_matrix v t)⁻¹ * pair_matrix v t) i k * t k := by
    rw [corrected_derivations, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [pair_matrix, mul_assoc, div_mul_cancel₀ _ hk]
  rw [this, hm, Matrix.one_apply]
  split_ifs <;> simp

private theorem wronskian_killed_element {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (g : K) (hg : ∀ i, v i g = 0) (i : Fin r) : corrected_derivations v t i g = 0 := by
  rw [corrected_derivations, sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
  simp [hg]

private theorem subst_commutes_with_algebra_map_height_bound_roth_theorem {K Ω π κ : Type} [Field K] [Field Ω] [Algebra K Ω] (p : π → K)
    (G : MvPolynomial (π ⊕ κ) ℤ) :
    subst (algebraMap K Ω ∘ p) G = MvPolynomial.map (algebraMap K Ω) (subst p G) := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP]; rcases i with i | i <;> simp

private theorem algebraic_independence_preserved_under_algebra_map {K Ω γ κ ι : Type} [Field K] [Field Ω] [Algebra K Ω] (a : ℕ)
    (y : γ → K) (t : κ → K) (ξ : ι → K) (h : separated_polynomial_existence a y t ξ) :
    separated_polynomial_existence a (algebraMap K Ω ∘ y) (algebraMap K Ω ∘ t) (algebraMap K Ω ∘ ξ) := by
  intro l
  obtain ⟨G, hb, kernel_nonzero, h0⟩ := h l
  refine ⟨G, hb, ?_, ?_⟩
  · rw [subst_commutes_with_algebra_map_height_bound_roth_theorem]
    exact fun h' => kernel_nonzero ((MvPolynomial.map_injective _ (algebraMap K Ω).injective)
      (by simpa using h'))
  · have : (Sum.elim (algebraMap K Ω ∘ y) fun o : Option κ => o.elim ((algebraMap K Ω ∘ ξ) l)
        (algebraMap K Ω ∘ t)) = algebraMap K Ω ∘ Sum.elim y fun o : Option κ => o.elim (ξ l) t := by
      funext x
      rcases x with x | _ | x <;> rfl
    rw [this, MvPolynomial.aeval_algebraMap_apply, h0, map_zero]

private theorem main_derivation_extension_theorem (h_t_mem_invariant : multivariate_noetherian_approximation) (hlift : main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2)
    {K γ ι : Type} [Field K] [CharZero K] [Fintype ι] (r a : ℕ) (y : γ → K) (ξ : ι → K)
    (I : Fin r → ι) (v : Fin r → Derivation ℚ K K) (hι : card ι ≤ a) (hy : ∀ i k, v i (y k) = 0)
    (det_ratio_eq : wronskian_determinant_diophantine_approximation_framework_2_2 v (ξ ∘ I) ≠ 0) (halg : separated_polynomial_existence a y (ξ ∘ I) ξ) :
    ∃ (S : Finset (MvPolynomial γ ℤ))
      (v' : Fin r → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
      S.card ≤ tower_exponent_bound_height_bound_roth_theorem r a ∧ (∀ s ∈ S, bounded_height_number_field_structure (tower_exponent_bound_height_bound_roth_theorem r a) s) ∧
      (∀ i g, v' i (algebraMap K (AlgebraicClosure K) g) =
        algebraMap K (AlgebraicClosure K) (corrected_derivations v (ξ ∘ I) i g)) ∧
      ∀ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : valuation_subring_structure O (tower_exponent_bound_height_bound_roth_theorem r a))
        (D : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
        (∀ P, bounded_height_number_field_structure (tower_exponent_bound_height_bound_roth_theorem r a) P →
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P = 0 ∨
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P ∈ 𝒲.H) →
        (∀ s ∈ S, 𝒲.witt_congruence_pair D (MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ y) s)) →
        ∃ c : Fin r → AlgebraicClosure K, ∀ l,
          𝒲.witt_congruence_pair (D + ∑ i, c i • v' i) (algebraMap K (AlgebraicClosure K) (ξ l)) := by
  choose v' hv' using fun i => hlift K (corrected_derivations v (ξ ∘ I) i)
  have h_matrix_identity_2 : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I) k) = 0 ↔ i ≠ k := by
    intro i k
    simp only [Function.comp_apply, hv']
    have := wronskian_diag_eval v (ξ ∘ I) det_ratio_eq i k
    simp only [Function.comp_apply] at this
    rw [this]
    have hk := nonzero_determinant_implies_nonzero_entries v (ξ ∘ I) det_ratio_eq k
    simp only [Function.comp_apply] at hk
    split_ifs with h <;> simp [h, hk]
  have h_forall_b_y : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ y) k) = 0 := by
    intro i k
    simp only [Function.comp_apply, hv', wronskian_killed_element v (ξ ∘ I) (y k) (fun b => hy b k),
      map_zero]
  obtain ⟨S, hcard, hb, hS⟩ := h_t_mem_invariant (AlgebraicClosure K) γ ι r a
    (algebraMap K (AlgebraicClosure K) ∘ y) (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)
    (algebraMap K (AlgebraicClosure K) ∘ ξ) v' hι h_matrix_identity_2 h_forall_b_y
    (algebraic_independence_preserved_under_algebra_map a y (ξ ∘ I) ξ halg)
  exact ⟨S, v', hcard, hb, hv', fun O 𝒲 D h1 h2 => hS O 𝒲 D h1 h2⟩

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs ≤
      ∑ e ∈ P.support, (P.coeff e).natAbs + ∑ e ∈ Q.support, (Q.coeff e).natAbs := by
  classical
  calc ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs
      ≤ ∑ e ∈ P.support ∪ Q.support, ((P + Q).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ e ∈ P.support ∪ Q.support, ((P.coeff e).natAbs + (Q.coeff e).natAbs) :=
        Finset.sum_le_sum fun e _ => by
          have : (P + Q).coeff e = P.coeff e + Q.coeff e := by simp
          rw [this]
          exact Int.natAbs_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm

private theorem linear_polynomial_bounded_coeff {σ : Type} (g : ℕ) (hg : 1 ≤ g) (k : σ) (m : ℤ)
    (hm : m.natAbs ≤ 1) :
    bounded_height_number_field_structure g (MvPolynomial.X k + MvPolynomial.C m) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans ?_, (mvpoly_coeff_sum_triangle _ _).trans ?_⟩
  · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simpa using hg
  · have h1 : ∑ e ∈ (MvPolynomial.X k : MvPolynomial σ ℤ).support,
        ((MvPolynomial.X k : MvPolynomial σ ℤ).coeff e).natAbs = 1 := by
      simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
    have h2 : ∑ e ∈ (MvPolynomial.C m : MvPolynomial σ ℤ).support,
        ((MvPolynomial.C m : MvPolynomial σ ℤ).coeff e).natAbs ≤ 1 := by
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · rw [MvPolynomial.support_C, ite_eq_right_of_eq_false _ _ (eq_false h), Finset.sum_singleton,
          MvPolynomial.coeff_zero_C]
        exact hm
    have h3 : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    omega

private theorem valuation_add_integer {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {f : K}
    (hf : f ∈ z.A) (m : ℤ) : z.val (f + m) = z.val f + m := by
  have hfm : f + m ∈ z.A := add_mem hf (intCast_mem z.A m)
  unfold pointed_stalk_hom.val
  rw [dite_eq_left hfm, dite_eq_left hf]
  have : (⟨f + m, hfm⟩ : z.A) = ⟨f, hf⟩ + (m : z.A) := by ext; simp
  rw [this, map_add, map_intCast]

private theorem multivariate_poly_bound_transfer {σ : Type} {g b X : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (hgb : g ≤ b) (hX : 2 ≤ X) : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b P := by
  refine ⟨hP.1.trans hgb, ?_⟩
  calc bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ 2 ^ g := hP.2
    _ ≤ X ^ g := Nat.pow_le_pow_left hX g
    _ ≤ X ^ b := Nat.pow_le_pow_right (by omega) hgb

private theorem germ_linear_independence_extension {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hreg : germ_closure_properties_height_bound_roth_theorem_2)
    {γ β : Type} [Fintype γ] [Finite β] (a' X L g : ℕ) (y : γ → 𝒢.K)
    (u : β → Derivation ℚ 𝒢.K 𝒢.K) (S : Finset (MvPolynomial γ ℤ)) (hg : 1 ≤ g) (g_in_closure : g ≤ size L)
    (h_n : card γ ≤ g) (h_card_gamma : card γ ≤ 2 ^ a') (hs : 𝒢.s ≤ a') (ha : a' ≤ L) (hX : 2 ≤ X)
    (hS : S.card ≤ g) (h_exists_bound : ∀ s ∈ S, bounded_height_number_field_structure g s)
    (hy : ∀ k, 𝒢.is_wth_power_form X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c)
    (complex_sign_to_zmod2 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0)
    (hli : LinearIndependent F (𝒢.row_at_label u y).row) :
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), (∀ l, bounded_height_number_field_structure g (τ l)) ∧
      𝒢.lifting_hypotheses (2 * g) X (L + threshold_power a' 1) (fun l => MvPolynomial.aeval y (τ l)) ∧
      LinearIndependent F (𝒢.row_at_label u fun l => MvPolynomial.aeval y (τ l)).row ∧
      (∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → ∃ l, τ l = s) ∧
      ∀ k, ∃ l, ∃ m : ℤ, MvPolynomial.aeval y (τ l) = y k + m := by
  classical
  let m : γ → ℤ := fun k => if 𝒢.z.val (y k) = 0 then 1 else 0
  let T : Finset (MvPolynomial γ ℤ) := S.filter (fun s => MvPolynomial.aeval y s ≠ 0) ∪
    Finset.univ.image fun k => MvPolynomial.X k + MvPolynomial.C (m k)
  have hshift : ∀ k, MvPolynomial.X k + MvPolynomial.C (m k) ∈ T := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hT : ∀ P ∈ T, bounded_height_number_field_structure g P ∧ 𝒢.z.val (MvPolynomial.aeval y P) ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨h_weighted_homog_sum, kernel_nonzero⟩ := Finset.mem_filter.mp h
      exact ⟨h_exists_bound P h_weighted_homog_sum, complex_sign_to_zmod2 P h_weighted_homog_sum kernel_nonzero⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      refine ⟨linear_polynomial_bounded_coeff g hg k (m k) (by simp only [m]; split_ifs <;> simp), ?_⟩
      rw [show MvPolynomial.aeval y (MvPolynomial.X k + MvPolynomial.C (m k)) = y k + (m k : 𝒢.K) by
        simp, valuation_add_integer 𝒢.z (hy k).1.1 (m k)]
      simp only [m]
      split_ifs with h0
      · simp [h0]
      · simpa using h0
  have hmem : ∀ l, (T.equivFin.symm l : MvPolynomial γ ℤ) ∈ T := fun l => (T.equivFin.symm l).2
  refine ⟨T.card, fun l => (T.equivFin.symm l : MvPolynomial γ ℤ), fun l => (hT _ (hmem l)).1,
    ⟨?_, fun l => ⟨?_, (hT _ (hmem l)).2⟩⟩, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, two_mul]
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_filter_le _ _).trans hS)
      (Finset.card_image_le.trans ?_))
    simpa using h_n
  · exact (hreg F 𝒢 a' X L).2.2.2.1 γ y _ hs ha hX h_card_gamma (fun k => (hy k).1)
      (multivariate_poly_bound_transfer (hT _ (hmem l)).1 g_in_closure hX)
  · cases nonempty_fintype β
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine (Fintype.linearIndependent_iff.mp hli) c ?_
    funext k
    have h := congrFun hc (T.equivFin ⟨_, hshift k⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h ⊢
    simpa [Germ.row_at_label, Matrix.row, map_intCast] using h
  · intro s hs kernel_nonzero
    exact ⟨T.equivFin ⟨s, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, kernel_nonzero⟩)⟩, by simp⟩
  · intro k
    exact ⟨T.equivFin ⟨_, hshift k⟩, m k, by simp⟩

private theorem property_monotone_in_b {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ}
    (h : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b P) (hb : b ≤ b') (hX : 1 ≤ X) : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem L_le_size_L (L : ℕ) : L ≤ size L :=
  ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self)).le

private theorem tower_step_inequality_height_bound_roth_theorem (a : ℕ) : threshold_power a 1 + threshold_power a 0 ≤ threshold_power a 6 := by
  unfold threshold_power
  have hx : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = x at hx ⊢
  have h5 : 2 ≤ x ^ 5 := hx.trans (Nat.le_self_pow (by norm_num) _)
  calc x ^ 1 + x ^ 0 = x + 1 := by rw [pow_one, pow_zero]
    _ ≤ x * 2 := by omega
    _ ≤ x * x ^ 5 := Nat.mul_le_mul_left _ h5
    _ = x ^ 6 := by ring

private theorem germ_order_reduction {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L 6) :
    𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 1) 0 := by
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH h_j_bound_5 => h.2.2.2 H hH ?_⟩
  refine property_monotone_in_b h_j_bound_5 (size_monotone_inductive_step_arithmetic ?_) (by have := h.2.2.1; omega)
  have := tower_step_inequality_height_bound_roth_theorem a
  omega

private theorem bound_at_least_a (r a : ℕ) : a ≤ tower_exponent_bound_height_bound_roth_theorem r a := by
  unfold tower_exponent_bound_height_bound_roth_theorem
  refine (Nat.lt_pow_succ_log_self (by norm_num) a).le.trans (Nat.pow_le_pow_right two_pos ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem derivation_valuation_congruence {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}
    (𝒲 : valuation_subring_structure O n) {D D' : Derivation ℚ Ω Ω} {x : Ω} (h : D x = D' x) (hD : 𝒲.witt_congruence_pair D x) :
    𝒲.witt_congruence_pair D' x := by
  unfold valuation_subring_structure.witt_congruence_pair at hD ⊢
  rwa [← h]

private theorem aeval_commutes_with_algebra_map_height_bound_roth_theorem {K σ : Type} [Field K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ x) P =
      algebraMap K (AlgebraicClosure K) (MvPolynomial.aeval x P) :=
  MvPolynomial.aeval_algebraMap_apply _ _ _

theorem germ_existence_from_axioms_height_bound_roth_theorem_3 : germ_existence_from_axioms_height_bound_roth_theorem_2 := by
  intro hlift hreg _ _ h_t_mem_invariant F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h_set_eq_singleton
  obtain ⟨hsq, -, h_val_compat_4, hξ, -, hγ, hy, -, hvy, det_ratio_eq, hli, halg⟩ := h_set_eq_singleton
  have h_sum_le_tower : a ≤ tower_exponent_bound_height_bound_roth_theorem r a := bound_at_least_a r a
  have hg1 : 1 ≤ tower_exponent_bound_height_bound_roth_theorem r a := Nat.one_le_two_pow
  have hgg : tower_exponent_bound_height_bound_roth_theorem r a ≤ a' := (Nat.le_self_pow two_ne_zero _).trans hsq
  have h_germ_reduction := germ_order_reduction 𝒢 h_val_compat_4
  obtain ⟨hs, h_a_le_l, hX, -⟩ := h_val_compat_4
  have g_in_closure : tower_exponent_bound_height_bound_roth_theorem r a ≤ size L := hgg.trans (h_a_le_l.trans (L_le_size_L L))
  have h_card_gamma : card γ ≤ 2 ^ a' := (hγ.trans (h_sum_le_tower.trans hgg)).trans Nat.lt_two_pow_self.le
  obtain ⟨S, v₀, hS, h_exists_bound, hv₀, h_remainder_16⟩ :=
    main_derivation_extension_theorem h_t_mem_invariant hlift r a y ξ I v hξ.1 hvy det_ratio_eq halg
  have complex_sign_to_zmod2 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0 := by
    intro s hs' kernel_nonzero
    have h_valuation_cond : 𝒢.is_wth_power_form X (L + threshold_power a' 1) (MvPolynomial.aeval y s) :=
      (hreg F 𝒢 a' X L).2.2.2.1 γ y s hs h_a_le_l hX h_card_gamma (fun k => (hy k).1)
        (multivariate_poly_bound_transfer (h_exists_bound s hs') g_in_closure hX)
    exact ((hreg F 𝒢 a' X (L + threshold_power a' 1)).2.2.2.2.1 _ h_germ_reduction h_valuation_cond).1 kernel_nonzero
  obtain ⟨N, τ, alg_indep_result, h_tau_5, h_ring_extension, h_germ_lin_indep, -⟩ := germ_linear_independence_extension 𝒢 hreg a' X L (tower_exponent_bound_height_bound_roth_theorem r a) y u S
    hg1 g_in_closure (hγ.trans h_sum_le_tower) h_card_gamma hs h_a_le_l hX hS h_exists_bound hy complex_sign_to_zmod2 hli
  refine ⟨N, τ, alg_indep_result, h_tau_5, h_ring_extension, ?_⟩
  intro v' hv' O 𝒲 D hH box_extension_bound
  have helim : (Sum.elim (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ y)
      (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ ξ ∘ I)) =
      algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ Sum.elim y (ξ ∘ I) := by
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨c, hc⟩ := h_remainder_16 O 𝒲 D (fun P hP => by rw [helim, aeval_commutes_with_algebra_map_height_bound_roth_theorem]; exact hH P hP)
    (fun s hs' => by
      rw [aeval_commutes_with_algebra_map_height_bound_roth_theorem]
      by_cases h0 : MvPolynomial.aeval y s = 0
      · left
        rw [h0, map_zero]
      · obtain ⟨l, hl⟩ := h_germ_lin_indep s hs' h0
        rw [← hl]
        exact box_extension_bound l)
  refine ⟨fun b => ∑ i, c i * algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ((pair_matrix v (ξ ∘ I))⁻¹ i b),
    fun l => derivation_valuation_congruence 𝒲 ?_ (hc l)⟩
  simp only [Derivation.add_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, hv₀,
    hv', corrected_derivations, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end bounded_height_framework.V.height_bound_roth_theorem
