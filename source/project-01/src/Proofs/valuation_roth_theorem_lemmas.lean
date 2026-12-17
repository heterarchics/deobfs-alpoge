module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

private lemma val_equals_phi {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (y : z.A) : z.val y =
    z.φ y := by
  simp [pointed_stalk_hom.val]

private lemma val_zero_eq_zero_cost_monotonicity_and_valuation_properties {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  simpa using val_equals_phi z 0

private lemma val_determinant {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {n : Type} [Fintype n]
    [DecidableEq n]
    (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]; rfl
  have h2 : M.map z.val = M'.map z.φ := by ext i j; exact val_equals_phi z (M' i j)
  rw [h1, val_equals_phi, h2, RingHom.map_det]; rfl

private lemma valuation_sum_product {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {κ : Type} [Fintype κ]
    (p q : κ → K)
    (hp : ∀ b, p b ∈ z.A) (hq : ∀ b, q b ∈ z.A) : z.val (∑ b, p b * q b) = ∑ b, z.val (p b) * z.val
        (q b) := by
  have h : ∑ b, p b * q b = ((∑ b, (⟨p b, hp b⟩ : z.A) * ⟨q b, hq b⟩ : z.A) : K) :=
      by push_cast; rfl
  rw [h, val_equals_phi, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← val_equals_phi, ← val_equals_phi]

private lemma valuation_prod_pow {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {κ : Type} [Fintype κ]
    (c : κ → K)
    (e : κ → ℕ) (hc : ∀ o, c o ∈ z.A) : z.val (∏ o, c o ^ e o) = ∏ o, z.val (c o) ^ e o := by
  have h : ∏ o, c o ^ e o = ((∏ o, (⟨c o, hc o⟩ : z.A) ^ e o : z.A) : K) := by push_cast; rfl
  rw [h, val_equals_phi, map_prod]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [map_pow, ← val_equals_phi]

private lemma derivation_matrix_linear_change {F : Type} [Field F] (𝒢 : Germ F) {κ κ' ι : Type} [Fintype κ']
    (P : Matrix κ κ' 𝒢.K)
    (v : κ' → Derivation ℚ 𝒢.K 𝒢.K) (g : ι → 𝒢.K) (hP : ∀ i b, P i b ∈ 𝒢.z.A)
    (ratio_le_sum_cross : ∀ b l, v b (g l) ∈ 𝒢.z.A) :
    𝒢.row_at_label (fun i => ∑ b, P i b • v b) g = P.map 𝒢.z.val * 𝒢.row_at_label v g := by
  ext i l
  have h : (∑ b, P i b • v b) (g l) = ∑ b, P i b * v b (g l) := by simp
  simp only [Germ.row_at_label, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h]
  exact valuation_sum_product _ _ _ (hP i) fun b => ratio_le_sum_cross b l

private lemma approximation_invertible_matrix {ι κ : Type} [Fintype κ] [DecidableEq κ] {x : ι → ℚ}
    {V : Matrix κ ι ℚ}
    {P : Matrix κ κ ℚ} {ε : ℝ} (hP : P.det ≠ 0) (h : exists_nonzero_small_dual x (P * V) ε) : exists_nonzero_small_dual x V ε := by
  obtain ⟨θ, hθ, hs⟩ := h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨P⁻¹ *ᵥ θ, fun h0 => hθ ?_, fun w c hc => ?_⟩
  · calc θ = P *ᵥ (P⁻¹ *ᵥ θ) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  · have h := hs w (c ᵥ* P⁻¹)
      (by rwa [vecMul_vecMul, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul])
    rwa [dotProduct_mulVec]

private lemma log_height_power_bound_height_bound_roth_theorem (N : ℕ) (c : ℚ) : logHeight (fun e : Fin N => c ^ (e : ℕ)) ≤
    N * logHeight₁ c := by
  classical
  have hc : (fun I : Fin N → Fin 2 => ∏ a, ![c, 1] (I a)) ∘
      (fun e : Fin N => fun a : Fin N => if a < e then (0 : Fin 2) else 1) = fun e : Fin N => c ^
          (e : ℕ) := by
    funext e
    simp only [Function.comp]
    rw [show (∏ a : Fin N, ![c, 1] (if a < e then 0 else 1)) = ∏ a : Fin N, if a < e then c else 1 by
      refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs <;> rfl]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [← Fin.card_Iio e]
    congr 1
    ext a
    simp
  rw [← hc]
  refine (logHeight_comp_le _ _).trans ?_
  have hx : ∀ _a : Fin N, (![c, 1] : Fin 2 → ℚ) ≠ 0 := fun _ h => by
    have := congrFun h 1
    simp at this
  refine le_of_eq ?_
  rw [logHeight_fun_prod_eq (x := fun _ : Fin N => (![c, 1] : Fin 2 → ℚ)) hx]
  simp [logHeight₁_eq_logHeight]

private lemma log_height_of_product_bound {κ : Type} [Fintype κ] (N : ℕ) (c : κ → ℚ) :
    logHeight (fun m : κ → Fin N => ∏ o, c o ^ (m o : ℕ)) ≤ N * ∑ o, logHeight₁ (c o) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (κ → Fin 0) := inferInstance
    rw [logHeight_eq_zero_of_subsingleton]
    simp
  · have hx : ∀ o, (fun e : Fin N => c o ^ (e : ℕ)) ≠ 0 := fun o h => by
      have := congrFun h ⟨0, hN⟩
      simp at this
    refine (logHeight_fun_prod_eq (x := fun o (e : Fin N) => c o ^ (e : ℕ)) hx).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => log_height_power_bound_height_bound_roth_theorem N (c o)

private def pair_option_polynomial {γ κ : Type} [Fintype κ] [DecidableEq κ] (N : ℕ) (g : (κ → Fin N) → γ) :
    MvPolynomial (γ ⊕ κ) ℤ :=
  ∑ m : κ → Fin N, MvPolynomial.X (Sum.inl (g m)) * ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ)

private lemma aeval_of_sum_poly {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ] (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (c : κ → K) :
    MvPolynomial.aeval (Sum.elim y c) (pair_option_polynomial N g) = ∑ m, y (g m) * ∏ o, c o ^ (m o : ℕ) := by
  simp [pair_option_polynomial]

private lemma l1_norm_add_le_add {σ : Type} (P Q : MvPolynomial σ ℤ) :
    height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (P + Q) ≤ height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs P + height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs Q := by
  classical
  unfold height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]
        · refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]

private lemma l1_norm_finset_sum_le_sum {σ α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) :
    height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (∑ i ∈ s, P i) ≤ ∑ i ∈ s, height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1_norm_add_le_add _ _).trans (Nat.add_le_add_left ih _)

private lemma l1_norm_monomial_one_eq_one {σ : Type} (d : σ →₀ ℕ) :
    height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (MvPolynomial.monomial d (1 : ℤ)) = 1 := by
  classical
  unfold height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs
  rw [MvPolynomial.support_monomial]
  simp

private lemma prod_X_pow_eq_monomial_2 {R κ : Type} [CommSemiring R] [Fintype κ] (e : κ → ℕ) :
    ∏ o, (MvPolynomial.X o : MvPolynomial κ R) ^ e o =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma subst_ne_zero {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ]
    (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (hy : ∃ m, y (g m) ≠ 0) :
    height_bound_framework_2.recursive_height_bound_chain.subst y (pair_option_polynomial N g) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := hy
  let E : (κ → Fin N) → κ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)
  have hE : ∀ m m', E m = E m' ↔ m = m' := fun m m' => by
    constructor
    · intro h; funext o; have := DFunLike.congr_fun h o; simp [E] at this; exact Fin.ext this
    · rintro rfl; rfl
  have hs : height_bound_framework_2.recursive_height_bound_chain.subst y (pair_option_polynomial N g) =
      ∑ m, MvPolynomial.monomial (E m) (y (g m)) := by
    simp only [height_bound_framework_2.recursive_height_bound_chain.subst, pair_option_polynomial, map_sum, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [prod_X_pow_eq_monomial_2, MvPolynomial.C_mul_monomial, mul_one]
  intro h0
  have hc := congrArg (fun p : MvPolynomial κ K => p.coeff (E m₀)) h0
  simp only [hs] at hc
  simp [MvPolynomial.coeff_monomial, hE] at hc
  exact hm₀ hc


private lemma bounded_degree_height_bound_roth_theorem {γ κ : Type} [Fintype κ] [DecidableEq κ] (N b : ℕ)
    (g : (κ → Fin N) → γ)
    (hd : 1 + card κ * N ≤ b) (hn : N ^ card κ ≤ b) : bounded_height_number_field_conditions b (pair_option_polynomial N g) := by
  classical
  have hsum : ∀ m : κ → Fin N, ∑ o, (m o : ℕ) ≤ card κ * N := fun m => by
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    have h1 := MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun o => (MvPolynomial.X (Sum.inr o) : MvPolynomial (γ ⊕ κ) ℤ) ^ (m o : ℕ))
    simp only [MvPolynomial.totalDegree_X_pow] at h1
    have := hsum m
    omega
  · have log_height_bound_2 : ∀ m : κ → Fin N, height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (MvPolynomial.X (Sum.inl (g m)) *
        ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ) : MvPolynomial (γ ⊕ κ) ℤ) = 1 := by
      intro m
      simp only [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        l1_norm_monomial_one_eq_one]
    have hl : height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (pair_option_polynomial N g) ≤ N ^ card κ := by
      refine (l1_norm_finset_sum_le_sum _ _).trans ?_
      simp only [log_height_bound_2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_fin, le_refl]
    exact hl.trans (hn.trans (Nat.lt_two_pow_self).le)

private lemma monomial_satisfies {κ : Type} [Fintype κ] (X N M : ℕ) (m : κ → Fin N) (hX : 1 ≤ X)
    (hM : card κ * N ≤ M) :
    height_bound_implications.algebraic_height_bounds_3.choice_admissibility X M (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ o, (m o : ℕ) ≤ M
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
      _ ≤ M := hM
  · rw [l1_norm_monomial_one_eq_one]; exact Nat.one_le_pow _ _ (by omega)

private lemma aeval_monomial_eq_prod_height_bound_roth_theorem {K κ : Type} [Field K] [Fintype κ] {N : ℕ} (c : κ → K)
    (m : κ → Fin N) :
    MvPolynomial.aeval c (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) =
      ∏ o, c o ^ (m o : ℕ) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma parameter_inequalities_height_bound_roth_theorem {a k r K h j₀ N : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hK : K = 2 * (4 * a * k + 1) ^ r) (hh : h = 2 * a * K) (hj : j₀ = 2 * h * k + 1)
        (hN : N = K ^ (r + 1)) :
    2 * j₀ ^ r ≤ N ∧ 2 * h * k < j₀ ∧ a + 16 * N ^ 6 * (h + 1) ≤ up r a ∧ a * N * (N * h + 1) ≤
        up r a ∧
      1 + (r + 1) * K ≤ up r a ∧ N ≤ up r a ∧ 1 ≤ K := by
  have e1 : 1 + (3 * r + 1) * (r + 1) + ((3 * r + 1) * (r + 1) + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 :=
      by
    nlinarith
  have e2 : r + (3 * r + 1) + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have phi_preserves_sum_condition : (3 * r + 1) * (r + 1) ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have e0 : 6 * ((3 * r + 1) * (r + 1)) + 3 * r + 5 + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have ha : 1 ≤ a := le_trans hk hka
  have hK1 : 1 ≤ K := by
    rw [hK]; have := Nat.one_le_pow r (4 * a * k + 1) (by omega); omega
  obtain ⟨A, ha_def_2⟩ : ∃ A, A = a + 3 := ⟨_, rfl⟩
  have homogeneous_poly_norm_bound_variety_ideal_tools : up r a = A ^ (40 * (r + 1) ^ 2) := by rw [up, ha_def_2]
  have hA : 4 ≤ A := by omega
  have hB : 4 * a * k + 1 ≤ A ^ 3 := by
    have h1 : 4 * a * k ≤ 4 * a * a := Nat.mul_le_mul_left _ hka
    have h2 : A ^ 3 = A * A * A := by ring
    rw [h2, ha_def_2]; nlinarith
  have hKA : K ≤ A ^ (3 * r + 1) := by
    rw [hK, pow_succ, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hB r) (by omega)
  have h_norm_convergence : N ≤ A ^ ((3 * r + 1) * (r + 1)) := by
    rw [hN, pow_mul]; exact Nat.pow_le_pow_left hKA _
  have x_minus_base : h + 1 ≤ A ^ (3 * r + 3) := by
    have h1 : h + 1 ≤ (2 * a + 1) * K := by rw [hh]; nlinarith
    have h2 : 2 * a + 1 ≤ A ^ 2 := by rw [sq, ha_def_2]; nlinarith
    calc h + 1 ≤ (2 * a + 1) * K := h1
      _ ≤ A ^ 2 * A ^ (3 * r + 1) := Nat.mul_le_mul h2 hKA
      _ = A ^ (3 * r + 3) := by rw [← pow_add]; ring_nf
  have hmono : ∀ m n, m ≤ n → A ^ m ≤ A ^ n := fun m n hmn => Nat.pow_le_pow_right (by omega) hmn
  have h_single_le_sum : ∀ m, a ≤ A ^ (m + 1) := fun m => by
    have := Nat.one_le_pow m A (by omega); rw [pow_succ]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = (3 * r + 1) * (r + 1) := ⟨_, rfl⟩
  rw [← hE] at h_norm_convergence
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hK1⟩
  ·
    have sieve_bound : j₀ ≤ K * (4 * a * k + 1) := by
      rw [hj, hh]; nlinarith
    calc 2 * j₀ ^ r ≤ 2 * (K * (4 * a * k + 1)) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sieve_bound r)
      _ = K ^ r * (2 * (4 * a * k + 1) ^ r) := by rw [mul_pow]; ring
      _ = N := by rw [hN, ← hK, pow_succ]
  · omega
  · have pow_k_eq_16 : 16 ≤ A ^ 2 := by nlinarith
    have h1 : 16 * N ^ 6 * (h + 1)   ≤ A ^ (6 * E + 3 * r + 5) := by
      calc 16 * N ^ 6 * (h + 1) ≤    A ^ 2 * (A ^ E) ^ 6 * A ^ (3 * r + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul pow_k_eq_16 (Nat.pow_le_pow_left h_norm_convergence 6)) x_minus_base
        _ = A ^ (6 * E + 3 * r +     5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have h2 := h_single_le_sum (6 * E + 3 *  r + 5)
    have h3 : A ^ (6 * E + 3 * r     + 5 + 1) = A ^ (6 * E + 3 * r + 5) * A := pow_succ _ _
    have h4 : A ^ (6 * E + 3 * r     + 5 + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _
        (by rw [hE]; exact e0)
    rw [homogeneous_poly_norm_bound_variety_ideal_tools]
    have h5 : a ≤ A ^ (6 * E + 3     * r + 5) := le_trans (by omega) (h_single_le_sum (6 * E + 3 * r + 4))
    have reduction_coordinate_height_dichotomy : 2 * A ^ (6 * E + 3 * r + 5) ≤ A ^ (6 * E + 3 * r + 5) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 : N * h + 1 ≤ A ^ (E + (3 * r + 3)) := by
      have := Nat.mul_le_mul h_norm_convergence x_minus_base
      rw [← pow_add] at this
      have h' : N * h + 1 ≤ N * (h + 1) := by rw [mul_add, mul_one]; omega
      exact h'.trans this
    have h2 : a * N * (N * h + 1) ≤ A * A ^ E * A ^ (E + (3 * r + 3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) h_norm_convergence) h1
    have h3 : A * A ^ E * A ^ (E + (3 * r + 3)) = A ^ (E + 1 + (E + (3 * r + 3))) := by
      rw [← pow_succ', ← pow_add]
    have h4 : E + 1 + (E + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 := by
      have := e1; rw [← hE] at this; omega
    rw [homogeneous_poly_norm_bound_variety_ideal_tools]; exact h2.trans (h3.le.trans (hmono _ _ h4))
  · have h1 : r + 1 ≤ A ^ r := by
      have : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
      exact this.trans (Nat.pow_le_pow_left (by omega) r)
    have h2 : (r + 1) * K ≤ A ^ r * A ^ (3 * r + 1) := Nat.mul_le_mul h1 hKA
    rw [← pow_add] at h2
    have h3 := Nat.one_le_pow (r + (3 * r + 1)) A (by omega)
    have h4 : A ^ (r + (3 * r + 1) + 1) = A ^ (r + (3 * r + 1)) * A := pow_succ _ _
    have h5 : A ^ (r + (3 * r + 1) + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _ e2
    have reduction_coordinate_height_dichotomy : 2 * A ^ (r + (3 * r + 1)) ≤ A ^ (r + (3 * r + 1)) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [homogeneous_poly_norm_bound_variety_ideal_tools]; omega
  · rw [homogeneous_poly_norm_bound_variety_ideal_tools]; exact h_norm_convergence.trans (hmono _ _ (by rw [hE]; exact phi_preserves_sum_condition))

private lemma sum_smul_row_eq_vdot {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R)
    (g : κ → R) : ∑ b, g b • M.row b = g ᵥ* M := by
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]

private lemma linear_independent_rows_iff {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R) :
    LinearIndependent R M.row ↔ ∀ g : κ → R, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [sum_smul_row_eq_vdot]
  exact ⟨fun h g hg => funext (h g hg), fun h g hg => congrFun (h g hg)⟩

private lemma linear_independent_derivations_rows (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) (h_jacobian_comp : wit_jacobian_composition) (𝒢 : Germ ℚ) {a X L : ℕ} {κ ι : Type}
    [Finite κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2)
    (ratio_le_sum_cross : 𝒢.independent_pair_structure X L v) (hf : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (f l)) (hD : LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f).row) :
    LinearIndependent ℚ (𝒢.row_at_label v f).row := by
  have := Fintype.ofFinite κ
  classical
  have hr_applied := field_ext_intro ℚ 𝒢 a X L
  have hsa := hR.1
  have hX := hR.2.2.1
  have h_indep_embedding := (hr_applied.2.1 hX).1
  have exp_nilpotent_intertiner := hr_applied.2.2.1
  let M : Matrix κ (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => v b (𝒢.T i)
  have norm_bound_4 : v = fun b => ∑ i, M b i • 𝒢.D i := funext fun b => exp_nilpotent_intertiner (v b)
  have h_in_z_a : ∀ b i, M b i ∈ 𝒢.z.A := fun b i => (ratio_le_sum_cross.2 b i).1
  have hDA : ∀ i l, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i l =>
    (hr_applied.2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) (h_indep_embedding.2 i)).1
  have hrows : 𝒢.row_at_label v f = M.map 𝒢.z.val * 𝒢.row_at_label 𝒢.D f := by
    conv_lhs => rw [norm_bound_4]
    exact derivation_matrix_linear_change 𝒢 M 𝒢.D f h_in_z_a hDA
  have h_lin_indep_8 : LinearIndependent 𝒢.K M.row := by
    rw [linear_independent_rows_iff]
    intro g hg
    have hd : (∑ b, g b • v b) = 0 := by
      rw [exp_nilpotent_intertiner (∑ b, g b • v b)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hg i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [show (∑ b, g b • v b) (𝒢.T i) = 0 by simpa [M] using this, zero_smul]
    have := Fintype.linearIndependent_iff.mp ratio_le_sum_cross.1 g hd
    exact funext this
  have rank_eq_card : M.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ((linearIndependent_iff_card_eq_finrank_span).mp h_lin_indep_8).symm
  have hrank := (h_jacobian_comp ℚ 𝒢 a X L hR).1 κ (Fin 𝒢.s) M (by simpa using hsa)
    fun b i => ratio_le_sum_cross.2 b i
  rw [rank_eq_card] at hrank
  have h_linear_indep_5 : LinearIndependent ℚ (M.map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    exact hrank.symm.trans (Matrix.rank_eq_finrank_span_row _)
  rw [hrows, linear_independent_rows_iff]
  intro g hg
  rw [← Matrix.vecMul_vecMul] at hg
  have h1 := (linear_independent_rows_iff _).mp hD _ hg
  exact (linear_independent_rows_iff _).mp h_linear_indep_5 g h1

private lemma sum_injective_le_full_sum {α γ : Type} [Fintype α] [Fintype γ] {I : α → γ}
    (hI : Function.Injective I) {g : γ → ℝ} (hg : ∀ x, 0 ≤ g x) : ∑ i, g (I i) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h => hI h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x

private lemma linear_independent_mul_matrix {κ ι : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ}
    {V : Matrix κ ι ℚ} (hM : M.det ≠ 0) (hV : LinearIndependent ℚ V.row) :
    LinearIndependent ℚ (M * V).row := by
  rw [linear_independent_rows_iff] at hV ⊢
  intro g hg
  rw [← vecMul_vecMul] at hg
  exact Matrix.eq_zero_of_vecMul_eq_zero hM (hV _ hg)

theorem main_theorem_implication_chain_9 : iterated_derivative_pairing := by
  intro effective_transfer_property_holds field_ext_intro h_jacobian_comp h_dual_derivations h_identity_fixes_period 𝒢 a a' k X L r J ι β _ _ f v u hk hka homogeneous_poly_norm_bound_variety_ideal_tools h_bound_mono_exp bound_mono_exp
  classical
  obtain ⟨frobenius_twist_evaluation, b_witness_2, ⟨h_frob, hcard⟩, hInv⟩ := bound_mono_exp
  have hD := h_bound_mono_exp
  obtain ⟨h_g_le_a, h_le_3, l_pos, hX, -⟩ := hD
  have h_c6_eq : ∀ i ≤ 6, threshold_power a' i ≤ threshold_power a' 6 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have h_cost_monotone_3 : 4 * threshold_power a' 6 ≤ threshold_power a' 7 := by
    unfold threshold_power
    rw [pow_succ _ 6, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 := h_c6_eq 1 (by norm_num)
  have norm_inv_two_complex_le_one := h_c6_eq 2 (by norm_num)
  have hc3 := h_c6_eq 3 (by norm_num)
  have h_monomial_decomp := (field_ext_intro ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_bound_mono_exp
  have h_log_x_ge_one : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (by positivity) h_monomial_decomp.1
  have h_val_compat_3 : ∀ L₀ k₀, L ≤ L₀ → L₀ + threshold_power a' k₀ ≤ L + threshold_power a' 7 → 𝒢.valuation_compatibility_state_machine_expansion a' X L₀ k₀ :=
      fun L₀ k₀ h1 h2 =>
    (h_monomial_decomp.2 a' L₀ 0 h_g_le_a (by omega) (by omega)).2.1 k₀ h2
  have commutator_condition_2 : ∀ L₀ L₀', L ≤ L₀ → L₀' ≤ L + threshold_power a' 7 → 𝒢.fundamental_strip a' X L₀ L₀' J :=
      fun L₀ L₀' h1 h2 =>
    (h_monomial_decomp.2 a' L₀ L₀' h_g_le_a (by omega) (by omega)).1 h2
  have hmono : ∀ {L₀ L₁ : ℕ} {g : 𝒢.K}, L₀ ≤ L₁ → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₀ g → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ g := fun h hg =>
    (field_ext_intro ℚ 𝒢 a' X _).1 X _ _ (by omega) le_rfl h hg
  have fderiv_of_smooth_map_differentiable : ∀ L₀ (g : 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K), L ≤ L₀ → L₀ + threshold_power a' 2 ≤ L + threshold_power a' 7 →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₀ g → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₀ (d (𝒢.T i))) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L₀ + threshold_power a' 2) (d g) :=
    fun L₀ g d h1 h2 hg hd => (field_ext_intro ℚ 𝒢 a' X L₀).2.2.2.2.2.1 g d (h_val_compat_3 L₀ 2 h1 h2) hg hd
  have hfx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (frobenius_twist_evaluation.1.2 l).2
  have kernel_nonzero : ∀ {g : 𝒢.K}, 𝒢.z.val g ≠ 0 → g ≠ 0 := fun h h0 => h (by rw [h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties])
  have term_izmrgw : 𝒢.independent_pair_structure X L v :=
    ⟨h_frob.1.comp Sum.inl Sum.inl_injective, fun b i => h_frob.2 (Sum.inl b) i⟩
  have hrs : r ≤ a' := by simp at hcard; omega
  have h_linear_indep_4 : LinearIndependent ℚ (𝒢.row_at_label v f).row :=
    linear_independent_derivations_rows field_ext_intro h_jacobian_comp 𝒢 v f (h_val_compat_3 L 2 le_rfl (by omega)) term_izmrgw (fun l => (frobenius_twist_evaluation.1.2 l).1) b_witness_2
  obtain ⟨I, h_choose_17, -⟩ := effective_transfer_property_holds ℚ ι (Fin r) AbsoluteValue.trivial (𝒢.z.val ∘ f) (𝒢.row_at_label v f) hfx h_linear_indep_4
  set t : Fin r → 𝒢.K := f ∘ I with ht
  have gaussian_embedding_2 : Function.Injective I := by
    intro i j hij
    by_contra hne'
    exact h_choose_17 (Matrix.det_zero_of_column_eq hne' fun a => by simp [scaled_submatrix, hij])
  have hvt : ∀ a i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a' 2) (v a (t i)) := fun a i =>
    fderiv_of_smooth_map_differentiable L _ _ le_rfl (by omega) (frobenius_twist_evaluation.1.2 (I i)).1 (term_izmrgw.2 a)
  have h_extra_57 : wronskian_determinant_diophantine_approximation_framework_2_2 v t ≠ 0 := by
    let M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun a i => v a (t i)
    have h_eval_property : 𝒢.z.val M.det = (𝒢.row_at_label v t).det := val_determinant _ M fun a i => (hvt a i).1
    have h_extend_scalars_2 : scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I =
        Matrix.of fun a b => (𝒢.z.val (t b))⁻¹ * 𝒢.row_at_label v t a b := by
      ext a b; simp [scaled_submatrix, Germ.row_at_label, div_eq_inv_mul, t]
    rw [h_extend_scalars_2, det_mul_row] at h_choose_17
    have omega1_relation : M.det ≠ 0 := fun h0 => by
      rw [h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties] at h_eval_property
      exact h_choose_17 (by rw [← h_eval_property, mul_zero])
    have hJ' : wronskian_determinant_diophantine_approximation_framework_2_2 v t = (∏ i, (t i)⁻¹) * M.det := by
      rw [← det_mul_row]; unfold wronskian_determinant_diophantine_approximation_framework_2_2; congr 1; ext a i; simp [M, div_eq_inv_mul]
    rw [hJ']
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (kernel_nonzero (hfx (I i)))) omega1_relation
  obtain ⟨P, h_exists_10, cardinality_bound_2, h_prop_8, h_p_bound, h_matrix_identity_2, hcomm⟩ := h_dual_derivations ℚ 𝒢 a' X L (Fin r) t v
    (h_val_compat_3 L 3 le_rfl (by omega)) ⟨by simpa using hrs, fun i => frobenius_twist_evaluation.1.2 (I i)⟩ term_izmrgw h_extra_57
  have hcomm' := hcomm hInv
  set v' : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, P i b • v b with hv'
  have h_det_ne_zero : (P.map 𝒢.z.val).det ≠ 0 := by
    rw [cardinality_bound_2, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h_prop_8
  have det_eq_one_x : P.det ≠ 0 := fun h0 => h_det_ne_zero (by
    rw [← val_determinant _ P fun i b => (h_exists_10 i b).1, h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties])
  have h_cost_monotone_2 : ∀ {μ : Type} (g : μ → 𝒢.K) L₀, L ≤ L₀ → L₀ + threshold_power a' 2 ≤ L + threshold_power a' 7 →
      (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₀ (g l)) → 𝒢.row_at_label v' g = P.map 𝒢.z.val * 𝒢.row_at_label v g := fun g L₀ h1 h2 hg =>
    derivation_matrix_linear_change 𝒢 P v g (fun i b => (h_exists_10 i b).1)
      fun b l => (fderiv_of_smooth_map_differentiable L₀ _ _ h1 h2 (hg l) fun i => hmono h1 (term_izmrgw.2 b i)).1
  have h_lin_indep_9 : LinearIndependent ℚ (𝒢.row_at_label v' f).row := by
    rw [h_cost_monotone_2 f L le_rfl (by omega) fun l => (frobenius_twist_evaluation.1.2 l).1]
    exact linear_independent_mul_matrix h_det_ne_zero h_linear_indep_4
  set K := 2 * (4 * a * k + 1) ^ r with hK
  set h := 2 * a * K with hh
  set j₀ := 2 * h * k + 1 with hj
  obtain ⟨n1, real_combined_power_bound, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds, main_hypotheses_chain_one_2⟩ := parameter_inequalities_height_bound_roth_theorem (N := K ^ (r + 1)) hk hka hK hh hj rfl
  have hν : card (Option (Fin r) → Fin K) = K ^ (r + 1) := by simp
  set L₁ := L + threshold_power a' 3 with hL₁
  have h_cost_pow_le : threshold_power a' 1 ≤ threshold_power a' 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have size_le_length : L ≤ size L :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  let c : ι → Option (Fin r) → 𝒢.K := fun l o => o.elim (f l) t
  let Ψ : ι → (Option (Fin r) → Fin K) → 𝒢.K := fun l m => ∏ o, c l o ^ (m o : ℕ)
  have valuation_closure_cond : ∀ l o, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (c l o) ∧ 𝒢.z.val (c l o) ≠ 0 := fun l o => by
    cases o with
    | none => exact frobenius_twist_evaluation.1.2 l
    | some i => exact frobenius_twist_evaluation.1.2 (I i)
  have h_z_val_prod : ∀ l, 𝒢.z.val ∘ Ψ l = fun m => ∏ o, 𝒢.z.val (c l o) ^ (m o : ℕ) := fun l => by
    funext m; exact valuation_prod_pow _ _ _ fun o => (valuation_closure_cond l o).1.1
  have hΨ : ∀ l, 𝒢.lifting_hypotheses a' X L₁ (Ψ l) := fun l => by
    refine ⟨by rw [hν]; exact le_trans product_bound_cubic_analytic_iteration_bounds homogeneous_poly_norm_bound_variety_ideal_tools, fun m => ⟨?_, ?_⟩⟩
    · have := (field_ext_intro ℚ 𝒢 a' X L).2.2.2.1 (Option (Fin r)) (c l) _ h_g_le_a h_le_3 hX
        (by simp; exact le_trans (Nat.succ_le_succ hrs) Nat.lt_two_pow_self)
            (fun o => (valuation_closure_cond l o).1)
        (monomial_satisfies X K (size L) m (by omega) (by
          simp only [Fintype.card_option, Fintype.card_fin]; linarith))
      rw [aeval_monomial_eq_prod_height_bound_roth_theorem] at this
      exact hmono (by omega) this
    · rw [show 𝒢.z.val (Ψ l m) = (𝒢.z.val ∘ Ψ l) m from rfl, h_z_val_prod]
      exact Finset.prod_ne_zero_iff.mpr fun o _ => pow_ne_zero _ (valuation_closure_cond l o).2
  have hsum := frobenius_twist_evaluation.2
  have h_approx_bound_13 : ∀ l, Height.logHeight (𝒢.z.val ∘ Ψ l) ≤ (h : ℕ) * J := fun l => by
    rw [h_z_val_prod]
    refine (log_height_of_product_bound K (fun o => 𝒢.z.val (c l o))).trans ?_
    have h1 : logHeight₁ (𝒢.z.val (f l)) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      Finset.single_le_sum (f := fun l' => logHeight₁ (𝒢.z.val (f l')))
          (fun _ _ => zero_le_logHeight₁ _)
        (Finset.mem_univ l)
    have h2 : ∑ i, logHeight₁ (𝒢.z.val (f (I i))) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      sum_injective_le_full_sum gaussian_embedding_2 (g := fun l' => logHeight₁ (𝒢.z.val (f l'))) fun _ => zero_le_logHeight₁ _
    have h3 : ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ 2 * a * J := by
      rw [Fintype.sum_option]
      simp only [c, Option.elim, t, Function.comp]
      linarith
    calc (K : ℝ) * ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ K * (2 * a * J) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((h : ℕ) : ℝ) * J := by rw [hh]; push_cast; ring
  have h_bounded_by_iterate : 𝒢.bounded_by_iterate_transcendence_lift_instances a X L₁ J f :=
      ⟨⟨frobenius_twist_evaluation.1.1, fun l => ⟨hmono (by omega) (frobenius_twist_evaluation.1.2 l).1, (frobenius_twist_evaluation.1.2 l).2⟩⟩, frobenius_twist_evaluation.2⟩
  have h_germ_extension_or : ∀ l, 𝒢.germ_extension_condition a' X (L₁ + threshold_power a' 6) J f v' (J / k) ∨
      ∃ y : (Option (Fin r) → Fin K) → 𝒢.K, y ≠ 0 ∧ ∑ m, y m * Ψ l m = 0 ∧ ∀ m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X
          (L₁ + threshold_power a' 6) (y m) ∧
        logHeight₁ (𝒢.z.val (y m)) ≤ (card (Option (Fin r) → Fin K) * h + 1 : ℕ) * J ∧ ∀ i, v' i
            (y m) = 0 :=
    fun l => h_identity_fixes_period 𝒢 a a' k h j₀ X L₁ r J ι (Option (Fin r) → Fin K) f v' (Ψ l) hk hka
      (by rw [hν]; exact degree_triple.trans homogeneous_poly_norm_bound_variety_ideal_tools) (by rw [hν]; exact n1) real_combined_power_bound
      (commutator_condition_2 L₁ _ (by omega) (by omega)) h_bounded_by_iterate h_p_bound h_lin_indep_9 hcomm' (hΨ l) (h_approx_bound_13 l)
  by_cases hS : ∃ l : ι, 𝒢.germ_extension_condition a' X (L₁ + threshold_power a' 6) J f v' (J / (k : ℝ))
  · left
    obtain ⟨l, n, f', h_fderiv_dot, h_finite_dim_field⟩ := hS
    refine ⟨n, f', ⟨⟨h_fderiv_dot.1.1, fun q => ⟨hmono (by omega) (h_fderiv_dot.1.2 q).1, (h_fderiv_dot.1.2 q).2⟩⟩, h_fderiv_dot.2⟩, ?_⟩
    rw [h_cost_monotone_2 _ (L₁ + threshold_power a' 6) (by omega) (by omega) fun q => (h_fderiv_dot.1.2 q).1] at h_finite_dim_field
    exact approximation_invertible_matrix h_det_ne_zero h_finite_dim_field
  · right
    simp only [not_exists] at hS
    have hrel := fun l => (h_germ_extension_or l).resolve_left (hS l)
    choose Y log_height_nonneg_5 h_w_property h_y_property using hrel
    let e := Fintype.equivFin (ι × (Option (Fin r) → Fin K))
    let y : Fin (card (ι × (Option (Fin r) → Fin K))) → 𝒢.K := fun q => Y (e.symm q).1 (e.symm q).2
    have triple_sum_card_le := frobenius_twist_evaluation.1.1
    have hB : card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) ≤ a' :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ triple_sum_card_le)) (square_cubic_bound.trans homogeneous_poly_norm_bound_variety_ideal_tools)
    refine ⟨I, card (ι × (Option (Fin r) → Fin K)), y, h_extra_57, ?_, fun q => ?_, ?_, fun l => ?_⟩
    · rw [Fintype.card_prod, hν]
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hB
    · obtain ⟨hr, -, cons_le_sum_pairs⟩ := h_y_property (e.symm q).1 (e.symm q).2
      refine ⟨hmono (by omega) hr, fun i => ?_⟩
      have hw : P *ᵥ (fun b => v b (y q)) = 0 := by
        funext i'
        have := cons_le_sum_pairs i'
        simpa [v', Matrix.mulVec, dotProduct] using this
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero det_eq_one_x hw) i
    · calc ∑ q, logHeight₁ (𝒢.z.val (y q))
          = ∑ p : ι × (Option (Fin r) → Fin K), logHeight₁ (𝒢.z.val (Y p.1 p.2)) :=
            e.symm.sum_comp (fun p => logHeight₁ (𝒢.z.val (Y p.1 p.2)))
        _ ≤ ∑ p : ι × (Option (Fin r) → Fin K),
            ((card (Option (Fin r) → Fin K) * h + 1 : ℕ) : ℝ) * J :=
            Finset.sum_le_sum fun p _ => (h_y_property p.1 p.2).2.1
        _ = ((card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) : ℕ) : ℝ) * J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, hν]; push_cast; ring
        _ ≤ a' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) left_kernel_of_one_minus_eps
    · refine ⟨pair_option_polynomial K (fun m => e (l, m)), bounded_degree_height_bound_roth_theorem K a' _ ?_ ?_, ?_, ?_⟩
      · simp only [Fintype.card_option, Fintype.card_fin]; exact triple_product_cubic_bound.trans homogeneous_poly_norm_bound_variety_ideal_tools
      · simp only [Fintype.card_option, Fintype.card_fin]; exact product_bound_cubic_analytic_iteration_bounds.trans homogeneous_poly_norm_bound_variety_ideal_tools
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp (log_height_nonneg_5 l)
        exact subst_ne_zero K _ y ⟨m, by simpa [y] using hm⟩
      · rw [aeval_of_sum_poly]
        simpa [y, Ψ, c, t, Fintype.prod_option] using h_w_property l

end bounded_height_framework_2.V.height_bound_roth_theorem
