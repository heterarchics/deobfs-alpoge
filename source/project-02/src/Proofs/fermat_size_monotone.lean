module
public import Proofs.germ_derivations_valuation
public import Proofs.univariate_poly_conversion

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds (max_coeff_pderiv_le pderiv_total_degree_le_sub_one mv_polynomial_l1_norm_zero mv_polynomial_l1_norm_neg mv_polynomial_l1_norm_add_le
  mv_polynomial_l1_norm_monomial)
open Fintype (card)

namespace height_transfer_and_size_bounds

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_succ_eq_sq (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

theorem fermat_number_lower_bound (L : ℕ) : 2 ^ L + 1 ≤ size L :=
  Nat.lt_two_pow_self

theorem property_monotone_in_b {σ : Type} {X a b : ℕ} (hX : 1 ≤ X) (hab : a ≤ b) {P : MvPolynomial σ ℤ} (h : MainHypothesis X a P) :
    MainHypothesis X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right hX hab)⟩

theorem monotone_in_L {σ K : Type} [CommRing K] {X L L' : ℕ} (hX : 1 ≤ X) (hL : L ≤ L') {y : σ → K} {f : K}
    (h : field_extension_data X L y f) : field_extension_data X L' y f := by
  obtain ⟨P, hP, hs, frame_derivative_formula⟩ := h
  exact ⟨P, hP, property_monotone_in_b hX (size_monotone_inductive_step_arithmetic hL) hs, frame_derivative_formula⟩

theorem zero_matrix_exponentially_small {σ : Type} (X b : ℕ) : MainHypothesis X b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by rw [mv_polynomial_l1_norm_zero]; exact Nat.zero_le _⟩

theorem X_s {σ : Type} {X b : ℕ} (hX : 1 ≤ X) (hb : 1 ≤ b) (i : σ) :
    MainHypothesis X b (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).trans_le hb, ?_⟩
  rw [MvPolynomial.X, mv_polynomial_l1_norm_monomial]
  exact Nat.one_le_pow _ _ (by omega)

theorem rename_injective_height_transfer_and_size_bounds {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MainHypothesis X b P) {f : σ → τ}
    (hf : Function.Injective f) : MainHypothesis X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

theorem divisibility_preserved_under_coefficients {α β : Type} {X b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : MainHypothesis X b P)
    (m : α →₀ ℕ) : MainHypothesis X b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have total_coeff_degree : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (total_coeff_degree n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

theorem height_transfer_along_injection {σ τ K : Type} [CommRing K] {X L : ℕ} {z : σ → K} {w : τ → K} {φ : σ → τ}
    (hφ : Function.Injective φ) (hz : ∀ i, z i = w (φ i)) {f : K} (h : field_extension_data X L z f) : field_extension_data X L w f := by
  obtain ⟨P, hP, hs, frame_derivative_formula⟩ := h
  have hinj : Function.Injective (Option.map φ) := Option.map_injective hφ
  refine ⟨rename (Option.map φ) P, fun h0 => hP (rename_injective _ hinj (by rw [h0, map_zero])),
    rename_injective_height_transfer_and_size_bounds hs hinj, ?_⟩
  have hc : (fun o : Option τ => o.elim f w) ∘ Option.map φ = fun o => o.elim f z := by
    funext o
    cases o <;> simp [hz]
  rw [aeval_rename, hc]
  exact frame_derivative_formula

theorem height_transfer_via_surjection_on_subset {V β K : Type} [CommRing K] {X L : ℕ} (U : Finset V) (x : V → K) {g : β → V}
    (hU : ∀ v ∈ U, ∃ b, g b = v) {f : K} (h : field_extension_data X L (fun t : U => x t) f) :
    field_extension_data X L (x ∘ g) f := by
  refine height_transfer_along_injection (φ := fun t : U => Classical.choose (hU t.1 t.2)) (fun t t' h_norm_sq_nonneg => ?_)
    (fun t => ?_) h
  · have h1 := Classical.choose_spec (hU t.1 t.2)
    have h2 := Classical.choose_spec (hU t'.1 t'.2)
    exact Subtype.ext (h1.symm.trans ((congrArg g h_norm_sq_nonneg).trans h2))
  · simp only [Function.comp_apply, Classical.choose_spec (hU t.1 t.2)]

theorem height_elimination_with_algebraic_independence {α ι K S : Type} [Field K] [CommRing S] [Algebra S K] {X L : ℕ} {w : α → K}
    {y : ι → K} {f : K} (hw : AlgebraicIndependent S w) (lift : Option ι → S)
    (hlift : ∀ o, algebraMap S K (lift o) = o.elim f y) (h : field_extension_data X L (Sum.elim w y) f) : field_extension_data X L y f := by
  obtain ⟨P, hP, hs, frame_derivative_formula⟩ := h
  set e : Option (α ⊕ ι) → α ⊕ Option ι := fun o => o.elim (Sum.inr none) (Sum.elim Sum.inl fun l => Sum.inr (some l))
  have he : Function.Injective e := by
    rintro (_ | a | l) (_ | a' | l') h <;> simp_all [e]
  set P₂ := sumAlgEquiv ℤ α (Option ι) (rename e P)
  have hP₂ : P₂ ≠ 0 := by
    simp only [P₂, ne_eq, EmbeddingLike.map_eq_zero_iff]
    intro h0
    exact hP (rename_injective _ he (by rw [h0, map_zero]))
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hP₂
  have key : ∀ R : MvPolynomial (α ⊕ Option ι) ℤ,
      aeval w (map (aeval lift).toRingHom (sumAlgEquiv ℤ α (Option ι) R)) =
        aeval (Sum.elim w fun o => algebraMap S K (lift o)) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => rw [sumAlgEquiv_C_inl]; simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      rcases n with i | j
      · simp [sumAlgEquiv_X_inl]
      · simp [sumAlgEquiv_X_inr]
  have house_zero_eq_zero_house_function_and_theta_polynomials : map (aeval lift).toRingHom P₂ = 0 := by
    refine algebraicIndependent_iff_injective_aeval.mp hw ?_
    have hc : (Sum.elim w fun o => algebraMap S K (lift o)) ∘ e = fun o => o.elim f (Sum.elim w y) := by
      funext o
      rcases o with _ | a | l <;> simp [e, hlift]
    rw [key, map_zero, aeval_rename, hc]
    exact frame_derivative_formula
  have complex_sign_to_zmod2 : ∀ c : MvPolynomial (Option ι) ℤ, aeval (fun o => o.elim f y) c = algebraMap S K (aeval lift c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, hlift]
  refine ⟨P₂.coeff m, hm, divisibility_preserved_under_coefficients (rename_injective_height_transfer_and_size_bounds hs he) m, ?_⟩
  rw [complex_sign_to_zmod2]
  have := congrArg (fun q => q.coeff m) house_zero_eq_zero_house_function_and_theta_polynomials
  have h0 : aeval lift (P₂.coeff m) = 0 := by simpa [coeff_map] using this
  rw [h0, map_zero]

theorem iterated_derivative {σ : Type} (i : σ) {X D : ℕ} {P : MvPolynomial σ ℤ} (hP : MainHypothesis X D P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ D ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height ((pderiv i)^[k] P) ≤ D ^ k * X ^ D := by
  induction k with
  | zero => exact ⟨hP.1, by simpa using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderiv_total_degree_le_sub_one _ i).trans ih.1, (max_coeff_pderiv_le _ i).trans ?_⟩
    calc _ ≤ D * (D ^ k * X ^ D) := Nat.mul_le_mul ih.1 ih.2
      _ = D ^ (k + 1) * X ^ D := by ring

theorem power_inequality {X L k : ℕ} (hX : 2 ≤ X) (hk : k ≤ size L) :
    size L ^ k * X ^ size L ≤ X ^ size (L + 1) := by
  have h1 : size L ^ k ≤ X ^ (2 ^ L * size L) :=
    calc size L ^ k ≤ size L ^ size L := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by simp [size])) hk
      _ = 2 ^ (2 ^ L * size L) := by rw [size, ← pow_mul]
      _ ≤ X ^ (2 ^ L * size L) := Nat.pow_le_pow_left hX _
  calc size L ^ k * X ^ size L ≤ X ^ (2 ^ L * size L) * X ^ size L := Nat.mul_le_mul_right _ h1
    _ = X ^ ((2 ^ L + 1) * size L) := by rw [← pow_add]; ring_nf
    _ ≤ X ^ size (L + 1) := by
      rw [size_succ_eq_sq]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (fermat_number_lower_bound L))

theorem iterated_partial_deriv_nonvanishing {σ K : Type} [Field K] [CharZero K] {X L : ℕ} {T : σ → K} (hT : AlgebraicIndependent ℚ T) (hX : 2 ≤ X)
    {g : K} (h : field_extension_data X L T g) : ∃ Q : MvPolynomial (Option σ) ℤ, MainHypothesis X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim g T) Q = 0 ∧ aeval (fun o : Option σ => o.elim g T) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := h
  set q := has_nat_size.finite_dg_structure.mv_to_poly_equiv T H with hq
  have hinj : Function.Injective (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_alg_indep_apply)
  have bounded_integral_power_and_root : q.IsRoot g := by rw [Polynomial.IsRoot, hq, has_nat_size.finite_dg_structure.eval_option_poly_eval_eq]; exact h_remaining_21
  set m := q.rootMultiplicity g with h_m_def
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos zero_character_bounded_denominator).mpr bounded_integral_power_and_root
  have kernel_nonzero : (Polynomial.derivative^[m] q).eval g ≠ 0 := by
    rw [h_m_def, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero g zero_character_bounded_denominator)
  have filter_eval_clear_denominator : m ≤ size L := by
    have total_coeff_degree : m ≤ q.natDegree := by
      by_contra h
      exact kernel_nonzero (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine total_coeff_degree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_second_component_24.1
  have tower_growth_result : ∀ k, has_nat_size.finite_dg_structure.mv_to_poly_equiv T ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', has_nat_size.finite_dg_structure.equiv_pderiv_inr_none, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterated_derivative none h_second_component_24 (m - 1)
    refine ⟨h1.trans (size_monotone_inductive_step_arithmetic (Nat.le_succ L)), h2.trans (power_inequality hX (by omega))⟩
  · rw [← has_nat_size.finite_dg_structure.eval_option_poly_eval_eq, tower_growth_result]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← has_nat_size.finite_dg_structure.eval_option_poly_eval_eq, tower_growth_result, Nat.succ_eq_add_one, hsucc]
    exact kernel_nonzero

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {σ K : Type} [Fintype σ] [Field K] [CharZero K] (d : Derivation ℚ K K) (z : σ → K)
    (Q : MvPolynomial σ ℤ) : d (aeval z Q) = ∑ i, aeval z (pderiv i Q) * d (z i) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ x, aeval z (pderiv x (p * X i)) = (if i = x then aeval z p else 0) + z i * aeval z (pderiv x p) := by
      intro x
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring

theorem partial_derivative_relation_via_derivations {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K] (D : σ → Derivation ℚ K K)
    {T : σ → K} (hD : ∀ i j, D i (T j) = if i = j then 1 else 0) {g : K} {Q : MvPolynomial (Option σ) ℤ}
    (hQ : aeval (fun o : Option σ => o.elim g T) Q = 0) (i : σ) :
    aeval (fun o : Option σ => o.elim g T) (pderiv (some i) Q) =
      -(aeval (fun o : Option σ => o.elim g T) (pderiv none Q) * D i g) := by
  have h := derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (D i) (fun o : Option σ => o.elim g T) Q
  rw [hQ, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  linear_combination -h

theorem pderiv_rename_irrelevant_var {σ V : Type} {φ : σ → V} {v : V} (frame_derivative_formula : v ∉ Set.range φ) (Q : MvPolynomial σ ℤ) :
    pderiv v (rename φ Q) = 0 := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have : φ i ≠ v := fun h => frame_derivative_formula ⟨i, h⟩
    simp [hp, pderiv_X, this]

theorem pderiv_rename_injective_approximation_algebraic_properties {σ V K : Type} [Fintype σ] [Fintype V] [CommRing K] {φ : σ → V}
    (hφ : Function.Injective φ) (c x : V → K) (Q : MvPolynomial σ ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename φ Q)) = ∑ i, c (φ i) * aeval (x ∘ φ) (pderiv i Q) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun v frame_derivative_formula => ?_) (fun i => ?_)).symm
  · rw [pderiv_rename_irrelevant_var frame_derivative_formula, map_zero, mul_zero]
  · rw [pderiv_rename hφ, aeval_rename]


theorem one_plus_power_le_next_power {X : ℕ} (hX : 2 ≤ X) (L : ℕ) : 1 + X ^ size L ≤ X ^ size (L + 1) := by
  have h2 : 2 ≤ size L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow))
  have h1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  calc 1 + X ^ size L ≤ X ^ size L * X := by nlinarith
    _ = X ^ (size L + 1) := (pow_succ _ _).symm
    _ ≤ X ^ size (L + 1) := Nat.pow_le_pow_right (by omega) (by rw [size_succ_eq_sq]; nlinarith)

theorem size_L_at_least_one (L : ℕ) : 1 ≤ size L := Nat.one_le_two_pow

theorem char_poly_eval_bound {a s : ℕ} {ι : Type} [Fintype ι] (hsa : s ≤ a) (hι : card ι ≤ 2 ^ a) :
    card (Option (Fin s ⊕ ι)) ≤ 2 ^ (a + 2) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  rw [pow_add]
  omega

def option_elim_to_sum {s : ℕ} {ι : Type} (l : ι) (o : Option (Fin s)) : Option (Fin s ⊕ ι) := some (o.elim (Sum.inr l) Sum.inl)

theorem injective_option_elim_map {s : ℕ} {ι : Type} (l : ι) : Function.Injective (option_elim_to_sum (s := s) l) := by
  rintro (_ | j) (_ | j') h <;> simp_all [option_elim_to_sum]

theorem pderiv_rename_option_decomposition {s : ℕ} {ι K : Type} [Fintype ι] [CommRing K] (l : ι) (c x : Option (Fin s ⊕ ι) → K)
    (Q : MvPolynomial (Option (Fin s)) ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename (option_elim_to_sum l) Q)) = c (some (Sum.inr l)) * aeval (x ∘ option_elim_to_sum l) (pderiv none Q) +
      ∑ j, c (some (Sum.inl j)) * aeval (x ∘ option_elim_to_sum l) (pderiv (some j) Q) := by
  rw [pderiv_rename_injective_approximation_algebraic_properties (injective_option_elim_map l), Fintype.sum_option]
  rfl

theorem of_polynomial (jacobian_nondegenerate : germ_height_propagation) {a X L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {T : Fin s → K} {y : ι → K} (hT : AlgebraicIndependent ℚ T) (hsa : s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X)
    (hι : card ι ≤ 2 ^ a) (hy : ∀ l, field_extension_data X L T (y l)) (P : MvPolynomial ι ℤ) (hP : MainHypothesis X (size L) P) :
    field_extension_data X (L + threshold_power a 1) T (aeval y P) := by
  classical
  choose Q hQs h_log_height_nonneg_2 h_q_plus_one_bound using fun l => iterated_partial_deriv_nonvanishing hT hX (hy l)
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim (aeval y P) (Sum.elim T y)
  have hxe : ∀ l, x ∘ option_elim_to_sum l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  set ψ : ι → Option (Fin s ⊕ ι) := fun l => some (Sum.inr l)
  have hψ : Function.Injective ψ := fun l l' h => by simpa [ψ] using h
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ :=
    fun v => v.elim (MvPolynomial.X none - rename ψ P) (Sum.elim (fun _ => 0) fun l => rename (option_elim_to_sum l) (Q l))
   
  set U : Finset (Option (Fin s ⊕ ι)) := Finset.univ.image fun j => some (Sum.inl j)
  have hρ : ∀ v, MainHypothesis X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · have hr := rename_injective_height_transfer_and_size_bounds hP hψ
      refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
      · rw [totalDegree_X]; exact size_L_at_least_one _
      · exact hr.1.trans (size_monotone_inductive_step_arithmetic (Nat.le_succ L))
      · show mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.X none - rename ψ P) ≤ _
        rw [sub_eq_add_neg]
        refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
        rw [mv_polynomial_l1_norm_neg, MvPolynomial.X, mv_polynomial_l1_norm_monomial]
        exact (Nat.add_le_add_left hr.2 _).trans (one_plus_power_le_next_power hX L)
    · exact zero_matrix_exponentially_small _ _
    · exact rename_injective_height_transfer_and_size_bounds (hQs l) (injective_option_elim_map l)
  have jacobian_nondegen : jacobian_nondegeneracy_algebraic_independence_bounding U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · have h_last_26 : x ∘ ψ = y := rfl
        show aeval x (MvPolynomial.X none - rename ψ P) = 0
        rw [map_sub, aeval_X, aeval_rename, h_last_26]
        exact sub_self _
      · show aeval x 0 = 0
        exact map_zero _
      · show aeval x (rename (option_elim_to_sum l) (Q l)) = 0
        rw [aeval_rename, hxe]
        exact h_log_height_nonneg_2 l
    · have hinl : ∀ j, c (some (Sum.inl j)) = 0 := fun j =>
        hc0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hinr : ∀ l, c (some (Sum.inr l)) = 0 := by
        intro l
        have h := hc (some (Sum.inr l)) (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (option_elim_to_sum l) (Q l))) = 0 at h
        rw [pderiv_rename_option_decomposition, hxe] at h
        simp only [hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (h_q_plus_one_bound l)
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (MvPolynomial.X none - rename ψ P)) = 0 at h
        simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at h
        rw [pderiv_rename_injective_approximation_algebraic_properties hψ] at h
        simp only [ψ, hinr, zero_mul, Finset.sum_const_zero, sub_zero, pderiv_X, Pi.single_apply] at h
        simpa using h
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := jacobian_nondegenerate a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (char_poly_eval_bound hsa hι) (by omega) hX hρ
    (X_s (by omega) (size_L_at_least_one _) none) jacobian_nondegen
  rw [aeval_X] at hS
  have hS' := height_transfer_via_surjection_on_subset U x (g := fun j : Fin s => some (Sum.inl j))
    (fun v frame_derivative_formula => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp frame_derivative_formula; exact ⟨j, rfl⟩) hS
  refine monotone_in_L (by omega) ?_ hS'
  simp only [threshold_power, pow_one]
  omega

theorem transcendence_basis_measure_preservation (h_dual_derivations : dual_derivations_exist_diophantine_approximation_framework_2) (h_intro_38 : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (jacobian_nondegenerate : germ_height_propagation) {a X L s : ℕ}
    {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K} {y : ι → K} (hT : IsTranscendenceBasis ℚ T)
    (hsa : s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, field_extension_data X L T (y l)) {f : K}
    (hf : field_extension_data X L T f) (hyi : AlgebraicIndependent ℚ y) (bilinear_form_add_left_pointwise_product_bilinear_shift : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f) :
    field_extension_data X (L + threshold_power a 1) y f := by
  classical
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y ∪ Set.range T)) K :=
    AlgebraicIndependent.matroid_spanning_iff.mp
      ((AlgebraicIndependent.matroid_spanning_iff.mpr hT.isAlgebraic).superset Set.subset_union_right
        (Set.subset_univ _))
  obtain ⟨u, h_y_le_u_sq, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range y)
    (Set.range y ∪ Set.range T) Set.subset_union_left hyi.to_subtype_range
  set B : Set (Fin s) := {j | T j ∈ u ∧ T j ∉ Set.range y}
  set w : B → K := fun b => T b
  have hginj : Function.Injective (Sum.elim w y) :=
    Function.Injective.sumElim (hT.1.injective.comp Subtype.val_injective) hyi.injective
      fun b l h => b.2.2 ⟨l, h.symm⟩
  have hrange : Set.range (Sum.elim w y) = u := by
    rw [Set.Sum.elim_range]
    ext z
    constructor
    · rintro (⟨b, rfl⟩ | ⟨l, rfl⟩)
      · exact b.2.1
      · exact h_y_le_u_sq ⟨l, rfl⟩
    · intro hz
      by_cases hzy : z ∈ Set.range y
      · exact Or.inr hzy
      · rcases hut hz with h | ⟨j, rfl⟩
        · exact absurd h hzy
        · exact Or.inl ⟨⟨j, hz, hzy⟩, rfl⟩
  have hbasis : IsTranscendenceBasis ℚ (Sum.elim w y) := (isTranscendenceBasis_subtype_range hginj).1 (hrange ▸ hu)
  have card_lt_bound : card B + card ι = s := by
    have h := hbasis.cardinalMk_eq hT
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin] at h
    exact_mod_cast h
  have card_eq_n : card {j // j ∉ B} = card ι := by
    have h1 := Fintype.card_subtype_compl (p := (· ∈ B))
    have h2 : card {j // j ∈ B} = card B := Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_fin] at h1
    omega
  have e : {j // j ∉ B} ≃ ι := Fintype.equivOfCardEq card_eq_n
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  have hgbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Sum.elim w y) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hbasis
  obtain ⟨D, -, hD⟩ := h_dual_derivations K ⊥ s T hbot
  choose Q hQs h_log_height_nonneg_2 h_q_plus_one_bound using fun l => iterated_partial_deriv_nonvanishing hT.1 hX (hy l)
  obtain ⟨quasi_parallelogram_law, h_smoothness, h_deriv_result, h_nonvanishing_15⟩ := iterated_partial_deriv_nonvanishing hT.1 hX hf
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim f (Sum.elim T y)
  have hxe : ∀ l, x ∘ option_elim_to_sum l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  have hφ : Function.Injective (Option.map (Sum.inl : Fin s → Fin s ⊕ ι)) := Option.map_injective Sum.inl_injective
  have hxf : x ∘ Option.map Sum.inl = fun o => o.elim f T := by
    funext o; cases o <;> rfl
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ := fun v => v.elim (rename (Option.map Sum.inl) quasi_parallelogram_law)
    (Sum.elim (fun j => if h : j ∈ B then 0 else rename (option_elim_to_sum (e ⟨j, h⟩)) (Q (e ⟨j, h⟩))) fun _ => 0)
  set U : Finset (Option (Fin s ⊕ ι)) :=
    Finset.univ.filter fun v => v.elim False (Sum.elim (fun j => j ∈ B) fun _ => True)
  have hρ : ∀ v, MainHypothesis X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · exact rename_injective_height_transfer_and_size_bounds h_smoothness hφ
    · show MainHypothesis X _ (if h : j ∈ B then 0 else _)
      split_ifs
      · exact zero_matrix_exponentially_small _ _
      · exact rename_injective_height_transfer_and_size_bounds (hQs _) (injective_option_elim_map _)
    · exact zero_matrix_exponentially_small _ _
  have h_rho_eq : ∀ j (hj : j ∉ B), ρ (some (Sum.inl j)) = rename (option_elim_to_sum (e ⟨j, hj⟩)) (Q (e ⟨j, hj⟩)) := fun j hj => by
    simp [ρ, hj]
  have jacobian_nondegen : jacobian_nondegeneracy_algebraic_independence_bounding U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · show aeval x (rename (Option.map Sum.inl) quasi_parallelogram_law) = 0
        rw [aeval_rename, hxf]
        exact h_deriv_result
      · by_cases hj : j ∈ B
        · simp [ρ, hj]
        · rw [h_rho_eq j hj, aeval_rename, hxe]
          exact h_log_height_nonneg_2 _
      · show aeval x 0 = 0
        exact map_zero _
    · have hinr : ∀ l, c (some (Sum.inr l)) = 0 := fun l => hc0 _ (by simp [U])
      have h_c_zero : ∀ j ∈ B, c (some (Sum.inl j)) = 0 := fun j hj => hc0 _ (by simp [U, hj])
      have height_bound_bilinear : ∀ l, ∑ j, c (some (Sum.inl j)) * D j (y l) = 0 := by
        intro l
        obtain ⟨⟨j, hj⟩, rfl⟩ := e.surjective l
        have h := hc (some (Sum.inl j)) (by simp [U, hj])
        rw [h_rho_eq j hj, pderiv_rename_option_decomposition, hxe, hinr, zero_mul, zero_add] at h
        simp only [partial_derivative_relation_via_derivations D hD (h_log_height_nonneg_2 _)] at h
        have h2 : -aeval (fun o : Option (Fin s) => o.elim (y (e ⟨j, hj⟩)) T) (pderiv none (Q (e ⟨j, hj⟩))) *
            ∑ j', c (some (Sum.inl j')) * D j' (y (e ⟨j, hj⟩)) = 0 := by
          rw [Finset.mul_sum, ← h]
          exact Finset.sum_congr rfl fun j' _ => by ring
        exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (h_q_plus_one_bound _))
      set d : Derivation ℚ K K := ∑ j, c (some (Sum.inl j)) • D j
      have hd : ∀ z, d z = ∑ j, c (some (Sum.inl j)) * D j z := fun z => by
        simp [d]
      have moller_character_formula : d = 0 := by
        refine h_intro_38 K ⊥ K (B ⊕ ι) (Sum.elim w y) hgbot d (fun z hz => ?_) (fun i => ?_)
        · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
          exact d.map_algebraMap q
        · rcases i with b | l
          · show d (T b) = 0
            rw [hd]
            simp [hD, h_c_zero b.1 b.2]
          · exact (hd _).trans (height_bound_bilinear l)
      have hinl : ∀ j, c (some (Sum.inl j)) = 0 := by
        intro j
        have h := hd (T j)
        rw [moller_character_formula] at h
        simp [hD] at h
        exact h.symm
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (Option.map Sum.inl) quasi_parallelogram_law)) = 0 at h
        rw [pderiv_rename_injective_approximation_algebraic_properties hφ, Fintype.sum_option, hxf] at h
        simp only [Option.map_none, Option.map_some, hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h_nonvanishing_15
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := jacobian_nondegenerate a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (char_poly_eval_bound hsa hι) (by omega) hX hρ
    (X_s (by omega) (size_L_at_least_one _) none) jacobian_nondegen
  rw [aeval_X] at hS
  have hS' := height_transfer_via_surjection_on_subset U x (g := Sum.elim (fun b : B => some (Sum.inl b.1)) fun l => some (Sum.inr l))
    (fun v frame_derivative_formula => by
      rcases v with _ | j | l
      · simp [U] at frame_derivative_formula
      · exact ⟨Sum.inl ⟨j, by simpa [U] using frame_derivative_formula⟩, rfl⟩
      · exact ⟨Sum.inr l, rfl⟩) hS
  have hxg : x ∘ Sum.elim (fun b : B => some (Sum.inl b.1)) (fun l => some (Sum.inr l)) = Sum.elim w y := by
    funext i; rcases i with b | l <;> rfl
  rw [hxg] at hS'
  set R := Algebra.adjoin ℚ (Set.range y)
  have h_partial_choice : AlgebraicIndependent R w := (AlgebraicIndependent.sumElim_iff.mp hbasis.1).2
  have : Algebra.IsAlgebraic R (Algebra.adjoin R {f}) :=
    (Subalgebra.isAlgebraic_iff _).mp (Algebra.isAlgebraic_adjoin_singleton_iff.mpr bilinear_form_add_left_pointwise_product_bilinear_shift)
  have w_in_s : AlgebraicIndependent (Algebra.adjoin R {f}) w := h_partial_choice.extendScalars _
  have hT' := height_elimination_with_algebraic_independence w_in_s
    (fun o => o.elim ⟨f, Algebra.self_mem_adjoin_singleton R f⟩
      fun l => algebraMap R _ ⟨y l, Algebra.subset_adjoin ⟨l, rfl⟩⟩)
    (by rintro (_ | l) <;> rfl) hS'
  refine monotone_in_L (by omega) ?_ hT'
  simp only [threshold_power, pow_one]
  omega

end height_transfer_and_size_bounds

theorem main_module_instance_height_bound_roth_theorem : height_transfer_and_size_bounds := by
  intro h_dual_derivations h_intro_38 jacobian_nondegenerate a X L s K ι _ _ _ T y hT hsa h_a_le_l hX hι hy
  exact ⟨fun P hP => height_transfer_and_size_bounds.of_polynomial jacobian_nondegenerate hT.1 hsa h_a_le_l hX hι hy P hP,
    fun f hf hyi bilinear_form_add_left_pointwise_product_bilinear_shift => height_transfer_and_size_bounds.transcendence_basis_measure_preservation h_dual_derivations h_intro_38 jacobian_nondegenerate hT hsa h_a_le_l hX hι hy hf hyi bilinear_form_add_left_pointwise_product_bilinear_shift⟩

end bounded_height_framework.V.height_bound_roth_theorem
