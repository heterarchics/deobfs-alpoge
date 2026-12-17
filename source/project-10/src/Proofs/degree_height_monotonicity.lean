module
public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma evaluation_exponent_monotone {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma degree_bound_of_one_bounded_complexity_framework {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma rename_preserved {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private lemma pderiv_doubles_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent (2 * g) (pderiv i P) := by
  classical
  have hmem : ∀ m ∈ (pderiv i P).support, m + Finsupp.single i 1 ∈ P.support := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have total_coeff_degree : ∀ m ∈ (pderiv i P).support, m i + 1 ≤ g := fun m hm ↦ by
    have h := (monomial_le_degreeOf i (hmem m hm)).trans
      ((degreeOf_le_totalDegree P i).trans hP.1)
    simpa using h
  refine ⟨Finset.sup_le fun m hm ↦ ?_, ?_⟩
  · have h := le_totalDegree (hmem m hm)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl] at h
    have := hP.1
    change (m.sum fun _ e ↦ e) ≤ 2 * g
    omega
  · calc ∑ m ∈ (pderiv i P).support, ((pderiv i P).coeff m).natAbs
        ≤ ∑ m ∈ (pderiv i P).support, g * (P.coeff (m + Finsupp.single i 1)).natAbs := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hc : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
          rw [coeff_pderiv, Int.natAbs_mul, hc, mul_comm]
          exact Nat.mul_le_mul_right _ (total_coeff_degree m hm)
      _ = g * ∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs := by
          rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h ↦ add_right_cancel h]
      _ ≤ g * 2 ^ g := by
          refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset fun m hm ↦ ?_).trans hP.2)
          obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
          exact hmem m' hm'
      _ ≤ 2 ^ (2 * g) := by
          rw [two_mul, pow_add]
          exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private lemma monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma iterate_grow_monotone_two_arg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j a b : ℕ} (hij : i ≤ j) (hab : a ≤ b) :
    G^[i] a ≤ G^[j] b :=
  (Function.monotone_iterate_of_id_le (monotone_growth_bound hG) hij a).trans (hG.1.iterate j hab)

private lemma iterate_sum_product_bound_height_bound_implication_chain {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hij : i < j)
    (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[j] b ∧ x * y ≤ G^[j] b := by
  suffices h : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b from
    ⟨h.1.trans (iterate_grow_monotone_two_arg hG hij le_rfl), h.2.trans (iterate_grow_monotone_two_arg hG hij le_rfl)⟩
  rw [Function.iterate_succ_apply']
  have h1 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 (G^[i] b)
  have h3 := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private lemma union_height_bound_implication_chain {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {a b : ℕ}
    {s t : Finset K} (hs : bounded_family_operations a y s) (ht : bounded_family_operations b y t) : bounded_family_operations (a + b) y (s ∪ t) :=
  ⟨(Finset.card_union_le s t).trans (Nat.add_le_add hs.1 ht.1), fun x hx ↦
    (Finset.mem_union.1 hx).elim (fun h ↦ monotone_in_degree_parameter_height_bound_implication_chain (Nat.le_add_right a b) (hs.2 x h))
      fun h ↦ monotone_in_degree_parameter_height_bound_implication_chain (Nat.le_add_left b a) (ht.2 x h)⟩

private lemma image_bound {τ ι K : Type} [Field K] [DecidableEq K] [Fintype ι] {y : τ → K} {a : ℕ}
    (f : ι → K) (hf : ∀ i, bounded_dependence_with_constant a y (f i)) (hc : card ι ≤ a) :
    bounded_family_operations a y (Finset.univ.image f) :=
  ⟨Finset.card_image_le.trans (by simpa using hc), by simpa using hf⟩

private lemma monotone_bound_height_bound_implication_chain {τ K : Type} [Field K] {y : τ → K} {a b : ℕ} {s : Finset K} (h : a ≤ b)
    (hs : bounded_family_operations a y s) : bounded_family_operations b y s :=
  ⟨hs.1.trans h, fun x hx ↦ monotone_in_degree_parameter_height_bound_implication_chain h (hs.2 x hx)⟩

private lemma val_eq_phi_on_sub {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private lemma valuation_one_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_on_sub z (one_mem z.A)]
  exact map_one z.φ

private lemma valuation_zero_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_on_sub z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuation_multiplicative_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_on_sub z (mul_mem hx hy), val_eq_phi_on_sub z hx, val_eq_phi_on_sub z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma ultrafilter_val_inv {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := valuation_multiplicative_height_bound_algebraic_independence z hy hi
  rw [mul_inv_cancel₀ h0, valuation_one_height_bound_algebraic_independence] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma valuation_sum_mem_and_additive {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : valuation_data_diophantine_approximation_framework_2 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [val_eq_phi_on_sub z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (val_eq_phi_on_sub z (hf i)).symm

private lemma valuation_aeval_mem_and_commutes {ι K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_spec_map_eq : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_spec_map_eq P : K) = aeval w P := comp_aeval_apply h_spec_map_eq z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_spec_map_eq P) = aeval (fun l ↦ z.φ (h_spec_map_eq l)) P :=
    comp_aeval_apply h_spec_map_eq z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval h_spec_map_eq P).2, ?_⟩
  rw [← h1, val_eq_phi_on_sub z (aeval h_spec_map_eq P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (val_eq_phi_on_sub z (hw l)).symm))

private lemma valuation_commutes_with_det {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : valuation_data_diophantine_approximation_framework_2 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set canonical_measure_existence_and_properties : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (canonical_measure_existence_and_properties.det : K) = M.det :=
    (RingHom.map_det z.A.subtype canonical_measure_existence_and_properties).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, val_eq_phi_on_sub z canonical_measure_existence_and_properties.det.2]
  refine (RingHom.map_det z.φ canonical_measure_existence_and_properties).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (val_eq_phi_on_sub z (hM i j)).symm)

private lemma derivation_aeval_chain_rule_approximation_maps {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma schmidt_subspace_main_height_bound_implication_chain {e : ℕ → ℕ} {card_le_pow_self : ℕ → ℕ → ℕ} (hF : auxiliary_height_bound_multivariable e card_le_pow_self) (P : Pair)
    (T : Fin P.n → Fin (P.M + 1)) (hD : pair_orthogonality_condition P T) {B : Type} [Fintype B]
    (u : B → Fin P.n → P.K) (polynomial_evaluation_and_height : B × Fin P.n → MvPolynomial (Option (Fin P.n)) ℤ) (log2_color_count : ℕ)
    (hcard : P.n + card B * P.n ≤ log2_color_count) (hb : ∀ p, main_estimates_and_descent log2_color_count (polynomial_evaluation_and_height p))
    (h0 : ∀ p, aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (polynomial_evaluation_and_height p) = 0)
    {F : Type} [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) (hxA : ∀ t, P.x (T t) ∈ z.A)
    (h_u_leq_abs_a : ∀ β i, u β i ∈ z.A) (inv_in_za : ∀ β i, (u β i)⁻¹ ∈ z.A)
    (h_val_nonneg : ∀ s β i, P.shift_deriv s (u β i) ∈ z.A) (left_kernel_of_one_minus_eps : ∀ β, z.val (P.determinant_ratio (u β)) ≠ 0)
    (hq : ∀ p, z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (polynomial_evaluation_and_height p))) ≠ 0) :
    has_small_degree_annihilator (e log2_color_count) (fun i ↦ z.val (P.x (T i))) ∨ ∀ a b,
      height_sum_diophantine_approximation_framework_2_2 (fun β ↦ z.val (P.determinant_ratio (u β))) (fun β i ↦ z.val (u β i)) a b ≤
        (1 / (log2_color_count + 1) : ℝ) * (∑ t, logHeight₁ (z.val (P.x (T t))) +
          ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2))) +
        card_le_pow_self log2_color_count (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ left_kernel_of_one_minus_eps β (by
    have h' : P.determinant_ratio (u β) = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]
    rw [h', valuation_zero_height_bound_algebraic_independence])
  set Y : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t ↦ P.x (T t)) fun p ↦ u p.1 p.2 with hY
  have y_in_z_set : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr p => exact h_u_leq_abs_a _ _
  have h_d_le_pow : ∀ s l, P.shift_deriv s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t =>
      change P.shift_deriv s (P.x (T t)) ∈ z.A
      rw [hD t s]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | inr p => exact h_val_nonneg s p.1 p.2
  let emb : B × Fin P.n → Option (Fin P.n) → Fin P.n ⊕ B × Fin P.n := fun p o ↦
    o.elim (.inr p) .inl
  have h_next_component : ∀ p, Function.Injective (emb p) := by
    intro p a b h
    cases a <;> cases b <;> simp_all [emb]
  have tau_im_bound : ∀ p, Y ∘ emb p = fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T) := fun p ↦
    funext fun o ↦ by cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p ↦ rename (emb p) (polynomial_evaluation_and_height p)
  have h_delta_bound_2 : ∀ p, aeval Y (ρ p) = 0 := fun p ↦ by
    change aeval Y (rename (emb p) (polynomial_evaluation_and_height p)) = 0
    rw [aeval_rename, tau_im_bound]
    exact h0 p
  let X : Fin P.n ⊕ B × Fin P.n → F := fun l ↦ z.val (Y l)
  let v : Fin P.n → Fin P.n ⊕ B × Fin P.n → F := fun s l ↦ z.val (P.shift_deriv s (Y l))
  have htan : trivial_square_zero_spec ρ X v := by
    refine ⟨fun p ↦ ?_, ?_, fun s t ↦ ?_, fun s p ↦ ?_⟩
    · exact (valuation_aeval_mem_and_commutes z Y y_in_z_set (ρ p)).2.symm.trans (by rw [h_delta_bound_2, valuation_zero_height_bound_algebraic_independence])
    · have hdiag : (Matrix.of fun p p' ↦ aeval X (pderiv (Sum.inr p') (ρ p))) =
          Matrix.diagonal fun p ↦
            z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (polynomial_evaluation_and_height p))) := by
        ext p p'
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval X (pderiv (emb p none) (rename (emb p) (polynomial_evaluation_and_height p))) = _
          rw [pderiv_rename (h_next_component p)]
          exact (valuation_aeval_mem_and_commutes z Y y_in_z_set _).2.symm.trans (congrArg z.val (by rw [aeval_rename, tau_im_bound]))
        · have h' : Sum.inr p' ∉ (rename (emb p) (polynomial_evaluation_and_height p)).vars := fun boolean_component_weight ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ boolean_component_weight)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval X (pderiv (Sum.inr p') (rename (emb p) (polynomial_evaluation_and_height p))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun p _ ↦ hq p
    · change z.val (P.shift_deriv s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [valuation_one_height_bound_algebraic_independence]
      · simp [h, Ne.symm h, valuation_zero_height_bound_algebraic_independence]
    · have hch := derivation_aeval_chain_rule_approximation_maps (P.shift_deriv s) Y (ρ p)
      rw [h_delta_bound_2, map_zero] at hch
      rw [← valuation_zero_height_bound_algebraic_independence z, hch, valuation_sum_mem_and_additive z _ fun l ↦ mul_mem (valuation_aeval_mem_and_commutes z Y y_in_z_set _).1 (h_d_le_pow s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [valuation_multiplicative_height_bound_algebraic_independence z (valuation_aeval_mem_and_commutes z Y y_in_z_set _).1 (h_d_le_pow s l), (valuation_aeval_mem_and_commutes z Y y_in_z_set _).2]
      exact mul_comm _ _
  have det_ratio_eq : ∀ β, cauchy_determinant X v (fun s ↦ Sum.inr (β, s)) = z.val (P.determinant_ratio (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.shift_deriv s (u β t)) / z.val (u β t)).det = _
    rw [Pair.determinant_ratio, valuation_commutes_with_det z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, valuation_multiplicative_height_bound_algebraic_independence z (h_val_nonneg s β t) (inv_in_za β t),
        (ultrafilter_val_inv z (h_u_leq_abs_a β t) (inv_in_za β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_val_nonneg j β i) (inv_in_za β i)
  have hsum : ∑ l, logHeight₁ (X l) = ∑ t, logHeight₁ (z.val (P.x (T t))) +
      ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) := Fintype.sum_sum_type _
  rcases hF log2_color_count (Fin P.n) (B × Fin P.n) ρ (by simpa using hcard)
    (fun p ↦ rename_preserved (h_next_component p) (hb p)) F X v htan with hex | opaque_X_property_from_group_data
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := opaque_X_property_from_group_data (fun w s ↦ Sum.inr (a w, s)) (fun w s ↦ Sum.inr (b w, s))
      (fun w ↦ by rw [det_ratio_eq]; exact left_kernel_of_one_minus_eps _) (fun w ↦ by rw [det_ratio_eq]; exact left_kernel_of_one_minus_eps _)
    have bilinear_form_sub_left : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant X v) (fun I s ↦ X (I s)) (fun w s ↦ Sum.inr (a w, s))
        (fun w s ↦ Sum.inr (b w, s)) =
        height_sum_diophantine_approximation_framework_2_2 (fun β ↦ z.val (P.determinant_ratio (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [height_sum_diophantine_approximation_framework_2_2, det_ratio_eq]
      rfl
    rw [← bilinear_form_sub_left, ← hsum]
    exact h

private lemma weighted_sum_inequality_height_bound_implication_chain {σ ι : Type} [Fintype σ] [Fintype ι] (a : σ → ℝ) (b : ι → ℝ)
    {H d c m L C D : ℝ} {g log2_color_count : ℕ} (ha : ∀ t, a t ≤ H) (hb : ∀ p, b p ≤ c * (d + m * H))
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hc : 0 ≤ c) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hK : (card σ + card ι * c * m) * (g + 1) ≤ log2_color_count + 1) (hC : d + C ≤ D) :
    (1 / (log2_color_count + 1) : ℝ) * (∑ t, a t + ∑ p, b p) + C * (1 + L) ≤
      (1 / (g + 1) : ℝ) * H + D * (1 + L) := by
  have h1 : ∑ t, a t ≤ card σ * H := by
    calc ∑ t, a t ≤ ∑ _t : σ, H := Finset.sum_le_sum fun t _ ↦ ha t
      _ = card σ * H := by simp
  have h2 : ∑ p, b p ≤ card ι * (c * m * (d + H)) := by
    calc ∑ p, b p ≤ ∑ _p : ι, c * m * (d + H) := Finset.sum_le_sum fun p _ ↦ (hb p).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hc hd),
            mul_le_mul_of_nonneg_left hm (mul_nonneg hc hH)])
      _ = card ι * (c * m * (d + H)) := by simp
  have hS : ∑ t, a t + ∑ p, b p ≤ (card σ + card ι * c * m) * (d + H) := by
    have : (card σ : ℝ) * H ≤ card σ * (d + H) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    nlinarith
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hgs : (0 : ℝ) < log2_color_count + 1 := by positivity
  have h3 : (1 / (log2_color_count + 1) : ℝ) * (∑ t, a t + ∑ p, b p) ≤ (1 / (g + 1) : ℝ) * (d + H) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
    have d_le_h : 0 ≤ d + H := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hK d_le_h]
  have h4 : (1 / (g + 1) : ℝ) * d ≤ d * (1 + L) := by
    rw [one_div_mul_eq_div]
    exact (div_le_self hd (by linarith)).trans (by nlinarith)
  have h5 : (d + C) * (1 + L) ≤ D * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

theorem implication_chain_step_twelve : lift_valuation_bound := by
  classical
  intro G G' hL hS hR hF g P T B _ u hP hD hB hu left_kernel_of_one_minus_eps
  obtain ⟨h_extra_17, h_main_apply, -, -, -, -, term_ccqlzs, h_sigma_eval_sub, -⟩ := hS
  have hG := hL.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_g_dominates : g + 1 ≤ G g := by
    have h1 : (g + 2) ^ 1 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    simp only [pow_one] at h1
    omega
  have hM : P.M + 1 ≤ G^[1] g := by have := hP.1; change _ ≤ G g; omega
  have hn1 : P.n ≤ G^[1] g := hn.trans hM
  have hB1 : card B ≤ G^[1] g := hB.trans (monotone_growth_bound hG g)
  have hg1 : g + 1 ≤ G^[1] g := h_g_dominates
  have lv : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h ↦ iterate_grow_monotone_two_arg hG h le_rfl
  have hx : ∀ b, bounded_dependence_with_constant g E.y (P.x b) := hP.2.2.1
  obtain ⟨-, -, -, -, -, h_ce_upper⟩ := h_extra_17 E g (P.x 0) (P.x 0) (hx 0) (hx 0)
  have hu1 : ∀ β i, bounded_dependence_with_constant (G g) E.y (u β i) := fun β i ↦
    (h_main_apply E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hdy : ∀ s t, bounded_dependence_with_constant (G g) E.y (P.shift_deriv s (E.y t)) := fun s t ↦ by
    change bounded_dependence_with_constant (G g) E.y (P.shift_deriv s (P.x (T t)))
    rw [hD t s]
    split_ifs
    · simpa using h_ce_upper 1 (by simpa using Nat.one_le_two_pow)
    · simpa using h_ce_upper 0 (by simp)
  have hdu : ∀ s β i, bounded_dependence_with_constant (G (G g)) E.y (P.shift_deriv s (u β i)) := fun s β i ↦
    h_sigma_eval_sub E (G g) (P.shift_deriv s) (u β i) ⟨by change card (Fin P.n) ≤ G g; simpa using hn1,
      by change card (Fin P.n) ≤ G g; simpa using hn1, hdy s⟩ (hu1 β i)
  have hui : ∀ β i, bounded_dependence_with_constant (G (G g)) E.y (u β i)⁻¹ := fun β i ↦
    (h_extra_17 E (G g) _ _ (hu1 β i) (hu1 β i)).2.2.2.1
  have h_p_divides : ∀ β i s, bounded_dependence_with_constant (G (G (G g))) E.y (P.shift_deriv s (u β i) / u β i) := fun β i s ↦ by
    rw [div_eq_mul_inv]
    exact (h_extra_17 E (G (G g)) _ _ (hdu s β i) (hui β i)).2.1
  have hJs : ∀ β, bounded_dependence_with_constant (G (G (G (G g)))) E.y (P.determinant_ratio (u β)) := fun β ↦
    (h_main_apply E (G (G (G g))) (Fin P.n)).2 _ (by simpa using hn1.trans (lv (by norm_num : 1 ≤ 3)))
      fun i s ↦ h_p_divides β i s
  have hJi : ∀ β, bounded_dependence_with_constant (G (G (G (G (G g))))) E.y (P.determinant_ratio (u β))⁻¹ := fun β ↦
    (h_extra_17 E _ _ _ (hJs β) (hJs β)).2.2.2.1
  choose polynomial_evaluation_and_height hPb hP0 h_pow_bound_2 using fun p : B × Fin P.n ↦ term_ccqlzs E (G g) (u p.1 p.2) (hu1 p.1 p.2)
  set q : B × Fin P.n → P.K := fun p ↦
    aeval (fun o : Option (Fin P.n) ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (polynomial_evaluation_and_height p)) with hq
  have hqs : ∀ p, bounded_dependence_with_constant (G (G (G (G g)))) E.y (q p) := by
    intro p
    have hw : ∀ o : Option (Fin P.n),
        bounded_dependence_with_constant (G (G (G g))) E.y (o.elim (u p.1 p.2) (P.x ∘ T)) := by
      intro o
      have h13 := iterate_grow_monotone_two_arg hG (by norm_num : 1 ≤ 3) (le_refl g)
      cases o with
      | none => exact monotone_in_degree_parameter_height_bound_implication_chain h13 (hu1 p.1 p.2)
      | some t =>
        exact monotone_in_degree_parameter_height_bound_implication_chain h13 ((h_extra_17 E g (P.x 0) (P.x 0) (hx 0) (hx 0)).2.2.2.2.1 t)
    refine (h_main_apply E _ (Option (Fin P.n))).1 _ (q p) hw ⟨pderiv none (polynomial_evaluation_and_height p), 1, ?_, degree_bound_of_one_bounded_complexity_framework _,
      by simp, by simp [hq]⟩
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (pderiv_doubles_bound none (hPb p))
    have h := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 2) (j := 3) (b := g) (by norm_num) le_rfl le_rfl).1
    change 2 * G^[2] g ≤ G^[3] g
    omega
  have h_inv_ge_one : ∀ p, bounded_dependence_with_constant (G (G (G (G (G g))))) E.y (q p)⁻¹ := fun p ↦
    (h_extra_17 E _ _ _ (hqs p) (hqs p)).2.2.2.1
  have h_nonvanishing_2 : card B * P.n ≤ G^[1] g := by
    change _ ≤ G g
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    have h3 := Nat.mul_le_mul hB (hn.trans (show P.M + 1 ≤ g + 1 by have := hP.1; omega))
    nlinarith
  obtain ⟨map_step_bound, h_kernel, hH⟩ := hR E (G g) (Fin (P.M + 1)) P.x
    (Finset.univ.image fun p : B × Fin P.n ↦ u p.1 p.2)
    ⟨by change card (Fin P.n) ≤ G g; simpa using hn1, by simpa using hM,
      fun l ↦ monotone_in_degree_parameter_height_bound_implication_chain (monotone_growth_bound hG g) (hx l)⟩
    (image_bound _ (fun p ↦ hu1 p.1 p.2) (by simpa using h_nonvanishing_2))
    (fun f _ ↦ by rw [show gen P.x = ⊤ from P.adjoin_eq_top]; exact IntermediateField.mem_top)
  let extra : Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕ B ⊕
      (B × Fin P.n) ⊕ (B × Fin P.n) → P.K :=
    Sum.elim P.x <| Sum.elim (fun p ↦ u p.1 p.2) <| Sum.elim (fun p ↦ (u p.1 p.2)⁻¹) <|
      Sum.elim (fun p ↦ P.shift_deriv p.1 (u p.2.1 p.2.2)) <| Sum.elim (fun β ↦ P.determinant_ratio (u β)) <|
      Sum.elim (fun β ↦ (P.determinant_ratio (u β))⁻¹) <| Sum.elim q fun p ↦ (q p)⁻¹
  have hN : ∀ k ≤ 5, G^[k] g ≤ G^[5] g := fun k hk ↦ lv hk
  have group_morphism_eq_of_hom_eq : ∀ k, bounded_dependence_with_constant (G^[5] g) E.y (extra k) := by
    rintro (b | p | p | p | β | β | p | p)
    · exact monotone_in_degree_parameter_height_bound_implication_chain ((monotone_growth_bound hG g).trans (hN 1 (by norm_num))) (hx b)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (hN 1 (by norm_num)) (hu1 p.1 p.2)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (hN 2 (by norm_num)) (hui p.1 p.2)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (hN 2 (by norm_num)) (hdu p.1 p.2.1 p.2.2)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (hN 4 (by norm_num)) (hJs β)
    · exact hJi β
    · exact monotone_in_degree_parameter_height_bound_implication_chain (hN 4 (by norm_num)) (hqs p)
    · exact h_inv_ge_one p
  have hcard : card (Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕
      B ⊕ (B × Fin P.n) ⊕ (B × Fin P.n)) ≤ G^[5] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have z_sub_x_ne_zero : 8 ≤ G^[2] g := by
      have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := hG.2 (G g)
      change 8 ≤ G (G g)
      nlinarith
    have h2 : card B * P.n ≤ G^[2] g := h_nonvanishing_2.trans (lv (i := 1) (j := 2) (by norm_num))
    have h3 : P.n * (card B * P.n) ≤ G^[2] g :=
      (iterate_sum_product_bound_height_bound_implication_chain hG (i := 1) (j := 2) (by norm_num) hn1 h_nonvanishing_2).2
    have h4 := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 2) (j := 3) (by norm_num) z_sub_x_ne_zero (le_refl (G^[2] g))).2
    have h5 : P.M + 1 ≤ G^[2] g := hM.trans (lv (by norm_num))
    have reduction_coordinate_height_dichotomy : card B ≤ G^[2] g := hB1.trans (lv (by norm_num))
    have h7 := hN 3 (by norm_num)
    omega
  refine ⟨map_step_bound ∪ Finset.univ.image extra, monotone_bound_height_bound_implication_chain ?_ (union_height_bound_implication_chain (monotone_bound_height_bound_implication_chain (hN 2 (by norm_num)) h_kernel)
    (image_bound extra group_morphism_eq_of_hom_eq hcard)), ?_⟩
  · exact (iterate_sum_product_bound_height_bound_implication_chain hG (i := 5) (j := 6) (by norm_num) le_rfl le_rfl).1.trans
      ((lv (by norm_num : 6 ≤ 99)).trans (hL.2 g))
  intro F _ _ z hz
  have hE : ∀ k, extra k ∈ z.A := fun k ↦
    hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ hE (.inl b)
  have comap_eq_p : ∀ β, P.determinant_ratio (u β) ∈ z.A := fun β ↦ hE (.inr (.inr (.inr (.inr (.inl β)))))
  have h_inv_det_ratio_mem : ∀ β, (P.determinant_ratio (u β))⁻¹ ∈ z.A := fun β ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  have h_coeff_bounded : ∀ p, q p ∈ z.A := fun p ↦ hE (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
  have inv_q_in_a : ∀ p, (q p)⁻¹ ∈ z.A := fun p ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))
  have hx1 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
    intro b
    have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
      ext k
      fin_cases k
      · rfl
      · simp [P.x_zero, valuation_one_height_bound_algebraic_independence]
    rw [logHeight₁_eq_logHeight, h]
    exact logHeight_comp_le _ _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hu2 : ∀ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) ≤
      G (G g) * (finrank ℚ F + ((P.M + 1 : ℕ) : ℝ) * logHeight fun i ↦ z.val (P.x i)) := by
    intro p
    have h := hH F z (fun f hf ↦ hz f (Finset.mem_union_left _ hf)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have hs : ∑ l, ht (z.val (P.x l)) ≤
        ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F) := by
      calc ∑ l, ht (z.val (P.x l))
          ≤ ∑ _l : Fin (P.M + 1), (logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F :=
            Finset.sum_le_sum fun l _ ↦ div_le_div_of_nonneg_right (hx1 l) hd.le
        _ = _ := by simp
    have e1 : logHeight₁ (z.val (u p.1 p.2)) = ht (z.val (u p.1 p.2)) * finrank ℚ F := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [e1]
    calc ht (z.val (u p.1 p.2)) * finrank ℚ F
        ≤ G (G g) * (1 + ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) /
            finrank ℚ F)) * finrank ℚ F :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left (by linarith)
            (Nat.cast_nonneg _))) hd.le
      _ = _ := by field_simp
  have l_pos : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hK : (P.n + card B * P.n * G (G g) * (P.M + 1)) * (g + 1) ≤ G^[6] g := by
    have h1 := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 2) (j := 3) (by norm_num)
      (h_nonvanishing_2.trans (lv (by norm_num : 1 ≤ 2))) (le_refl (G^[2] g))).2
    have h2 := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 3) (j := 4) (by norm_num) h1
      (hM.trans (lv (by norm_num : 1 ≤ 3)))).2
    have h3 := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 4) (j := 5) (by norm_num)
      (hn1.trans (lv (by norm_num : 1 ≤ 4))) h2).1
    have h4 := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 5) (j := 6) (by norm_num) h3
      (hg1.trans (lv (by norm_num : 1 ≤ 5)))).2
    exact h4
  have hcs : P.n + card B * P.n ≤ G^[6] g := by
    have := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 1) (j := 6) (by norm_num) hn1 h_nonvanishing_2).1
    exact this
  have hC : ∀ d, d + shifted_bound_function_algebraic_independence_bounding G (G^[6] g) d ≤ G' (g + d) := by
    intro d
    have h1 : G^[6] g + d ≤ G^[7] (g + d) := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 6) (j := 7) (by norm_num)
      (iterate_grow_monotone_two_arg hG le_rfl (by omega)) (iterate_grow_monotone_two_arg hG (Nat.zero_le 6) (by omega))).1
    have h2 : G (G^[6] g + d) ≤ G^[8] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h1
    have h3 := (iterate_sum_product_bound_height_bound_implication_chain hG (i := 8) (j := 9) (by norm_num)
      (iterate_grow_monotone_two_arg hG (a := d) (Nat.zero_le 8) (by omega)) h2).1
    exact h3.trans ((iterate_grow_monotone_two_arg hG (by norm_num : 9 ≤ 99) le_rfl).trans (hL.2 _))
  rcases schmidt_subspace_main_height_bound_implication_chain hF P T hD u polynomial_evaluation_and_height (G^[6] g) hcs
    (fun p ↦ poly_degree_monotone_algebraic_independence_bounding (lv (by norm_num : 2 ≤ 6)) (hPb p)) hP0 z (fun t ↦ hxA _)
    (fun β i ↦ hE (.inr (.inl (β, i)))) (fun β i ↦ hE (.inr (.inr (.inl (β, i)))))
    (fun s β i ↦ hE (.inr (.inr (.inr (.inl (s, β, i))))))
    (fun β ↦ (ultrafilter_val_inv z (comap_eq_p β) (h_inv_det_ratio_mem β) (left_kernel_of_one_minus_eps β)).1)
    (fun p ↦ (ultrafilter_val_inv z (h_coeff_bounded p) (inv_q_in_a p) (h_pow_bound_2 p)).1) with hex | opaque_X_property_from_group_data
  · refine Or.inl (evaluation_exponent_monotone ?_ hex)
    rw [← Function.iterate_succ_apply' G 6 g]
    exact (lv (by norm_num : 7 ≤ 99)).trans (hL.2 g)
  · refine Or.inr fun a b ↦ (opaque_X_property_from_group_data a b).trans ?_
    refine weighted_sum_inequality_height_bound_implication_chain _ _ (fun t ↦ hx1 _) hu2 (logHeight_nonneg _) hd.le (Nat.cast_nonneg _)
      (by norm_num) l_pos ?_ (by exact_mod_cast hC (finrank ℚ F))
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact_mod_cast hK.trans (Nat.le_succ _)

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
