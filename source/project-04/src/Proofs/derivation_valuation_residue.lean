import Proofs.commuting_derivations_iterated
import Proofs.valuation_subring_extension_3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425 IntermediateField
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ t : ℕ}

def is_orthogonal_all_levels (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) : Prop := ∀ a g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D a g) 0
theorem is_orthogonal_all_levels.max_distance {v : surjective_valuation_structure k K} {D : ι → Derivation k K K} (h : is_orthogonal_all_levels v D) {g : K} (hg : v.valuation_bound_by_exp g 0) : iterated_deriv_bound v D 0 0 g := by
  intro l
  have hl : v.valuation_bound_by_exp (shift_deriv D l g) 0 := by
    induction l with
    | nil => simpa [shift_deriv] using hg
    | cons a l ih => exact h a _ ih
  rcases v.le_valuation_iff_general.1 hl with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : (0 : ℝ) ≤ (v.to_fin_conversion (shift_deriv D l g) : ℝ) := by exact_mod_cast h0
    simpa using h1
structure dual_pair_separation (v : surjective_valuation_structure k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) : Prop where
  ord : v.to_fin_conversion u = 1
  ge : ∀ a, v.valuation_bound_by_exp (p a) 0
  ind : AlgebraicIndependent k fun a => valuation_reduced_set v (p a)
  dual : ∀ a b, D a ((Fin.cons u p : Fin (t + 1) → K) b) = if a = b then 1 else 0
theorem residue_map_is_residue_field_map (v : surjective_valuation_structure k K) (x : K) (hx : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v x = IsLocalRing.residue _ ⟨x, hx⟩ := by
  unfold valuation_reduced_set
  split_ifs
  rfl

theorem residue_map_additive_reduction_valuation_roth_6 (v : surjective_valuation_structure k K) (x y : K) (hx : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hy : y ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v (x + y) = valuation_reduced_set v x + valuation_reduced_set v y := by
  rw [residue_map_is_residue_field_map v x hx, residue_map_is_residue_field_map v y hy, residue_map_is_residue_field_map v _ (add_mem hx hy), ← map_add]
  rfl

theorem residue_map_multiplicative_reduction_valuation_roth_6 (v : surjective_valuation_structure k K) (x y : K) (hx : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hy : y ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v (x * y) = valuation_reduced_set v x * valuation_reduced_set v y := by
  rw [residue_map_is_residue_field_map v x hx, residue_map_is_residue_field_map v y hy, residue_map_is_residue_field_map v _ (mul_mem hx hy), ← map_mul]
  rfl

theorem nonneg_valuation_nonunit_implies_zero_valuation (v : surjective_valuation_structure k K) (x : K) (hx : v.valuation_bound_by_exp x 0) (h : valuation_reduced_set v x ≠ 0) : x ≠ 0 ∧ v.to_fin_conversion x = 0 := by
  have hm : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (v.zero_iff_val_le_one).1 hx
  rw [residue_map_is_residue_field_map v x hm] at h
  have hu : IsUnit (⟨x, hm⟩ : valuation_subring_of_valuation_reduction_valuation_roth v) := by
    by_contra hn
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  obtain ⟨w, hw⟩ := hu
  have hwx : ((w : valuation_subring_of_valuation_reduction_valuation_roth v) : K) = x := by rw [hw]
  have h1 : x * (((w⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : K) = 1 := by
    rw [← hwx]; exact congrArg Subtype.val w.mul_inv
  have hy : v.val (((w⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : K) ≤ 1 := (((w⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v)).2
  have hx1 : v.val x ≤ 1 := hm
  have complex_sign_to_zmod2 : v.val x * v.val (((w⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : K) = 1 := by rw [← map_mul, h1, map_one]
  have hv1 : v.val x = 1 := by
    apply le_antisymm hx1
    calc (1 : _) = v.val x * v.val (((w⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : K) := complex_sign_to_zmod2.symm
      _ ≤ v.val x * 1 := by gcongr
      _ = v.val x := mul_one _
  refine ⟨fun e => by rw [e, map_zero] at hv1; exact zero_ne_one hv1, ?_⟩
  simp [surjective_valuation_structure.to_fin_conversion, hv1]

theorem aeval_preserves_valuation_ring_reduction_valuation_roth (v : surjective_valuation_structure k K) (p : Fin t → K) (hp : ∀ a, v.valuation_bound_by_exp (p a) 0) (F : MvPolynomial (Fin t) k) :
    aeval p F ∈ valuation_subring_of_valuation_reduction_valuation_roth v ∧ valuation_reduced_set v (aeval p F) = aeval (fun a => valuation_reduced_set v (p a)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using k_in_integral_closure_range v c, ?_⟩
    rw [aeval_C, aeval_C, residue_map_is_residue_field_map v _ (k_in_integral_closure_range v c)]; rfl
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [residue_map_additive_reduction_valuation_roth_6 v _ _ hf.1 hg.1, hf.2, hg.2]⟩
  | mul_X f a hf =>
    have hpa : p a ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (v.zero_iff_val_le_one).1 (hp a)
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hf.1 hpa, by rw [residue_map_multiplicative_reduction_valuation_roth_6 v _ _ hf.1 hpa, hf.2]⟩

theorem aeval_cons_decomposition_reduction_valuation_roth_3 (u : K) (p : Fin t → K) (F : MvPolynomial (Fin (t + 1)) k) :
    aeval (Fin.cons u p : Fin (t + 1) → K) F = Polynomial.eval₂ (aeval p).toRingHom u (finSuccEquiv k t F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, (finSuccEquiv k t).commutes, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]; rfl
    | succ j => rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]; simp

theorem nonvanishing_polynomial_in_unit (v : surjective_valuation_structure k K) (u : K) (hu : v.to_fin_conversion u ≠ 0) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → K)
    (ha : ∀ j ∈ s, a j ≠ 0 ∧ v.to_fin_conversion (a j) = 0) : ∑ j ∈ s, a j * u ^ j ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; simp)
  have complex_sign_to_zmod2 : ∀ j ∈ s, v.val (a j * u ^ j) = WithZero.exp (-((j : ℤ) * v.to_fin_conversion u)) := by
    intro j hj
    rw [v.maps_to_val_eq (mul_ne_zero (ha j hj).1 (pow_ne_zero _ hu0)), v.valuation_mul_eq_add_valuation_log_properties (ha j hj).1 (pow_ne_zero _ hu0),
      (ha j hj).2, surjective_valuation_structure.order_of_power_lower_bound, zero_add]
  obtain ⟨m, hm, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image s (fun j : ℕ => (j : ℤ) * v.to_fin_conversion u) hs
  have hlt : ∀ j ∈ s.erase m, v.val (a j * u ^ j) < v.val (a m * u ^ m) := by
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.1 hj
    rw [complex_sign_to_zmod2 j hjs, complex_sign_to_zmod2 m hm, WithZero.exp_lt_exp]
    have h1 := exists_orthogonal_nilpotent_element j hjs
    have h2 : (m : ℤ) * v.to_fin_conversion u ≠ (j : ℤ) * v.to_fin_conversion u := by
      intro e
      exact hjm (by exact_mod_cast (mul_right_cancel₀ hu e).symm)
    omega
  have kernel_nonzero : v.val (a m * u ^ m) ≠ 0 := by rw [complex_sign_to_zmod2 m hm]; exact WithZero.exp_ne_zero
  rw [← Finset.add_sum_erase s _ hm]
  intro e
  have := Valuation.map_add_eq_of_lt_left v.val (Valuation.map_sum_lt v.val kernel_nonzero hlt)
  rw [e, map_zero] at this
  exact kernel_nonzero this.symm

theorem transcendence_basis_from_valuation_data (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : surjective_valuation_structure k K} {u : K} {p : Fin t → K} (hu : v.to_fin_conversion u ≠ 0)
    (hp : ∀ a, v.valuation_bound_by_exp (p a) 0) (hi : AlgebraicIndependent k fun a => valuation_reduced_set v (p a)) :
    IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := by
  have hind : AlgebraicIndependent k (Fin.cons u p : Fin (t + 1) → K) := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra kernel_nonzero
    have hG : finSuccEquiv k t F ≠ 0 := by
      intro e; exact kernel_nonzero ((finSuccEquiv k t).injective (by rw [e, map_zero]))
    rw [aeval_cons_decomposition_reduction_valuation_roth_3 u p F, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hF
    refine nonvanishing_polynomial_in_unit v u hu _ (Polynomial.support_nonempty.2 hG) _ (fun j hj => ?_) hF
    have hc : (finSuccEquiv k t F).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    obtain ⟨hm, hr⟩ := aeval_preserves_valuation_ring_reduction_valuation_roth v p hp ((finSuccEquiv k t F).coeff j)
    refine nonneg_valuation_nonunit_implies_zero_valuation v _ ((v.zero_iff_val_le_one).2 hm) ?_
    show valuation_reduced_set v (aeval p ((finSuccEquiv k t F).coeff j)) ≠ 0
    rw [hr]
    intro e
    exact hc ((algebraicIndependent_iff.1 hi) _ e)
  refine hind.isTranscendenceBasis_of_trdeg_le (by rw [ht]; exact Cardinal.natCast_lt_aleph0) ?_
  rw [ht]; simp
theorem derivation_eval_polynomial_formula_reduction_valuation_roth (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = (f.sum fun i a => x ^ i * D a) + f.derivative.eval x * D x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add, map_add, hf, hg, Polynomial.sum_add_index _ _ _ (fun i => by simp)
      (fun i a b => by rw [map_add, mul_add]), Polynomial.derivative_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem valuation_zero_on_adjoin (v : surjective_valuation_structure k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : dual_pair_separation v u p D) (x : K) (hx : x ∈ Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) :
    v.valuation_bound_by_exp x 0 ∧ ∀ a, v.valuation_bound_by_exp (D a x) 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨?_, fun a => ?_⟩
    · cases b using Fin.cases with
      | zero => exact v.le_valuation_iff_general.2 (Or.inr (by rw [Fin.cons_zero, h.ord]; norm_num))
      | succ i => rw [Fin.cons_succ]; exact h.ge i
    · rw [h.dual a b]
      split_ifs
      · exact v.one_val_nonneg
      · exact v.zero_all 0
  | algebraMap r => exact ⟨v.algebraMap_val_nonneg r, fun a => by rw [Derivation.map_algebraMap]; exact v.zero_all 0⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a => by rw [map_add]; exact (hx.2 a).add (hy.2 a)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (by simpa using hx.1.mul (hy.2 a) : v.valuation_bound_by_exp (x * D a y) 0).add (by simpa using hy.1.mul (hx.2 a))

theorem residue_zero_iff_val_lt_one_reduction_valuation_roth_4 (v : surjective_valuation_structure k K) (y : K) (hy : y ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨y, hy⟩ = 0 ↔ v.val y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem valuation_zero_implies_in_valuation_ring_reduction_valuation_roth (v : surjective_valuation_structure k K) (y : K) (hy : v.valuation_bound_by_exp y 0) : y ∈ valuation_subring_of_valuation_reduction_valuation_roth v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 hy)

theorem residue_map_additive_reduction_valuation_roth_7 (v : surjective_valuation_structure k K) (a b : K) (ha : v.valuation_bound_by_exp a 0) (hb : v.valuation_bound_by_exp b 0) :
    valuation_reduced_set v (a + b) = valuation_reduced_set v a + valuation_reduced_set v b := by
  have ha' := valuation_zero_implies_in_valuation_ring_reduction_valuation_roth v a ha
  have hb' := valuation_zero_implies_in_valuation_ring_reduction_valuation_roth v b hb
  simp only [valuation_reduced_set, ha', hb', add_mem ha' hb', ↓reduceDIte]
  rw [← map_add]; rfl

theorem residue_map_multiplicative_reduction_valuation_roth_7 (v : surjective_valuation_structure k K) (a b : K) (ha : v.valuation_bound_by_exp a 0) (hb : v.valuation_bound_by_exp b 0) :
    valuation_reduced_set v (a * b) = valuation_reduced_set v a * valuation_reduced_set v b := by
  have ha' := valuation_zero_implies_in_valuation_ring_reduction_valuation_roth v a ha
  have hb' := valuation_zero_implies_in_valuation_ring_reduction_valuation_roth v b hb
  simp only [valuation_reduced_set, ha', hb', mul_mem ha' hb', ↓reduceDIte]
  rw [← map_mul]; rfl

theorem residue_map_commutes_with_algebra_map (v : surjective_valuation_structure k K) (c : k) : valuation_reduced_set v (algebraMap k K c) = algebraMap k (approximation_data_structure_inner_product_convergence v) c := by
  simp only [valuation_reduced_set, k_in_integral_closure_range v c, ↓reduceDIte]; rfl

theorem residue_map_aeval_mv_polynomial (v : surjective_valuation_structure k K) (p : Fin t → K) (hp : ∀ a, v.valuation_bound_by_exp (p a) 0)
    (c : MvPolynomial (Fin t) k) :
    v.valuation_bound_by_exp (MvPolynomial.aeval p c) 0 ∧ valuation_reduced_set v (MvPolynomial.aeval p c) = MvPolynomial.aeval (fun a => valuation_reduced_set v (p a)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using v.algebraMap_val_nonneg a, by simpa using residue_map_commutes_with_algebra_map v a⟩
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.add hg.1, ?_⟩
    simp only [map_add]
    rw [residue_map_additive_reduction_valuation_roth_7 v _ _ hf.1 hg.1, hf.2, hg.2]
  | mul_X f i hf =>
    refine ⟨by simpa using hf.1.mul (hp i), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [residue_map_multiplicative_reduction_valuation_roth_7 v _ _ hf.1 (hp i), hf.2]

theorem valuation_one_iff_residue_zero (v : surjective_valuation_structure k K) (y : K) (hy : v.valuation_bound_by_exp y 0) : v.valuation_bound_by_exp y 1 ↔ valuation_reduced_set v y = 0 := by
  have hy' := valuation_zero_implies_in_valuation_ring_reduction_valuation_roth v y hy
  rw [v.val_lt_one_iff_val_pos]
  simp only [valuation_reduced_set, hy', ↓reduceDIte]
  rw [residue_zero_iff_val_lt_one_reduction_valuation_roth_4]

theorem residue_map_polynomial_aeval_compatibility (v : surjective_valuation_structure k K) (p : Fin t → K) (hp : ∀ a, v.valuation_bound_by_exp (p a) 0)
    (G : Polynomial (MvPolynomial (Fin t) k)) (x : K) (hx : v.valuation_bound_by_exp x 0) :
    v.valuation_bound_by_exp ((G.map (MvPolynomial.aeval p).toRingHom).eval x) 0 ∧
      valuation_reduced_set v ((G.map (MvPolynomial.aeval p).toRingHom).eval x) =
        G.eval₂ (MvPolynomial.aeval fun a => valuation_reduced_set v (p a)).toRingHom (valuation_reduced_set v x) := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval₂_add]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [residue_map_additive_reduction_valuation_roth_7 v _ _ hf.1 hg.1, hf.2, hg.2]
  | monomial n c =>
    have hc := residue_map_aeval_mv_polynomial v p hp c
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hxn : v.valuation_bound_by_exp (x ^ n) 0 := by simpa using hx.pow n
    refine ⟨by simpa using hc.1.mul hxn, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [residue_map_multiplicative_reduction_valuation_roth_7 v _ _ hc.1 hxn]
    rw [hc.2]
    congr 1
    induction n with
    | zero => simpa using (residue_map_commutes_with_algebra_map v 1)
    | succ m ih =>
      have hm : v.valuation_bound_by_exp (x ^ m) 0 := by simpa using hx.pow m
      rw [pow_succ, residue_map_multiplicative_reduction_valuation_roth_7 v _ _ hm hx, ih hm, pow_succ]

theorem exists_nonvanishing_derivative_factor {A L : Type} [CommRing A] [IsDomain A] [CharZero A] [Field L] (ψ : A →+* L)
    (hψ : Function.Injective ψ) (y : L) (G : Polynomial A) (hG : G ≠ 0) (h0 : G.eval₂ ψ y = 0) :
    ∃ G' : Polynomial A, G'.eval₂ ψ y = 0 ∧ G'.derivative.eval₂ ψ y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ F : Polynomial A, F ≠ 0 ∧ F.eval₂ ψ y = 0 ∧ F.natDegree = n := ⟨_, G, hG, h0, rfl⟩
  obtain ⟨F, hF0, pair_weight_measure_pos, hFn⟩ := Nat.find_spec hex
  refine ⟨F, pair_weight_measure_pos, fun hd => ?_⟩
  by_cases hn : F.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval₂_C] at pair_weight_measure_pos
    apply hF0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hψ (pair_weight_measure_pos.trans (map_zero ψ).symm), map_zero]
  · have moller_character_formula : Polynomial.derivative F ≠ 0 := fun e => hn (Polynomial.derivative_eq_zero.1 e)
    have hlt := Polynomial.natDegree_derivative_lt hn
    have := Nat.find_min' hex ⟨_, moller_character_formula, hd, rfl⟩
    omega

theorem trdeg_of_algebraically_independent_family {L : Type} [Field L] [Algebra k L] (y : Fin t → L) (hy : AlgebraicIndependent k y) :
    Algebra.trdeg k (adjoin k (Set.range y)) = t := by
  rw [← hy.aevalEquivField.trdeg_eq]
  rw [← trdeg_add_eq k (MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  have : Algebra.IsAlgebraic (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) :=
    IsLocalization.isAlgebraic (S := FractionRing (MvPolynomial (Fin t) k)) (nonZeroDivisors _)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  simp

theorem finite_dimensional_over_transcendence_basis_adjoin [Fintype ι] [Algebra.EssFiniteType k K] (x : ι → K) (hx : IsTranscendenceBasis k x) :
    FiniteDimensional (adjoin k (Set.range x)) K := by
  set E := adjoin k (Set.range x)
  have halg : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  obtain ⟨S, hS⟩ := IntermediateField.fg_top k K
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have htop : IntermediateField.adjoin E (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (⊤ : IntermediateField k K) := trivial
    rw [← hS] at hy
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin E (S : Set K)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin E _ hz
    exact hle hy
  have h2 : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem valuation_satisfies_condition (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : surjective_valuation_structure k K) (u : K) (p : Fin t → K)
    (D : Fin (t + 1) → Derivation k K K) (h : dual_pair_separation v u p D) : residue_trdeg_condition (Fin.cons u p : Fin (t + 1) → K) v := by
  have hu0 : v.valuation_bound_by_exp u 0 := v.le_valuation_iff_general.2 (Or.inr (by rw [h.ord]; norm_num))
  have hu1 : v.valuation_bound_by_exp u 1 := v.le_valuation_iff_general.2 (Or.inr (by rw [h.ord]))
  have h_main_bound : valuation_reduced_set v u = 0 := (valuation_one_iff_residue_zero v u hu0).1 hu1
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using hu0
    · simpa using h.ge a
  · have hrange : Set.range (fun i => valuation_reduced_set v ((Fin.cons u p : Fin (t + 1) → K) i)) =
        insert 0 (Set.range fun a => valuation_reduced_set v (p a)) := by
      ext z
      simp [Fin.exists_fin_succ, h_main_bound, eq_comm]
    have hadj : adjoin k (insert (0 : approximation_data_structure_inner_product_convergence v) (Set.range fun a => valuation_reduced_set v (p a))) =
        adjoin k (Set.range fun a => valuation_reduced_set v (p a)) := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro z hz
        rcases hz with rfl | hz
        · exact zero_mem _
        · exact subset_adjoin _ _ hz
      · exact adjoin.mono _ _ _ (Set.subset_insert _ _)
    unfold trace_and_rank_formula
    rw [hrange, hadj, trdeg_of_algebraically_independent_family _ h.ind, ht]
    norm_cast

theorem derivation_valuation_bounded_below [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : surjective_valuation_structure k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : dual_pair_separation v u p D) :
    ∃ c : ℕ, ∀ a g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D a g) (-(c : ℤ)) := by
  have hb := transcendence_basis_from_valuation_data ht (v := v) (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := finite_dimensional_over_transcendence_basis_adjoin (Fin.cons u p : Fin (t + 1) → K) hb
  have hH := valuation_satisfies_condition ht v u p D h
  obtain ⟨Z, morphism_evaluation_at_points⟩ := integral_closure_span_finite_set (k := k) (Fin.cons u p : Fin (t + 1) → K)
  set c : ℕ := Z.sup fun z => (v.to_fin_conversion z).natAbs + Finset.univ.sup fun a => (v.to_fin_conversion (D a z)).natAbs with h_c_def_4
  have hz : ∀ z ∈ Z, v.valuation_bound_by_exp z (-(c : ℤ)) ∧ ∀ a, v.valuation_bound_by_exp (D a z) (-(c : ℤ)) := by
    intro z h_z_eq
    have h1 : (v.to_fin_conversion z).natAbs + (Finset.univ.sup fun a => (v.to_fin_conversion (D a z)).natAbs) ≤ c :=
      Finset.le_sup (f := fun z => (v.to_fin_conversion z).natAbs + Finset.univ.sup fun a => (v.to_fin_conversion (D a z)).natAbs) h_z_eq
    refine ⟨(v.at_valuation z).mono ?_, fun a => (v.at_valuation (D a z)).mono ?_⟩
    · have := @Int.le_natAbs (-(v.to_fin_conversion z)); rw [Int.natAbs_neg] at this
      omega
    · have h2 : (v.to_fin_conversion (D a z)).natAbs ≤ Finset.univ.sup fun a => (v.to_fin_conversion (D a z)).natAbs :=
        Finset.le_sup (f := fun a => (v.to_fin_conversion (D a z)).natAbs) (Finset.mem_univ a)
      have := @Int.le_natAbs (-(v.to_fin_conversion (D a z))); rw [Int.natAbs_neg] at this
      omega
  have hint : ∀ g, IsIntegral (Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) g →
      ∀ a, v.valuation_bound_by_exp (D a g) (-(c : ℤ)) := by
    intro g hg a
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 ((morphism_evaluation_at_points g).1 hg)
    rw [← hf, map_sum]
    refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun z h_z_eq => ?_
    have hr := valuation_zero_on_adjoin v u p D h (f z : K) (f z).2
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e1 := hr.1.mul ((hz z h_z_eq).2 a)
    have e2 := (hz z h_z_eq).1.mul (hr.2 a)
    simp only [zero_add, add_zero] at e1 e2
    exact e1.add e2
  refine ⟨c, fun a g hg => ?_⟩
  obtain ⟨s, hs1, hsi, h_valuation⟩ := exists_integral_element_with_unit_valuation (Fin.cons u p : Fin (t + 1) → K) hH hg
  have hs0 : s ≠ 0 := by
    intro e; rw [e, map_zero] at hs1; exact zero_ne_one hs1
  have hsg := hint _ h_valuation a
  have h_pow := hint _ hsi a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hsg
  have eval_rename_sum_inr_eq_aeval_map : v.valuation_bound_by_exp (s * D a g) (0 + -(c : ℤ)) := by
    have : s * D a g = (s * D a g + g * D a s) - g * D a s := by ring
    rw [this, zero_add]
    have bounded_rational_projection_with_lifting_main_implication_chains := hg.mul h_pow
    rw [zero_add] at bounded_rational_projection_with_lifting_main_implication_chains
    exact hsg.sub_2 bounded_rational_projection_with_lifting_main_implication_chains
  refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel eval_rename_sum_inr_eq_aeval_map ?_
  rw [zero_add, v.val_lt_one_iff_val_pos, hs1]
  exact lt_irrefl 1

theorem valuation_zero_implies_in_maximal_ideal (v : surjective_valuation_structure k K) (x : K) (hx : v.valuation_bound_by_exp x 0) : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by
  rw [surjective_valuation_structure.zero_iff_val_le_one] at hx
  exact (Valuation.mem_valuationSubring_iff _ _).2 hx

theorem valuation_map_equals_residue (v : surjective_valuation_structure k K) (x : K) (hx : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v x = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨x, hx⟩ := by
  simp [valuation_reduced_set, hx]

theorem existence_nonzero_polynomial_annihilating_residue [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : surjective_valuation_structure k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : dual_pair_separation v u p D) (x : K) (hx : v.valuation_bound_by_exp x 0) :
    ∃ G : Polynomial (MvPolynomial (Fin t) k), G ≠ 0 ∧
      G.eval₂ (MvPolynomial.aeval fun a => valuation_reduced_set v (p a)).toRingHom (valuation_reduced_set v x) = 0 := by
  set T : Fin (t + 1) → K := Fin.cons u p with hT
  have hu1 : v.valuation_bound_by_exp u 1 := (v.le_valuation_iff_general.2 (Or.inr (by rw [h.ord])))
  have hb : IsTranscendenceBasis k T := transcendence_basis_from_valuation_data ht (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := finite_dimensional_over_transcendence_basis_adjoin T hb
  have hH := valuation_satisfies_condition ht v u p D h
  set ψ : MvPolynomial (Fin t) k →ₐ[k] approximation_data_structure_inner_product_convergence v := MvPolynomial.aeval fun a => valuation_reduced_set v (p a) with hψ
  have hinj : Function.Injective ψ := (algebraicIndependent_iff_injective_aeval).1 h.ind
  set A := Algebra.adjoin k (Set.range T) with hA
  have valuation_bound : ∀ a ∈ A, v.valuation_bound_by_exp a 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hT] using hu1.mono (by norm_num)
      · simpa [hT] using h.ge j
    | algebraMap c => exact v.algebraMap_val_nonneg c
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => simpa using ha.mul hb

  have hmem : ∀ a : A, (a : K) ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun a => valuation_zero_implies_in_maximal_ideal v a (valuation_bound a a.2)
  let f : A →+* valuation_subring_of_valuation_reduction_valuation_roth v := (A.val.toRingHom).codRestrict (valuation_subring_of_valuation_reduction_valuation_roth v) hmem
  let ρ : A →+* approximation_data_structure_inner_product_convergence v := (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)).comp f
  have hρ : ∀ a : A, ρ a = valuation_reduced_set v a := fun a => (valuation_map_equals_residue v a (hmem a)).symm
  have hrange : ∀ a : A, ρ a ∈ ψ.range := by
    rintro ⟨a, ha⟩
    rw [hρ]
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · have : valuation_reduced_set v u = 0 := (valuation_one_iff_residue_zero v u (hu1.mono (by norm_num))).1 hu1
        simp [hT, this]
      · exact ⟨MvPolynomial.X j, by simp [hψ, hT]⟩
    | algebraMap c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [valuation_map_equals_residue v _ (k_in_integral_closure_range v c)]
      simp [hψ]
      rfl
    | add a b ha' hb' ha hb =>
      have e : valuation_reduced_set v (a + b) = valuation_reduced_set v a + valuation_reduced_set v b := by
        rw [valuation_map_equals_residue v _ (valuation_zero_implies_in_maximal_ideal v _ (valuation_bound _ (A.add_mem ha' hb'))),
          valuation_map_equals_residue v a (valuation_zero_implies_in_maximal_ideal v _ (valuation_bound _ ha')),
          valuation_map_equals_residue v b (valuation_zero_implies_in_maximal_ideal v _ (valuation_bound _ hb')), ← map_add]
        rfl
      rw [e]; exact ψ.range.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have e : valuation_reduced_set v (a * b) = valuation_reduced_set v a * valuation_reduced_set v b := by
        rw [valuation_map_equals_residue v _ (valuation_zero_implies_in_maximal_ideal v _ (valuation_bound _ (A.mul_mem ha' hb'))),
          valuation_map_equals_residue v a (valuation_zero_implies_in_maximal_ideal v _ (valuation_bound _ ha')),
          valuation_map_equals_residue v b (valuation_zero_implies_in_maximal_ideal v _ (valuation_bound _ hb')), ← map_mul]
        rfl
      rw [e]; exact ψ.range.mul_mem ha hb

  let ρ' : A →+* ψ.range := ρ.codRestrict ψ.range hrange
  have hint : ∀ z, v.valuation_bound_by_exp z 0 → IsIntegral A z → IsIntegral ψ.range (valuation_reduced_set v z) := by
    intro z hz ⟨P, p_eq_maximal_ideal, hP⟩
    have obtain_decomp := valuation_zero_implies_in_maximal_ideal v z hz
    refine ⟨P.map ρ', p_eq_maximal_ideal.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap ψ.range (approximation_data_structure_inner_product_convergence v)).comp ρ' = (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)).comp f := by
      ext a; rfl
    have e2 : P.eval₂ f ⟨z, obtain_decomp⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P f (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v)) ⟨z, obtain_decomp⟩
      simp only [SubringClass.coe_subtype] at this
      have eval_rename_sum_inr_eq_aeval_map : (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v)).comp f = algebraMap A K := by ext a; rfl
      rw [this, eval_rename_sum_inr_eq_aeval_map, hP]
      rfl
    rw [e1, valuation_map_equals_residue v z obtain_decomp, ← Polynomial.hom_eval₂, e2, map_zero]
  obtain ⟨s, hs1, hsi, h_integral_element⟩ := exists_integral_element_with_unit_valuation T hH hx
  have hs0 : v.valuation_bound_by_exp s 0 := v.zero_iff_val_le_one.2 (le_of_eq hs1)
  have h_valuation_bound_4 : v.valuation_bound_by_exp (s * x) 0 := by simpa using hs0.mul hx
  have hrs : valuation_reduced_set v s ≠ 0 := by
    intro e
    have h1 := (valuation_one_iff_residue_zero v s hs0).2 e
    rw [v.val_lt_one_iff_val_pos, hs1] at h1
    exact lt_irrefl _ h1
  have hmul : valuation_reduced_set v (s * x) = valuation_reduced_set v s * valuation_reduced_set v x := by
    rw [valuation_map_equals_residue v _ (valuation_zero_implies_in_maximal_ideal v _ h_valuation_bound_4), valuation_map_equals_residue v s (valuation_zero_implies_in_maximal_ideal v _ hs0),
      valuation_map_equals_residue v x (valuation_zero_implies_in_maximal_ideal v _ hx), ← map_mul]
    rfl
  have halg : IsAlgebraic ψ.range (valuation_reduced_set v x) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hrs) (hint s hs0 hsi).isAlgebraic
      (hmul ▸ (hint _ h_valuation_bound_4 h_integral_element).isAlgebraic)
  obtain ⟨G, h_min_spec, const_fn_bound⟩ := halg
  let e := AlgEquiv.ofInjective ψ hinj
  refine ⟨G.map e.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 h_min_spec, ?_⟩
  rw [Polynomial.eval₂_map]
  have bounded_rational_projection_with_lifting_main_implication_chains : ψ.toRingHom.comp e.symm.toAlgHom.toRingHom = algebraMap ψ.range (approximation_data_structure_inner_product_convergence v) := by
    ext w
    show ψ (e.symm w) = (w : approximation_data_structure_inner_product_convergence v)
    rw [← AlgEquiv.ofInjective_apply ψ hinj, AlgEquiv.apply_symm_apply]
  rw [bounded_rational_projection_with_lifting_main_implication_chains, ← Polynomial.aeval_def, const_fn_bound]

theorem existence_polynomial_with_nonvanishing_derivative [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : surjective_valuation_structure k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : dual_pair_separation v u p D) (x : K) (hx : v.valuation_bound_by_exp x 0) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧ v.valuation_bound_by_exp (f.eval x) 1 ∧
      ¬ v.valuation_bound_by_exp (f.derivative.eval x) 1 := by
  obtain ⟨G, hG, h_min_spec⟩ := existence_nonzero_polynomial_annihilating_residue ht v u p D h x hx
  have hinj : Function.Injective (MvPolynomial.aeval fun a => valuation_reduced_set v (p a) : MvPolynomial (Fin t) k →ₐ[k] approximation_data_structure_inner_product_convergence v) :=
    algebraicIndependent_iff_injective_aeval.1 h.ind
  obtain ⟨G', h1, h2⟩ := exists_nonvanishing_derivative_factor (MvPolynomial.aeval fun a => valuation_reduced_set v (p a)).toRingHom hinj _ G hG h_min_spec
  refine ⟨G'.map (MvPolynomial.aeval p).toRingHom, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · obtain ⟨e1, e2⟩ := residue_map_polynomial_aeval_compatibility v p h.ge G' x hx
    exact (valuation_one_iff_residue_zero v _ e1).2 (e2.trans h1)
  · rw [Polynomial.derivative_map]
    obtain ⟨e1, e2⟩ := residue_map_polynomial_aeval_compatibility v p h.ge (Polynomial.derivative G') x hx
    rw [valuation_one_iff_residue_zero v _ e1, e2]
    exact h2

theorem derivation_valuation_bound_induction_step (v : surjective_valuation_structure k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : dual_pair_separation v u p D) (hres : ∀ x, v.valuation_bound_by_exp x 0 → ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧
      v.valuation_bound_by_exp (f.eval x) 1 ∧ ¬ v.valuation_bound_by_exp (f.derivative.eval x) 1) (c : ℕ)
    (hc : ∀ a g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D a g) (-((c + 1 : ℕ) : ℤ))) : ∀ a g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D a g) (-(c : ℤ)) := by
  intro a x hx
  obtain ⟨f, h_deg, h1, h2⟩ := hres x hx
  have hu0 : u ≠ 0 := fun e => by have := h.ord; rw [e, v.valuation_one_eq_zero_valuation_log_properties] at this; exact zero_ne_one this
  have h_bound_38 : ∀ i, v.valuation_bound_by_exp (D a (f.coeff i)) 0 := fun i =>
    (valuation_zero_on_adjoin v u p D h _ (Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.succ, Fin.cons_succ _ _ _⟩) (h_deg i))).2 a
  set y := f.eval x / u with hy
  have hfy : f.eval x = u * y := by rw [hy, mul_div_cancel₀ _ hu0]
  have hy0 : v.valuation_bound_by_exp y 0 := by
    refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (m := 1) (n := 0) (by rw [← hfy]; simpa using h1) ?_
    rw [v.le_valuation_iff_int hu0, h.ord]; norm_num
  have hS : v.valuation_bound_by_exp (f.sum fun i b => x ^ i * D a b) 0 := by
    refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun i _ => ?_
    simpa using (by simpa using hx.pow i : v.valuation_bound_by_exp (x ^ i) 0).mul (h_bound_38 i)
  have h_dual_deriv_3 : v.valuation_bound_by_exp (D a u) 0 := by
    have := h.dual a 0
    rw [Fin.cons_zero] at this
    rw [this]; split_ifs
    · exact v.one_val_nonneg
    · exact v.zero_all 0
  have hDf : v.valuation_bound_by_exp (D a (f.eval x)) (-(c : ℤ)) := by
    rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine surjective_valuation_structure.valuation_bound_by_exp.add ?_ ((by simpa using hy0.mul h_dual_deriv_3 : v.valuation_bound_by_exp (y * D a u) 0).mono (by omega))
    have := (v.at_valuation u).mul (hc a y hy0)
    rw [h.ord] at this
    exact this.mono (by push_cast; omega)
  have H_product_rule : v.valuation_bound_by_exp (f.derivative.eval x * D a x) (0 + -(c : ℤ)) := by
    have e : f.derivative.eval x * D a x = D a (f.eval x) - f.sum fun i b => x ^ i * D a b := by
      rw [derivation_eval_polynomial_formula_reduction_valuation_roth]; ring
    rw [e, zero_add]
    exact hDf.sub_2 (hS.mono (by omega))
  exact surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel H_product_rule (by simpa using h2)

theorem dual_pair_separation.step_bound_transfer [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : surjective_valuation_structure k K} {u : K}
    {p : Fin t → K} {D} (h : dual_pair_separation v u p D) : is_orthogonal_all_levels v D := by
  obtain ⟨c, hc⟩ := derivation_valuation_bounded_below ht v u p D h
  have hres := existence_polynomial_with_nonvanishing_derivative ht v u p D h
  have key : ∀ n : ℕ, (∀ a g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D a g) (-(n : ℤ))) → is_orthogonal_all_levels v D := by
    intro n
    induction n with
    | zero => intro hn a g hg; simpa using hn a g hg
    | succ n ih => intro hn; exact ih (derivation_valuation_bound_induction_step v u p D h hres n hn)
  exact key c hc
theorem derivation_of_power_rule (V : Derivation k K K) (u : K) (hu : u ≠ 0) (deriv_u_eq_one : V u = 1) (n : ℤ) :
    V (u ^ n) = (n : K) * u ^ (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, deriv_u_eq_one]
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
      rw [this, zpow_natCast]
      simp [nsmul_eq_mul]
  | negSucc m =>
    have : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [this, zpow_negSucc, zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, deriv_u_eq_one]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_negSucc]
    have hm : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
    field_simp
    push_cast
    ring

theorem sum_nonunit_unit_nonzero (v : surjective_valuation_structure k K) (a b : K) (ha : a ≠ 0) (ha0 : v.to_fin_conversion a = 0) (hb : v.valuation_bound_by_exp b 1) :
    a + b ≠ 0 ∧ v.to_fin_conversion (a + b) = 0 := by
  have h1 : ¬ v.valuation_bound_by_exp (a + b) 1 := by
    intro h
    have := h.sub_2 hb
    rw [add_sub_cancel_right, v.le_valuation_iff_int ha] at this
    omega
  have kernel_nonzero : a + b ≠ 0 := fun e => h1 (by rw [e]; exact v.zero_all 1)
  have h0 : v.valuation_bound_by_exp (a + b) 0 := ((v.le_valuation_iff_int ha).2 (by omega)).add (hb.mono (by omega))
  refine ⟨kernel_nonzero, ?_⟩
  rw [v.le_valuation_iff_int kernel_nonzero] at h0 h1
  omega
theorem derivation_valuation_decrease {v : surjective_valuation_structure k K} {V : Derivation k K K} (hV : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (V g) 0) {u g : K} (hu : v.to_fin_conversion u = 1)
    (deriv_u_eq_one : V u = 1) (hg : v.to_fin_conversion g ≠ 0) : V g ≠ 0 ∧ v.to_fin_conversion (V g) = v.to_fin_conversion g - 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have hu0 : u ≠ 0 := fun e => by rw [e, v.valuation_one_eq_zero_valuation_log_properties] at hu; exact absurd hu (by norm_num)
  have hg0 : g ≠ 0 := fun e => hg (by rw [e, v.valuation_one_eq_zero_valuation_log_properties])
  set n := v.to_fin_conversion g with hn
  have h_product_bound_4 : u ^ n ≠ 0 := zpow_ne_zero _ hu0
  set w := g / u ^ n with hw
  have hw0 : w ≠ 0 := div_ne_zero hg0 h_product_bound_4
  have hwo : v.to_fin_conversion w = 0 := by
    rw [hw, v.valuation_div_eq_sub hg0 h_product_bound_4, v.valuation_pow_int_valuation_log_properties, hu]; ring
  have h_approx_bound_10 : g = u ^ n * w := by rw [hw]; field_simp
  have h_v_extra : V g = u ^ (n - 1) * (n * w + u * V w) := by
    rw [h_approx_bound_10, Derivation.leibniz, derivation_of_power_rule V u hu0 deriv_u_eq_one n, smul_eq_mul, smul_eq_mul]
    have : u ^ n = u ^ (n - 1) * u := by
      rw [← zpow_add_one₀ hu0]; ring_nf
    rw [this]; ring
  have n_cast_ne_zero : (n : K) ≠ 0 := Int.cast_ne_zero.2 hg
  have h_nw_ne_zero : (n : K) * w ≠ 0 := mul_ne_zero n_cast_ne_zero hw0
  have norm_sq_bound_2 : v.to_fin_conversion ((n : K) * w) = 0 := by
    rw [v.valuation_mul_eq_add_valuation_log_properties n_cast_ne_zero hw0, hwo]
    have : (n : K) = algebraMap k K (n : k) := by simp
    rw [this, v.valuation_algebra_map_eq_zero]; simp
  have hb : v.valuation_bound_by_exp (u * V w) 1 := by
    have h1 : v.valuation_bound_by_exp u 1 := by have := v.at_valuation u; rwa [hu] at this
    have h2 : v.valuation_bound_by_exp (V w) 0 := hV w ((v.le_valuation_iff_int hw0).2 (by omega))
    simpa using h1.mul h2
  obtain ⟨hc0, co_intertwining⟩ := sum_nonunit_unit_nonzero v _ _ h_nw_ne_zero norm_sq_bound_2 hb
  have hp : u ^ (n - 1) ≠ 0 := zpow_ne_zero _ hu0
  refine ⟨by rw [h_v_extra]; exact mul_ne_zero hp hc0, ?_⟩
  rw [h_v_extra, v.valuation_mul_eq_add_valuation_log_properties hp hc0, co_intertwining, v.valuation_pow_int_valuation_log_properties, hu]; ring
theorem wronskian_factorization_reduction_valuation_roth {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} (h : ∀ a x, D a x = ∑ b, D a (s b) * D' b x)
    (y : Fin τ → K) : witness_determinant D y = witness_determinant D s * witness_determinant D' y := by
  unfold witness_determinant
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, h a (y b)]
open Polynomial in
theorem derivation_of_polynomial_evaluation (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) (x : K)
    (p : A[X]) : E (aeval x p) = aeval x (derivative p) * E x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hE]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a h =>
    have e1 : aeval x (Polynomial.C a * Polynomial.X ^ (n + 1)) = (a : K) * x ^ (n + 1) := by simp
    rw [e1, Derivation.leibniz, Derivation.leibniz_pow, hE]
    simp [derivative_C_mul_X_pow]
    ring

open Polynomial in
theorem derivation_vanishes_on_algebraic_element_reduction_valuation_roth (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) {x : K}
    (hx : IsAlgebraic A x) : E x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp0, hpx⟩ := hx
  suffices H : ∀ n, ∀ q : A[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 → E x = 0 from H _ p rfl hp0 hpx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q ext_implies_cohomological_dimension_growth_bound zero_character_bounded_denominator q_pair
    by_cases hd : aeval x (derivative q) = 0
    · by_cases hq' : derivative q = 0
      · exfalso
        have h0 : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at q_pair zero_character_bounded_denominator
        simp only [Polynomial.aeval_C] at q_pair
        apply zero_character_bounded_denominator
        have hc : q.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective A K) (by rw [q_pair, map_zero])
        rw [hc, Polynomial.C_0]
      · have hlt : (derivative q).natDegree < n := by
          rw [← ext_implies_cohomological_dimension_growth_bound]
          apply natDegree_derivative_lt
          intro h0
          exact hq' (derivative_of_natDegree_zero h0)
        exact ih _ hlt _ rfl hq' hd
    · have := derivation_of_polynomial_evaluation A E hE x q
      rw [q_pair, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem dual_basis_matrix_det_nonzero_derivation_dual_basis_valuation {D : Fin τ → Derivation k K K} {s s' : Fin τ → K} (h : ∀ a b, D a (s b) = if a = b then 1 else 0)
    (hs' : IsTranscendenceBasis k s') : witness_determinant D s' ≠ 0 := by
  classical
  intro h0
  unfold witness_determinant at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hE : ∀ x, (∑ a, c a • D a) x = ∑ a, c a * D a x := by
    intro x
    have key : ∀ S : Finset (Fin τ), (∑ a ∈ S, c a • D a) x = ∑ a ∈ S, c a * D a x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
    exact key Finset.univ
  have h_sum_vanishes : ∀ b, (∑ a, c a • D a) (s' b) = 0 := by
    intro b
    rw [hE]
    have := congrFun hc b
    simpa [Matrix.vecMul, dotProduct] using this
  have hA : ∀ a : Algebra.adjoin k (Set.range s'), (∑ a, c a • D a) (a : K) = 0 := by
    intro a
    have := Derivation.eqOn_adjoin (D1 := ∑ a, c a • D a) (D2 := 0) (s := Set.range s')
      (by rintro _ ⟨b, rfl⟩; simp only [Derivation.zero_apply]; exact h_sum_vanishes b) a.2
    simpa using this
  have halg := hs'.isAlgebraic
  apply hc0
  funext b
  have := derivation_vanishes_on_algebraic_element_reduction_valuation_roth _ _ hA (halg.isAlgebraic (s b))
  rw [hE] at this
  simpa [h] using this
theorem dual_pair_separation.wronskian_cons_formula {v : surjective_valuation_structure k K} {u : K} {p : Fin t → K} {D} (h : dual_pair_separation v u p D) (x : K) :
    witness_determinant D (Fin.cons x p) = D 0 x := by
  have h0 : ∀ j : Fin t, D 0 (p j) = 0 := by
    intro j
    have hd := h.dual 0 j.succ
    simpa [(Fin.succ_ne_zero j).symm] using hd
  have fiber_product_construction : (Matrix.of fun a b => D a ((Fin.cons x p : Fin (t + 1) → K) b)).submatrix Fin.succ
      (Fin.succAbove 0) = 1 := by
    ext a b
    have hd := h.dual a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hd
    simp [Matrix.one_apply, hd]
  unfold witness_determinant
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, fiber_product_construction]
  simp [h0]
theorem determinant_valuation_nonneg {v : surjective_valuation_structure k K} {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a b, v.valuation_bound_by_exp (M a b) 0) : v.valuation_bound_by_exp M.det 0 := by
  let M' : Matrix (Fin n) (Fin n) (valuation_subring_of_valuation_reduction_valuation_roth v) := fun a b =>
    ⟨M a b, (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 (hM a b))⟩
  have h1 : ((valuation_subring_of_valuation_reduction_valuation_roth v).subtype).mapMatrix M' = M := by
    ext a b; rfl
  have h2 := RingHom.map_det (valuation_subring_of_valuation_reduction_valuation_roth v).subtype M'
  rw [h1] at h2
  rw [v.zero_iff_val_le_one, ← h2]
  exact (Valuation.mem_valuationSubring_iff _ _).1 (M'.det).2
theorem dual_pair_separation.wronskian_nonzero_and_valuation_formula [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : surjective_valuation_structure k K} {u u' : K}
    {p p' : Fin t → K} {D} (h : dual_pair_separation v u p D) (hu : v.to_fin_conversion u' ≠ 0) (hp : ∀ a, v.valuation_bound_by_exp (p' a) 0)
    (hi : AlgebraicIndependent k fun a => valuation_reduced_set v (p' a)) :
    witness_determinant D (Fin.cons u' p') ≠ 0 ∧ v.to_fin_conversion (witness_determinant D (Fin.cons u' p')) = v.to_fin_conversion u' - 1 := by
  classical
  have hu1 : v.to_fin_conversion u ≠ 0 := by rw [h.ord]; norm_num
  have hs' : IsTranscendenceBasis k (Fin.cons u p' : Fin (t + 1) → K) := transcendence_basis_from_valuation_data ht hu1 hp hi
  have hs : IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := transcendence_basis_from_valuation_data ht hu1 h.ge h.ind
  obtain ⟨D', hD'⟩ := exists_map_global hs'
  have h' : dual_pair_separation v u p' D' := ⟨h.ord, hp, hi, hD'⟩
  have hK : is_orthogonal_all_levels v D := dual_pair_separation.step_bound_transfer ht h
  have hK' : is_orthogonal_all_levels v D' := dual_pair_separation.step_bound_transfer ht h'
  have e1 : witness_determinant D (Fin.cons u' p') = witness_determinant D (Fin.cons u p') * D' 0 u' := by
    rw [← dual_pair_separation.wronskian_cons_formula h' u']
    exact wronskian_factorization_reduction_valuation_roth (fun a x => (dual_derivations_exist_and_expand hs' hD').2 (D a) x) _
  have e2 : witness_determinant D' (Fin.cons u p') = witness_determinant D' (Fin.cons u p) * witness_determinant D (Fin.cons u p') :=
    wronskian_factorization_reduction_valuation_roth (fun a x => (dual_derivations_exist_and_expand hs h.dual).2 (D' a) x) _
  have eval_rename_sum_inr_eq_aeval_map : witness_determinant D' (Fin.cons u p') = 1 := by
    rw [dual_pair_separation.wronskian_cons_formula h' u]; simpa using hD' 0 0
  have hu0 : v.valuation_bound_by_exp u 0 := v.le_valuation_iff_general.2 (Or.inr (by rw [h.ord]; norm_num))
  have hy : ∀ b, v.valuation_bound_by_exp ((Fin.cons u p' : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, hp]
  have hy2 : ∀ b, v.valuation_bound_by_exp ((Fin.cons u p : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, h.ge]
  have g1 : v.valuation_bound_by_exp (witness_determinant D (Fin.cons u p')) 0 := by
    unfold witness_determinant
    exact determinant_valuation_nonneg _ fun a b => by simpa using hK a _ (hy b)
  have g2 : v.valuation_bound_by_exp (witness_determinant D' (Fin.cons u p)) 0 := by
    unfold witness_determinant
    exact determinant_valuation_nonneg _ fun a b => by simpa using hK' a _ (hy2 b)
  have bounded_rational_projection_with_lifting_main_implication_chains : witness_determinant D' (Fin.cons u p) * witness_determinant D (Fin.cons u p') = 1 := e2.symm.trans eval_rename_sum_inr_eq_aeval_map
  have hm0 : witness_determinant D (Fin.cons u p') ≠ 0 := right_ne_zero_of_mul_eq_one bounded_rational_projection_with_lifting_main_implication_chains
  have h_q_ne_zero_4 : witness_determinant D' (Fin.cons u p) ≠ 0 := left_ne_zero_of_mul_eq_one bounded_rational_projection_with_lifting_main_implication_chains
  have one_le_I1 := congrArg v.to_fin_conversion bounded_rational_projection_with_lifting_main_implication_chains
  rw [v.valuation_mul_eq_add_valuation_log_properties h_q_ne_zero_4 hm0, v.valuation_zero_eq_zero_valuation_log_properties] at one_le_I1
  have three_le_two_pow_I1 := (v.le_valuation_iff_int hm0).1 g1
  have one_le_Co_choice_cardinality_bounds_2 := (v.le_valuation_iff_int h_q_ne_zero_4).1 g2
  have hm : v.to_fin_conversion (witness_determinant D (Fin.cons u p')) = 0 := by omega
  have hd := derivation_valuation_decrease (V := D' 0) (fun g hg => hK' 0 g hg) h.ord (by simpa using hD' 0 0) hu
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mul_ne_zero hm0 hd.1
  · rw [e1, v.valuation_mul_eq_add_valuation_log_properties hm0 hd.1, hm, hd.2]; ring
theorem derivation_preserves_adjoin_membership (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (y : K) (hy : y ∈ adjoin k s) :
    y ∈ E ∧ V y ∈ E := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨hs hx, hV x hx⟩
  | algebraMap c => exact ⟨E.algebraMap_mem c, by rw [V.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, by rw [map_add]; exact add_mem h1.2 h2.2⟩
  | inv x _ h1 =>
    refine ⟨inv_mem h1.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem h1.1) 2)) h1.2
  | mul x y _ _ h1 h2 =>
    refine ⟨mul_mem h1.1 h2.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem h1.1 h2.2) (mul_mem h2.1 h1.2)

theorem derivation_aeval_chain_rule_reduction_valuation_roth_3 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E)
    (q : Polynomial (adjoin k s)) :
    Polynomial.aeval x q ∈ E ∧
      V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x ∈ E := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have : V (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * V x
        = (V (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * V x)
          + (V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem hp.2 hq.2
  | monomial n a =>
    have ha := derivation_preserves_adjoin_membership E s hs V hV (a : K) a.2
    have e1 : Polynomial.aeval x (Polynomial.monomial n a) = (a : K) * x ^ n := by
      rw [Polynomial.aeval_monomial]; rfl
    have e2 : Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a))
        = (a : K) * (n : K) * x ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]; rfl
    refine ⟨by rw [e1]; exact mul_mem ha.1 (pow_mem hx n), ?_⟩
    have eval_rename_sum_inr_eq_aeval_map : V (Polynomial.aeval x (Polynomial.monomial n a))
        - Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) * V x
        = x ^ n * V (a : K) := by
      rw [e1, e2, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    rw [eval_rename_sum_inr_eq_aeval_map]; exact mul_mem (pow_mem hx n) ha.2

theorem derivation_stability_under_algebraic_extension (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E) : V x ∈ E := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k s) := charZero_of_injective_algebraMap (algebraMap k (adjoin k s)).injective
  have hint : IsIntegral (adjoin k s) x := (hE x hx).isIntegral
  set p := minpoly (adjoin k s) x
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hd := hsep.aeval_derivative_ne_zero h0
  have hP := derivation_aeval_chain_rule_reduction_valuation_roth_3 E s hs V hV x hx p
  have hQ := (derivation_aeval_chain_rule_reduction_valuation_roth_3 E s hs V hV x hx (Polynomial.derivative p)).1
  rw [h0, V.map_zero, zero_sub] at hP
  have : V x = -(-(Polynomial.aeval x (Polynomial.derivative p) * V x)) / Polynomial.aeval x (Polynomial.derivative p) := by
    field_simp
  rw [this]
  exact div_mem (neg_mem hP.2) hQ

theorem exists_nonsingular_restriction (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E) (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) : ∃ V' : Derivation k E E, ∀ x, (V' x : K) = V x := by
  have key : ∀ x : E, V x ∈ E := fun x => derivation_stability_under_algebraic_extension E s hs hE V hV x x.2
  refine ⟨{
      toFun := fun x => ⟨V x, key x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun a b => by ext; simp [Derivation.leibniz] }, fun x => rfl⟩
theorem vanishing_derivation_on_adjoin (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {y : K}
    (hy : y ∈ adjoin k s) : V y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hV x hx
  | algebraMap x => exact V.map_algebraMap x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | inv x _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem derivation_aeval_on_vanishing_field (F : IntermediateField k K) (V : Derivation k K K) (hF : ∀ y ∈ F, V y = 0)
    (x : K) (q : Polynomial F) :
    V (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * V x := by
  induction q using Polynomial.induction_on' with
  | add p q h1 h2 => simp only [map_add, h1, h2, add_mul]
  | monomial n a =>
    have ha : V (algebraMap F K a) = 0 := hF _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha, smul_zero, add_zero]
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem vanishing_derivation_on_algebraic_element (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    V x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set F := adjoin k s
  have hF : ∀ y ∈ F, V y = 0 := fun y hy => vanishing_derivation_on_adjoin s V hV hy
  have hint : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := derivation_aeval_on_vanishing_field F V hF x (minpoly F x)
  rw [h0, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem iterated_derivation_power_identity (D : Derivation k K K) (Δ x : K) (m : ℕ) :
    Δ ^ (m + 2) * D x = Δ * (Δ * D (Δ ^ m * x)) - (m : K) * (Δ * D Δ) * (Δ ^ m * x) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
    ring
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem iterated_derivation_preserves_subalgebra (B : Subalgebra k K) (D : ι → Derivation k K K) {Δ : K} (hΔ : Δ ∈ B) (h : ∀ a, ∀ g ∈ B, Δ * D a g ∈ B)
    (l : List ι) {g : K} (hg : g ∈ B) : Δ ^ (2 * l.length) * shift_deriv D l g ∈ B := by
  induction l with
  | nil => simpa [shift_deriv] using hg
  | cons a l ih =>
    have e : shift_deriv D (a :: l) g = D a (shift_deriv D l g) := rfl
    rw [e, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring, iterated_derivation_power_identity]
    exact B.sub_mem (B.mul_mem hΔ (h a _ ih)) (B.mul_mem (B.mul_mem (Subalgebra.natCast_mem B _) (h a Δ hΔ)) ih)
theorem span_of_derivation_orbits_is_top {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * shift_deriv D α.toMultiset.toList g) = 0) → a = 0) :
    Submodule.span K ((fun g : K => fun α : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => shift_deriv D α.1.toMultiset.toList g) '' V) = ⊤ := by
  classical
  set Φ : K → bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K := fun g α => shift_deriv D α.1.toMultiset.toList g with hΦ
  by_contra kernel_nonzero
  obtain ⟨x, hx⟩ : ∃ x : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K, x ∉ Submodule.span K (Φ '' V) := by
    by_contra hc
    push Not at hc
    exact kernel_nonzero (Submodule.eq_top_iff'.2 hc)
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K := fun α => f (Pi.single α 1) with hc
  have hfc : ∀ y : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K, f y = ∑ α, c α * y α := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2
    ext β
    simp [Pi.single_apply, eq_comm]
  let e : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → (Fin t →₀ ℕ) := fun α => α.1
  have he : Function.Injective e := fun α β hαβ => Subtype.ext hαβ
  let c' : bounded_degree_finsupp_subtype_reduction_valuation_roth t i →₀ K := Finsupp.equivFunOnFinite.symm c
  have hc' : ∀ α, c' α = c α := fun α => rfl
  set a : (Fin t →₀ ℕ) →₀ K := Finsupp.mapDomain e c' with ha
  have hsum : ∀ g, (a.sum fun α r => r * shift_deriv D α.toMultiset.toList g) = f (Φ g) := by
    intro g
    rw [ha, Finsupp.sum_mapDomain_index_inj he, Finsupp.sum_fintype _ _ (by simp), hfc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hc']
  have hsupp : ∀ α ∈ a.support, α.degree ≤ i := by
    intro α hα
    have := Finsupp.mapDomain_support hα
    simp only [Finset.mem_image] at this
    obtain ⟨β, -, rfl⟩ := this
    exact β.2
  have hV : ∀ g ∈ V, (a.sum fun α r => r * shift_deriv D α.toMultiset.toList g) = 0 := by
    intro g hg
    rw [hsum]
    have : f (Φ g) ∈ Submodule.map f (Submodule.span K (Φ '' V)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, rfl⟩)
    rw [hf] at this
    exact (Submodule.mem_bot K).1 this
  have h0 := h a hsupp hV
  have hc0 : c = 0 := by
    have h1 : c' = 0 := by
      apply Finsupp.mapDomain_injective he
      rw [← ha, h0, Finsupp.mapDomain_zero]
    funext α
    rw [← hc', h1]
    rfl
  apply hfx
  rw [hfc]
  simp [hc0]

theorem exists_nonvanishing_derivation_combination {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * shift_deriv D α.toMultiset.toList g) = 0) → a = 0) :
    ∃ g : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K, (∀ β, g β ∈ V) ∧ prod_X_over_list D g ≠ 0 := by
  classical
  have h_deformation := span_of_derivation_orbits_is_top D V h
  set Φ : K → bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K := fun g α => shift_deriv D α.1.toMultiset.toList g with hΦ
  obtain ⟨b, hbs, h_li, hli⟩ := exists_linearIndependent K (Φ '' V)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K)) := by
    rw [Subtype.range_coe, h_li, h_deformation]
  let B := Module.Basis.mk hli htop
  let e : b ≃ bounded_degree_finsupp_subtype_reduction_valuation_roth t i := B.indexEquiv (Pi.basisFun K (bounded_degree_finsupp_subtype_reduction_valuation_roth t i))
  have hmem : ∀ β : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, ∃ g ∈ V, Φ g = (e.symm β).1 := fun β => hbs (e.symm β).2
  choose g hgV h_neq_zero using hmem
  refine ⟨g, hgV, ?_⟩
  have hcols : LinearIndependent K fun β => Φ (g β) := by
    have : (fun β => Φ (g β)) = (fun w : b => (w : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K)) ∘ e.symm := by
      funext β
      exact h_neq_zero β
    rw [this]
    exact hli.comp _ e.symm.injective
  unfold prod_X_over_list
  have hu : IsUnit (Matrix.of fun α β : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => shift_deriv D α.1.toMultiset.toList (g β)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hcols using 1
    funext β α
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end
end reduction_valuation_roth
