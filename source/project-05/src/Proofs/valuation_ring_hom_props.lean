module
public import Proofs.weighted_inequality_algebra
public import Proofs.derivation_radical_ideals
public import Proofs.finite_place_valuation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module MvPolynomial

namespace polynomial_derivations_and_radical_ideals

section Values
variable {K F : Type} [Field K] [Field F]

private lemma valuation_preserves_multiplication_algebraic_independence_derivations_2 (z : bounded_height_framework.V.pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuation_preserves_one_algebraic_independence_derivations_2 (z : bounded_height_framework.V.pointed_stalk_hom K F) : z.val 1 = 1 := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma valuation_nonzero_on_invertible_pair (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← valuation_preserves_one_algebraic_independence_derivations_2 z, ← mul_inv_cancel₀ h0, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hx hx', h, zero_mul] : (1 : F) = 0)

private lemma valuation_zero_maps_zero (z : bounded_height_framework.V.pointed_stalk_hom K F) : z.val 0 = 0 := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma val_nat (z : bounded_height_framework.V.pointed_stalk_hom K F) (n : ℕ) : z.val (n : K) = n := by
  have h : (n : K) ∈ z.A := natCast_mem z.A n
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, h, dite_true]
  rw [show (⟨(n : K), h⟩ : z.A) = (n : z.A) from Subtype.ext (by simp), map_natCast]

private lemma valuation_commutes_with_aeval_algebraic_independence_derivations_2 {k σ : Type} [Field k] [Algebra k K] (z : bounded_height_framework.V.pointed_stalk_hom K F)
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {x : σ → K} (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial σ k) :
    aeval x p ∈ z.A ∧
      z.val (aeval x p) = eval₂ (z.φ.comp ((algebraMap k K).codRestrict z.A hk)) (fun l => z.val (x l)) p := by
  set xA : σ → z.A := fun l => ⟨x l, hx l⟩
  have h1 : ((eval₂ ((algebraMap k K).codRestrict z.A hk) xA p : z.A) : K) = aeval x p := by
    rw [aeval_def]
    exact eval₂_comp_left z.A.subtype _ xA p
  have h2 := eval₂_comp_left z.φ ((algebraMap k K).codRestrict z.A hk) xA p
  have boolean_component_weight : ∀ y : z.A, z.val y = z.φ y := fun y => by simp [bounded_height_framework.V.pointed_stalk_hom.val]
  refine ⟨h1 ▸ (eval₂ _ xA p).2, ?_⟩
  rw [← h1, boolean_component_weight, h2]
  exact congrArg (fun y => eval₂ _ y p) (funext fun l => (boolean_component_weight (xA l)).symm)

end Values

private lemma finite_place_eval_le_one {k F σ : Type} [Field k] [Field F] [NumberField F] (w : FinitePlace F)
    (φ : k →+* F) (p : MvPolynomial σ k) (y : σ → F) (hc : ∀ m, w (φ (p.coeff m)) ≤ 1) (hy : ∀ l, w (y l) ≤ 1) :
    w (eval₂ φ y p) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ zero_le_one fun m _ => ?_
  rw [map_mul]
  have h_nat_degree_bound : w (∏ l ∈ m.support, y l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hy l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) h_nat_degree_bound

private lemma exists_clearing_denominator_polynomial_derivations_and_radical_ideals {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ c ∈ S, IsIntegral ℤ ((R : k) * c) := by
  classical
  have logHeight_nat_bound : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨R, hR, hRS⟩ := ih
    obtain ⟨d, hd, hda⟩ := number_theoretic_property_implies_schwarz_lemma.denominator_clearing_product_formula (F := k) a
    refine ⟨d * R, Nat.mul_pos hd hR, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((d * R : ℕ) : k) * c = (R : k) * ((d : k) * c) := by push_cast; ring
      rw [e]
      exact (logHeight_nat_bound R).mul hda
    · have e : ((d * R : ℕ) : k) * c = (d : k) * ((R : k) * c) := by push_cast; ring
      rw [e]
      exact (logHeight_nat_bound d).mul (hRS c hc)

private lemma log_inequality_with_choice {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (cubic_polynomial_log_height_main_inequality : F) (hf : cubic_polynomial_log_height_main_inequality ≠ 0) (g d : ι₀ → F) (hP : ∀ i, g i ≠ 0 → P i) (hg : ∀ i, w (g i) ≤ 1)
    (hgd : ∀ i, w (g i) ≤ w (d i)) (N : ℝ) (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w cubic_polynomial_log_height_main_inequality) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality g)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / cubic_polynomial_log_height_main_inequality)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => cubic_polynomial_log_height_main_inequality) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w cubic_polynomial_log_height_main_inequality := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim cubic_polynomial_log_height_main_inequality g)) := (Set.finite_range _).bddAbove
  have hSM : w cubic_polynomial_log_height_main_inequality ≤ ⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality g) := le_ciSup hbdd none
  by_cases hc : ∃ i, w cubic_polynomial_log_height_main_inequality < w (g i)
  · obtain ⟨i, hi⟩ := hc
    have h_vec_mul_zero_2 : w (g i) ≤ ⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality g) := le_ciSup hbdd (some i)
    obtain ⟨j₀, sieve_bound⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim cubic_polynomial_log_height_main_inequality g))
    cases j₀ with
    | none =>
      change w cubic_polynomial_log_height_main_inequality = _ at sieve_bound
      exact absurd hi (not_lt.2 (h_vec_mul_zero_2.trans sieve_bound.ge))
    | some i₀ =>
      change w (g i₀) = _ at sieve_bound
      have m_pos_x : 0 < ⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality g) := hS.trans (hi.trans_le h_vec_mul_zero_2)
      have h_det_eq_2 : (⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality g)) ≤ w (d i₀) := by rw [← sieve_bound]; exact hgd i₀
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at sieve_bound
        linarith
      have moller_character_formula : 0 < w (d i₀) := m_pos_x.trans_le h_det_eq_2
      have kernel_nonzero : w cubic_polynomial_log_height_main_inequality ≠ 1 := by
        have h1 := hi.trans_le h_vec_mul_zero_2
        rw [← sieve_bound] at h1
        exact (h1.trans_le (hg i₀)).ne
      refine ⟨some ⟨i₀, hP i₀ hg0⟩, ?_⟩
      have hif : ∃ _ : Unit, w cubic_polynomial_log_height_main_inequality ≠ 1 := ⟨(), kernel_nonzero⟩
      simp only [Option.elim_some, hif, if_true, map_div₀]
      rw [Real.log_div moller_character_formula.ne' hS.ne']
      have := Real.log_le_log m_pos_x h_det_eq_2
      linarith
  · push_neg at hc
    have bounded_lie_approx : (⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality g)) ≤ w cubic_polynomial_log_height_main_inequality := ciSup_le fun j => by
      cases j with
      | none => exact le_rfl
      | some i => exact hc i
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false, sub_zero,
      zero_add, add_zero]
    rw [le_antisymm bounded_lie_approx hSM]
    linarith

open Classical in
private lemma sum_over_finite_places_formula {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra h_w_mem_t
  apply hw
  simp [hc w h_w_mem_t, hj, hu]

end polynomial_derivations_and_radical_ideals

open polynomial_derivations_and_radical_ideals in
theorem main_theorem_35 : polynomial_derivations_and_radical_ideals := by
  classical
  intro log_ratio_nonneg h_height_bounds k _ _ r ι ρ hρ ω K _ _ o ξ Φ homogeneous_submodule_as_span b hb tail_in_ball s hs delta_bound_hypothesis
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  obtain ⟨h, hh⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => derivation_from_polynomials (h i)
  have hδ : ∀ i y, aeval x (δ i y) = Φ.D i (aeval x y) := fun i y => aeval_commutes_with_derivation (Φ.D i) (hh i) y
  obtain ⟨R, r_nonneg, hR⟩ := exists_clearing_denominator_polynomial_derivations_and_radical_ideals
    (Finset.univ.biUnion fun i => (δ i s).support.image fun m => (δ i s).coeff m)
  have h_transform_set : ∀ i m, IsIntegral ℤ ((R : k) * (δ i s).coeff m) := by
    intro i m
    by_cases hm : m ∈ (δ i s).support
    · exact hR _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]
      exact isIntegral_zero
  have h_intro_var_40 : (R : k) ≠ 0 := by exact_mod_cast r_nonneg.ne'
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => C (R : k) * δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), def_specialization k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n := by
    intro L _ _ x' hx' h0
    refine trdeg_lower_bound_with_specialization hρ Φ hb tail_in_ball hh hs delta_bound_hypothesis L x' hx' (h0 none) fun i => ?_
    have e := h0 (some i)
    simp only [τ, Option.elim_some, map_mul, aeval_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero (algebraMap k L)).2 h_intro_var_40)
  have h₁ := h_height_bounds k r ι ρ hρ ω K o ξ Φ homogeneous_submodule_as_span b hb tail_in_ball (Option (Fin Φ.n)) τ hcodim
  have h₂ := log_ratio_nonneg k r ι ρ hρ ω K o ξ Φ {i : Fin Φ.n // Φ.D i f ≠ 0} (fun _ => f) Subtype.val fun β => β.2
  refine (h₁.add h₂).mono ({f, f⁻¹} ∪ (Finset.univ.image fun i => Φ.D i f) ∪ Finset.univ.image x) 0
    fun d => ⟨0, fun F _ _ _ z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hfA : f ∈ z.A := hz f (by simp)
  have h_inverse_in_z : f⁻¹ ∈ z.A := hz f⁻¹ (by simp)
  have hDA : ∀ i, Φ.D i f ∈ z.A := fun i => hz _ (by simp)
  have hxA : ∀ l, x l ∈ z.A := fun l => hz _ (by simp)
  have hfz : z.val f ≠ 0 := valuation_nonzero_on_invertible_pair z hfA h_inverse_in_z hs
  have hRA : ((R : ℕ) : K) ∈ z.A := natCast_mem z.A R
  have hτ : ∀ i, aeval x (τ (some i)) = (R : K) * Φ.D i f := by
    intro i
    simp only [τ, Option.elim_some, map_mul, aeval_C, map_natCast, hδ, f]
  have hg : ∀ i, z.val (aeval x (τ (some i))) = (R : F) * z.val (Φ.D i f) := by
    intro i
    rw [hτ, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hRA (hDA i), val_nat]
  have hinv : z.val f⁻¹ = (z.val f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hfA h_inverse_in_z, mul_inv_cancel₀ hs, valuation_preserves_one_algebraic_independence_derivations_2])
  have det_nonzero_2 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := by
    intro i
    rw [div_eq_mul_inv, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hDA i) h_inverse_in_z, hinv, div_eq_mul_inv]
  have key : ∀ w ∈ T, ∃ c : Option {i : Fin Φ.n // Φ.D i f ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (c.elim 1 fun β => z.val (Φ.D β.1 f / f))) -
            if ∃ _ : Unit, w (c.elim 1 fun _ => z.val f) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w hw
    have hP : ∀ i, z.val (aeval x (τ (some i))) ≠ 0 → Φ.D i f ≠ 0 := by
      intro i hgi hD
      apply hgi
      rw [hg, hD, valuation_zero_maps_zero, mul_zero]
    have hg1 : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ 1 := by
      intro i
      rw [(valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hk hxA _).2]
      refine finite_place_eval_le_one w _ _ _ (fun m => ?_) fun l => hT w hw l
      simp only [τ, Option.elim_some, coeff_C_mul]
      refine number_theoretic_property_implies_schwarz_lemma.finite_place_integral_bounded w ?_
      exact (h_transform_set i m).map (z.φ.comp ((algebraMap k K).codRestrict z.A hk)).toIntAlgHom
    have hgd : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ w (z.val (Φ.D i f)) := by
      intro i
      rw [hg, map_mul]
      have hw1 : w (R : F) ≤ 1 := number_theoretic_property_implies_schwarz_lemma.finite_place_integral_bounded w
        (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
      exact mul_le_of_le_one_left (apply_nonneg w _) hw1
    obtain ⟨c, hc⟩ := log_inequality_with_choice w (fun i => Φ.D i f ≠ 0) (z.val f) hfz
      (fun i => z.val (aeval x (τ (some i)))) (fun i => z.val (Φ.D i f)) hP hg1 hgd
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c, ?_⟩
    have e1 : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (aeval x (τ (some i)))) := by
      funext j
      cases j <;> rfl
    have e2 : (c.elim 1 fun β => z.val (Φ.D β.1 f / f)) = c.elim 1 fun β => z.val (Φ.D β.1 f) / z.val f := by
      cases c <;> simp [det_nonzero_2]
    rw [e1, e2]
    exact hc
  choose! c hc using key
  refine ⟨_, ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, fun w => if w ∈ T then c w else none, rfl⟩, le_rfl⟩, ?_⟩
  simp only [zero_mul, add_zero]
  rw [ht, sum_over_finite_places_formula _ _ (by simp) (by simp) T _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w hw => by simpa only [hw, if_true] using hc w hw

end valuation_height_bounds_4.derivation_height_main
