import Proofs.ultrapower_number_field_lift
import Proofs.transcendental_derivation_valuation

namespace E291425.periodicity_data_structure
open MvPolynomial NumberField Height Filter
noncomputable section
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (σ : ultrafilter_limit_homomorphism U Φ) (t : Φ)

def set_indicator_representation (P : ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], ℕ → FinitePlace K → Prop) : Prop :=
  ∃ G' : Finset Φ, ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], (∀ g ∈ G', g ∈ σ.subfield_of_limit K) →
    ∃ T₁ : Finset (FinitePlace K), ∀ᶠ n in U, ∀ w ∉ T₁, w (σ.approx_of_leq_R K n t) ≤ 1 → P K n w

variable {σ t} {P Q : ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], ℕ → FinitePlace K → Prop}

theorem set_indicator_representation.mono (h : set_indicator_representation σ t P) (hPQ : ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K] n w, P K n w → Q K n w) : set_indicator_representation σ t Q :=
  h.imp fun _ h K _ hK => (h K hK).imp fun _ h => h.mono fun n h w hw hi => hPQ K n w (h w hw hi)

theorem eventually_forall {ι : Type} [Finite ι] {P : ι → ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], ℕ → FinitePlace K → Prop}
    (h : ∀ i, set_indicator_representation σ t (P i)) : set_indicator_representation σ t fun K _ n w => ∀ i, P i K n w := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using h
  refine ⟨Finset.univ.biUnion G, fun K _ hK => ?_⟩
  choose T hT using fun i => hG i K fun g hg => hK g (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩)
  exact ⟨Finset.univ.biUnion T, (eventually_all.2 hT).mono fun n h w hw hi i =>
    h i w (fun h' => hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h'⟩)) hi⟩

theorem set_indicator_representation.holds_for_and (h : set_indicator_representation σ t P) (h' : set_indicator_representation σ t Q) : set_indicator_representation σ t fun K _ n w => P K n w ∧ Q K n w := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨G ∪ G', fun K _ hK => ?_⟩
  obtain ⟨T, hT⟩ := hG K fun g hg => hK g (Finset.mem_union_left _ hg)
  obtain ⟨T', hT'⟩ := hG' K fun g hg => hK g (Finset.mem_union_right _ hg)
  exact ⟨T ∪ T', (hT.and hT').mono fun n h w hw hi => ⟨h.1 w (fun e => hw (Finset.mem_union_left _ e)) hi,
    h.2 w (fun e => hw (Finset.mem_union_right _ e)) hi⟩⟩

theorem aeval_preserves_eventually_bounded {ι : Type} [Fintype ι] (y : ι → Φ) (A B : MvPolynomial ι ℤ) (h : aeval y A = aeval y B) :
    set_indicator_representation σ t fun K _ n _ => aeval (fun i => σ.approx_of_leq_R K n (y i)) A = aeval (fun i => σ.approx_of_leq_R K n (y i)) B := by
  classical
  refine ⟨Finset.univ.image y, fun K _ hK => ⟨∅, ?_⟩⟩
  have hy := fun i => hK _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  exact ((σ.limit_subfield_aeval_int y hy A).and (σ.limit_subfield_aeval_int y hy B)).mono fun n hn _ _ _ =>
    hn.1.symm.trans ((congrArg (σ.approx_of_leq_R K n) h).trans hn.2)

theorem algebra_map_specialization_eventually (σ : ultrafilter_limit_homomorphism U Φ) (K : Subfield dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) :
    ∀ᶠ n in U, σ.approx_of_leq_R K n (algebraMap dual_algebraic_closure_Q Φ c) = alg_indep_elim K c := (σ.const c).mono fun _ h => congrArg (alg_indep_elim K) h

theorem algebraic_integer_bounded_places {K : Type} [Field K] [NumberField K] (c : K) :
    ∃ T : Finset (FinitePlace K), ∀ w ∉ T, w c ≤ 1 := by
  by_cases h : c = 0
  · exact ⟨∅, fun w _ => by rw [h, map_zero]; exact zero_le_one⟩
  · exact ⟨(finite_nonunit_places h).toFinset, fun w hw => (not_not.1 ((finite_nonunit_places h).mem_toFinset.not.1 hw)).le⟩

theorem adjoin_element_eventually_bounded {g : Φ} (hg : g ∈ Algebra.adjoin dual_algebraic_closure_Q {t}) : set_indicator_representation σ t fun K _ n w => w (σ.approx_of_leq_R K n g) ≤ 1 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, fun K _ _ => ⟨∅, .of_forall fun n w _ h => Set.mem_singleton_iff.1 hx ▸ h⟩⟩
  | algebraMap c =>
    refine ⟨∅, fun K _ _ => (algebraic_integer_bounded_places (alg_indep_elim K c)).imp fun T hT => (algebra_map_specialization_eventually σ K c).mono fun n h w hw _ => ?_⟩
    beta_reduce
    rw [h]
    exact hT w hw
  | add x y _ _ hx hy =>
    refine ((hx.holds_for_and hy).holds_for_and (aeval_preserves_eventually_bounded ![x, y, x + y] (X 2) (X 0 + X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.approx_of_leq_R K n (x + y) = σ.approx_of_leq_R K n x + σ.approx_of_leq_R K n y := by simpa using h.2
    rw [e]
    exact (w.add_le _ _).trans (max_le h.1.1 h.1.2)
  | mul x y _ _ hx hy =>
    refine ((hx.holds_for_and hy).holds_for_and (aeval_preserves_eventually_bounded ![x, y, x * y] (X 2) (X 0 * X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.approx_of_leq_R K n (x * y) = σ.approx_of_leq_R K n x * σ.approx_of_leq_R K n y := by simpa using h.2
    rw [e, map_mul]
    exact mul_le_one₀ h.1.1 (apply_nonneg _ _) h.1.2

theorem norm_finset_sum_lt_padic_norm_bounds_and_embeddings {K ι : Type} [Field K] [NumberField K] (w : FinitePlace K) (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, w (f i) < c) : w (∑ i ∈ s, f i) < c :=
  Finset.sum_induction f (fun x => w x < c) (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb))
    (by rwa [map_zero]) h

theorem integral_element_eventually_bounded {g : Φ} (hg : IsIntegral (Algebra.adjoin dual_algebraic_closure_Q {t}) g) :
    set_indicator_representation σ t fun K _ n w => w (σ.approx_of_leq_R K n g) ≤ 1 := by
  obtain ⟨p, hp, h0⟩ := hg
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    Finset.sum_range] at h0
  refine ((eventually_forall fun i : Fin p.natDegree => adjoin_element_eventually_bounded (σ := σ) (p.coeff i).2).holds_for_and
    (aeval_preserves_eventually_bounded (fun o : Option (Fin p.natDegree) => o.elim g fun i => (p.coeff i : Φ)) (-X none ^ p.natDegree)
      (∑ i : Fin p.natDegree, X (some i) * X none ^ (i : ℕ)) ?_)).mono fun K _ n w h => not_lt.1 fun hlt => ?_
  · simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some]
    exact neg_eq_of_add_eq_zero_left h0
  · have e := h.2
    simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some] at e
    have := norm_finset_sum_lt_padic_norm_bounds_and_embeddings w Finset.univ (fun i : Fin p.natDegree => σ.approx_of_leq_R K n (p.coeff i) * σ.approx_of_leq_R K n g ^ (i : ℕ))
      (pow_pos (zero_lt_one.trans hlt) p.natDegree) fun i _ => by
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (by positivity) (h.1 i)).trans_lt (pow_lt_pow_right₀ hlt i.2)
    rw [← e, map_neg_eq_map, map_pow] at this
    exact lt_irrefl _ this

variable [transcendental_extension_class_derivation_conductor_valuation dual_algebraic_closure_Q Φ] (ht : Transcendental dual_algebraic_closure_Q t)
include ht

theorem ev_preserves_zero {f : Φ} (hf : f ≠ 0) (Z : Finset (surjective_valuation_structure dual_algebraic_closure_Q Φ)) (morphism_evaluation_at_points : ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp f 1 → v ∈ Z)
    {κ : Type} [Finite κ] (γ : Z → κ → Φ) (h0 : ∀ z k, ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp (γ z k) 0)
    (h1 : ∀ (z : Z) k, z.1.valuation_bound_by_exp (γ z k) 1) :
    set_indicator_representation σ t fun K _ n w => w (σ.approx_of_leq_R K n f) < 1 → ∃ z, ∀ k, w (σ.approx_of_leq_R K n (γ z k)) < 1 := by
  classical
  obtain ⟨N, hN⟩ := Finite.exists_le fun z : Z => (z.1.to_fin_conversion f).toNat
  have key : ∀ ch : Z → κ, set_indicator_representation σ t fun K _ n w => w (σ.approx_of_leq_R K n f) < 1 → ∃ z, w (σ.approx_of_leq_R K n (γ z (ch z))) < 1 := fun ch => by
    have hb : IsIntegral (Algebra.adjoin dual_algebraic_closure_Q {t}) ((∏ z, γ z (ch z)) ^ N * f⁻¹) := (integral_iff_valuation_subring ht _).2 fun v ratio_le_sum_cross => by
      have h2 := v.at_valuation f⁻¹
      rw [surjective_valuation_structure.valuation_inv_eq_neg] at h2
      by_cases h_v_in_z : v ∈ Z
      · have h3 := surjective_valuation_structure.valuation_bound_by_exp.prod_2 (v := v) (s := Finset.univ) (u := fun z => γ z (ch z))
          (n := fun z : Z => if z = ⟨v, h_v_in_z⟩ then 1 else 0) fun z _ => by
            beta_reduce
            split_ifs with e
            · subst e
              exact h1 ⟨v, h_v_in_z⟩ _
            · exact h0 _ _ v ratio_le_sum_cross
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h3
        have h4 : (v.to_fin_conversion f).toNat ≤ N := hN ⟨v, h_v_in_z⟩
        exact ((h3.pow N).mul h2).mono (by omega)
      · have h3 := surjective_valuation_structure.valuation_bound_by_exp.prod_2 (v := v) (s := Finset.univ) (u := fun z => γ z (ch z)) (n := fun _ => 0)
          fun z _ => h0 _ _ v ratio_le_sum_cross
        have h4 := mt (v.le_valuation_iff_int hf).2 (mt (morphism_evaluation_at_points v) h_v_in_z)
        rw [Finset.sum_const_zero] at h3
        exact ((h3.pow N).mul h2).mono (by omega)
    refine ((integral_element_eventually_bounded hb).holds_for_and (aeval_preserves_eventually_bounded (Sum.elim (fun z => γ z (ch z)) ![f, (∏ z, γ z (ch z)) ^ N * f⁻¹])
      ((∏ z : Z, X (.inl z)) ^ N) (X (.inr 1) * X (.inr 0)) (by simp [hf]))).mono fun K _ n w h hlt => ?_
    have e := congrArg w h.2
    simp only [map_pow, map_prod, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at e
    by_contra hno
    refine (mul_lt_one_of_nonneg_of_lt_one_right h.1 (apply_nonneg _ _) hlt).not_ge (e ▸ one_le_pow₀ ?_)
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun z _ => not_lt.1 fun h => hno ⟨z, h⟩
  refine (eventually_forall key).mono fun K _ n w h hlt => by_contra fun hno => ?_
  push Not at hno
  choose ch hch using hno
  obtain ⟨z, hz⟩ := h ch hlt
  exact hz.not_ge (hch z)

theorem valuation_power_bound_eventually_bounded_specialization {f : Φ} (hf : f ≠ 0) (Z : Finset (surjective_valuation_structure dual_algebraic_closure_Q Φ)) (morphism_evaluation_at_points : ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp f 1 → v ∈ Z)
    (h_radial_scaling_diff : ∀ v ∈ Z, v.valuation_bound_by_exp t 0) (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp g 0) :
    set_indicator_representation σ t fun K _ n w => w (σ.approx_of_leq_R K n f) < 1 →
      ∃ v ∈ Z, ∀ g ∈ G, ∀ M : ℕ, v.valuation_bound_by_exp g M → w (σ.approx_of_leq_R K n g) ≤ (hermitian_norm w)⁻¹ ^ M := by
  have hτ : ∀ z : Z, ∃ τ, IsIntegral (Algebra.adjoin dual_algebraic_closure_Q {t}) τ ∧ z.1.valuation_bound_by_exp τ 1 ∧ ¬ z.1.valuation_bound_by_exp τ 2 := fun z => by
    have h1 : z.1.valuation_bound_by_exp z.1.bool_generator 1 := (z.1.le_valuation_iff_int z.1.preimage_of_exp_neg_one_ne_zero).2 z.1.log_valuation_of_preimage_eq_one.ge
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.valuation_fraction_decomposition ht (h_radial_scaling_diff _ z.2) (h1.mono zero_le_one)
    refine ⟨b, hb, e ▸ h1.mul ((integral_iff_valuation_subring ht s).1 hs _ (h_radial_scaling_diff _ z.2)), fun h => ?_⟩
    have h2 := h.sub_2 (h1.mul hs1)
    rw [← e, ← mul_sub, sub_sub_cancel, mul_one, z.1.le_valuation_iff_int z.1.preimage_of_exp_neg_one_ne_zero, z.1.log_valuation_of_preimage_eq_one] at h2
    omega
  choose τ g_nonzero_tau hτ1 hτ2 using hτ
  have hfr : ∀ (z : Z) (g : G), ∃ b s, IsIntegral (Algebra.adjoin dual_algebraic_closure_Q {t}) b ∧ IsIntegral (Algebra.adjoin dual_algebraic_closure_Q {t}) s ∧
      z.1.valuation_bound_by_exp (s - 1) 1 ∧ g * s = b * τ z ^ (z.1.to_fin_conversion g).toNat := fun z g => by
    have h0 : τ z ≠ 0 := fun e => hτ2 z (e ▸ z.1.zero_all _)
    have h1 : z.1.valuation_bound_by_exp (τ z)⁻¹ (-1) := (z.1.le_valuation_iff_int (inv_ne_zero h0)).2 (by
      have := mt (z.1.le_valuation_iff_int h0).2 (hτ2 z)
      rw [surjective_valuation_structure.valuation_inv_eq_neg]
      omega)
    have h2 : z.1.valuation_bound_by_exp g (z.1.to_fin_conversion g).toNat := z.1.le_valuation_iff_general.2 ((z.1.le_valuation_iff_general.1 (hG g g.2 _ (h_radial_scaling_diff _ z.2))).imp_right fun h => by
      omega)
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.valuation_fraction_decomposition ht (h_radial_scaling_diff _ z.2) ((h2.mul (h1.pow (z.1.to_fin_conversion g).toNat)).mono (by omega))
    refine ⟨b, s, hb, hs, hs1, ?_⟩
    rw [← e, mul_right_comm, mul_assoc g.1, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
  choose b s hb hs hs1 e using hfr
  refine (((ev_preserves_zero (σ := σ) ht hf Z morphism_evaluation_at_points (fun z (o : Option G) => o.elim (τ z) fun g => s z g - 1) ?_ ?_).holds_for_and
    (aeval_preserves_eventually_bounded ![(0 : Φ)] (X 0) 0 (by simp))).holds_for_and ((eventually_forall fun z => eventually_forall fun g => integral_element_eventually_bounded (hb z g)).holds_for_and
    (eventually_forall fun z => eventually_forall fun g : G => aeval_preserves_eventually_bounded ![g.1, s z g - 1, b z g, τ z] (X 0 * (X 1 + 1))
      (X 2 * X 3 ^ (z.1.to_fin_conversion g).toNat) (by simpa using e z g)))).mono fun K _ n w h hlt => ?_
  · rintro z (_ | g) v ratio_le_sum_cross
    exacts [(integral_iff_valuation_subring ht _).1 (g_nonzero_tau z) v ratio_le_sum_cross, ((integral_iff_valuation_subring ht _).1 (hs z g) v ratio_le_sum_cross).sub_2 v.one_val_nonneg]
  · rintro z (_ | g)
    exacts [hτ1 z, hs1 z g]
  obtain ⟨z, hz⟩ := h.1.1 hlt
  have hN := finite_place_norm_gt_one_derivation_conductor_valuation w
  refine ⟨z, z.2, fun g hg M hM => ?_⟩
  rcases z.1.le_valuation_iff_general.1 hM with rfl | hM
  · have : σ.approx_of_leq_R K n 0 = 0 := by simpa using h.1.2
    rw [this, map_zero]
    positivity
  have e1 := congrArg w (h.2.2 z ⟨g, hg⟩)
  simp only [map_pow, map_mul, map_add, map_one, aeval_X, Matrix.cons_val] at e1
  have e2 : 1 ≤ w (σ.approx_of_leq_R K n (s z ⟨g, hg⟩ - 1) + 1) := by
    have := w.add_le (σ.approx_of_leq_R K n (s z ⟨g, hg⟩ - 1) + 1) (-σ.approx_of_leq_R K n (s z ⟨g, hg⟩ - 1))
    rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at this
    exact (le_max_iff.1 this).resolve_right (hz (some ⟨g, hg⟩)).not_ge
  calc w (σ.approx_of_leq_R K n g) ≤ _ := le_mul_of_one_le_right (apply_nonneg _ _) e2
    _ = _ := e1
    _ ≤ w (σ.approx_of_leq_R K n (τ z)) ^ (z.1.to_fin_conversion g).toNat := mul_le_of_le_one_left (by positivity) (h.2.1 z ⟨g, hg⟩)
    _ ≤ (hermitian_norm w)⁻¹ ^ (z.1.to_fin_conversion g).toNat := pow_le_pow_left₀ (apply_nonneg _ _) (finite_place_small_value_bound_derivation_conductor_valuation w (hz none)) _
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN.le) (by omega)

omit [transcendental_extension_class_derivation_conductor_valuation dual_algebraic_closure_Q Φ] ht in
theorem log_height_polynomial_bound_eventually_bounded_specialization {K κ : Type} [Field K] [NumberField K] [Fintype κ] (a : ℕ) (c : Fin (a + 1) × κ → K) :
    ∃ C : ℝ, ∀ (x : K) (ω : κ → K),
      logHeight₁ (∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2)) ≤ a * logHeight₁ x + ∑ j, logHeight₁ (ω j) + C := by
  obtain ⟨C₁, h1⟩ := logHeight_eval_le' (K := K) (N := a)
    (p := fun i : Fin (a + 1) => (X 0 ^ (i : ℕ) * X 1 ^ (a - i) : MvPolynomial (Fin 2) K)) fun i => by
      have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (a - i))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)] at this
  obtain ⟨C₂, h2⟩ := logHeight_eval_le' (K := K) (N := 1)
    (p := ![∑ p, C (c p) * X (p.1, some p.2), (X (0, none) : MvPolynomial (Fin (a + 1) × Option κ) K)])
    (Fin.forall_fin_two.2 ⟨IsHomogeneous.sum _ _ _ fun p _ => isHomogeneous_C_mul_X _ _, isHomogeneous_X _ _⟩)
  refine ⟨C₁ + C₂, fun x ω => ?_⟩
  have e1 := h1 ![x, 1]
  have e2 := h2 fun p => x ^ (p.1 : ℕ) * p.2.elim 1 ω
  have phi_preserves_sum_condition := logHeight_le_sum_ratios (fun o : Option κ => o.elim 1 ω) (j := none) one_ne_zero
  have bounded_rational_projection_from_linear_map : (fun j => eval (fun p : Fin (a + 1) × Option κ => x ^ (p.1 : ℕ) * p.2.elim 1 ω)
      (![∑ p, C (c p) * X (p.1, some p.2), X (0, none)] j)) = ![∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2), 1] := by
    funext j
    fin_cases j <;> simp
  rw [bounded_rational_projection_from_linear_map, ← logHeight₁_eq_logHeight, logHeight_fun_mul_eq (x := fun i : Fin (a + 1) => x ^ (i : ℕ))
    (fun h => by simpa using congrFun h 0) (y := fun o : Option κ => o.elim 1 ω) fun h => by simpa using congrFun h none]
    at e2
  simp only [map_mul, map_pow, eval_X, Matrix.cons_val, one_pow, mul_one, ← logHeight₁_eq_logHeight] at e1
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, div_one, logHeight₁_one, zero_add] at phi_preserves_sum_condition
  push_cast at e2
  linarith

theorem witt_vector_matrix_bound : ∃ c : ℝ, ∀ (S : Finset (surjective_valuation_structure dual_algebraic_closure_Q Φ)) (M : ℕ), (∀ v ∈ S, v.valuation_bound_by_exp t 0) → ∃ (A : Φ) (G' : Finset Φ),
    (∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp A 0) ∧ (∀ v ∈ S, v.valuation_bound_by_exp A M) ∧
    ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], (∀ g ∈ G', g ∈ σ.subfield_of_limit K) → ∃ C : ℝ, ∀ᶠ n in U, σ.approx_of_leq_R K n A ≠ 0 ∧
      logHeight₁ (σ.approx_of_leq_R K n A) ≤ (M * (S.card / degree_2 dual_algebraic_closure_Q t) + c) * logHeight₁ (σ.approx_of_leq_R K n t) + C := by
  classical
  obtain ⟨ω, hω, hli⟩ := linear_independent_integral_basis ht
  choose c G hc using fun j => σ.admissible_D_bound ht (ω j)
  refine ⟨∑ j, c j, fun S M hS => ?_⟩
  have hδ := transcendence_degree_positive_derivation_conductor_valuation ht
  have hm : ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp t 0 → ∀ p : Fin (M * S.card / degree_2 dual_algebraic_closure_Q t + 1) × Fin (degree_2 dual_algebraic_closure_Q t),
      v.valuation_bound_by_exp (t ^ (p.1 : ℕ) * ω p.2) 0 := fun v ratio_le_sum_cross p => by
    simpa using (ratio_le_sum_cross.pow p.1).mul ((integral_iff_valuation_subring ht _).1 (hω p.2) v ratio_le_sum_cross)
  obtain ⟨e, he0, he⟩ := valuation_linear_combination_nonzero _ S M (fun v ratio_le_sum_cross => hm v (hS v ratio_le_sum_cross)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm _ (degree_2 dual_algebraic_closure_Q t)]
    exact Nat.lt_mul_div_succ _ hδ)
  have ha : ((M * S.card / degree_2 dual_algebraic_closure_Q t : ℕ) : ℝ) ≤ M * (S.card / degree_2 dual_algebraic_closure_Q t) := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact Nat.cast_div_le
  generalize M * S.card / degree_2 dual_algebraic_closure_Q t = a at hm e he0 he ha
  have h_poly_coeff_nonneg : ∑ p : Fin (a + 1) × Fin (degree_2 dual_algebraic_closure_Q t), e p • (t ^ (p.1 : ℕ) * ω p.2) ≠ 0 := fun h =>
    he0 (funext (Fintype.linearIndependent_iff.1 (hli.comp (Prod.map Fin.val id)
      (Fin.val_injective.prodMap Function.injective_id)) e h))
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p : Fin (a + 1) × Fin (degree_2 dual_algebraic_closure_Q t), e p • (t ^ (p.1 : ℕ) * ω p.2) := ⟨_, rfl⟩
  let y : (Fin (a + 1) × Fin (degree_2 dual_algebraic_closure_Q t)) ⊕ Option (Fin (degree_2 dual_algebraic_closure_Q t)) → Φ :=
    Sum.elim (fun p => algebraMap dual_algebraic_closure_Q Φ (e p)) fun o => o.elim t ω
  refine ⟨A, insert A (Finset.univ.image y ∪ Finset.univ.biUnion G),
    fun v ratio_le_sum_cross => hA ▸ surjective_valuation_structure.valuation_bound_by_exp.G_sum fun p _ => (hm v ratio_le_sum_cross p).smul _, hA ▸ he, fun K _ hK => ?_⟩
  obtain ⟨C, hC⟩ := log_height_polynomial_bound_eventually_bounded_specialization a fun p => alg_indep_elim K (e p)
  have h1 := σ.limit_subfield_aeval_int y (fun i => hK _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem y (Finset.mem_univ i)))))
    (∑ p, X (.inl p) * (X (.inr none) ^ (p.1 : ℕ) * X (.inr (some p.2))))
  have h2 := eventually_all.2 fun j => hc j K fun g hg => hK g (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hg⟩)))
  have h3 : ∀ᶠ n in U, σ.val n A ∈ K := hK A (Finset.mem_insert_self _ _)
  simp only [map_sum, map_mul, map_pow, aeval_X, y, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    ← Algebra.smul_def, ← hA] at h1
  refine ⟨C, ?_⟩
  filter_upwards [h1, h2, h3, σ.nonzero_val_eventually (hA ▸ h_poly_coeff_nonneg : A ≠ 0), eventually_all.2 fun p => algebra_map_specialization_eventually σ K (e p)]
    with n e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
  refine ⟨fun h => bounded_rational_projection_from_linear_map ((subfield_elem_or_zero_coe phi_preserves_sum_condition).symm.trans (congrArg Subtype.val h)), ?_⟩
  have nonzero_weight_existence_main_implication_chains_2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j
  have h_weight_3 := mul_le_mul_of_nonneg_right ha (zero_le_logHeight₁ (σ.approx_of_leq_R K n t))
  have opaque_ten_hypothesis_implication_chain := hC (σ.approx_of_leq_R K n t) fun j => σ.approx_of_leq_R K n (ω j)
  rw [← Finset.sum_mul] at nonzero_weight_existence_main_implication_chains_2
  simp only [bounded_height_and_index_main_implication] at e1
  rw [e1]
  linarith

end
end E291425.periodicity_data_structure
