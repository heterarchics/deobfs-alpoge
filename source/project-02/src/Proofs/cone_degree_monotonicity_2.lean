import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Height Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private lemma cone_rank_monotone {n r : ℕ} {X : transcendence_cone_data n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.good_tuple_structure_truncated_gauge_approximation s e) :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨he.1.trans h, fun i => evaluation_divisibility_monotone h (he.2 i)⟩

private lemma genericity_monotone_in_degree_field {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : has_rational_expansion g z) : has_rational_expansion g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => evaluation_divisibility_monotone h (hw l), hg⟩

private lemma size_monotone_inductive_step_arithmetic {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.has_nat_size s) : Q.has_nat_size s' :=
  ⟨hQ.1.trans h, fun i => ⟨poly_degree_monotone_algebraic_independence_bounding h (hQ.2 i).1,
    fun S => ⟨poly_degree_monotone_algebraic_independence_bounding h ((hQ.2 i).2 S).1, poly_degree_monotone_algebraic_independence_bounding h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma mono_exponent_x {Q : System} {n : ℕ} {X : transcendence_cone_data n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.valuation_compatibility_state_machine_expansion X s x) : Q.valuation_compatibility_state_machine_expansion X s' x := by
  obtain ⟨hQ, homogeneous_submodule_as_span, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨size_monotone_inductive_step_arithmetic h hQ, genericity_monotone_in_degree_field h homogeneous_submodule_as_span, ⟨h1, h2, h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨cone_rank_monotone h hf, fun p hp => (hd p hp).imp fun a ha => ⟨evaluation_divisibility_monotone h ha.1, ha.2⟩⟩

private lemma cone_witness_antitone {Q : System} {n : ℕ} {X : transcendence_cone_data n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.periodic_function_structure X x s m j L f) : Q.periodic_function_structure X x s' m j L f := by
  intro p a ha hp map_6
  obtain ⟨h1, h2⟩ := hf p a ha hp (evaluation_divisibility_monotone h map_6)
  exact ⟨fun r t ht hb => h1 r t (cone_rank_monotone h ht) hb, h2⟩

private lemma cone_extension_antitone {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.good_hypothesis z e) : X.good_hypothesis z e' :=
  fun f hf => hz f (evaluation_divisibility_monotone h hf)

private lemma cone_over_monotone {n : ℕ} {X : transcendence_cone_data n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ring_hom_data X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, frame_derivative_formula, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, frame_derivative_formula, r, w, cone_rank_monotone h hw, hg, ha⟩

private lemma growth_function_lower_bound_cone_fundamental_theory_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma power_bound_U_sixty {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := growth_function_lower_bound_cone_fundamental_theory_2 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have reduction_coordinate_height_dichotomy : G^[6] s ≤ G^[99] s := by
    have fiber_product_construction : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le fiber_product_construction 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (reduction_coordinate_height_dichotomy.trans (hG.2 s))


private lemma ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 {K F : Type} [Field K] [Field F] {z : ring_hom_data K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [ring_hom_data.val, h]

private lemma ring_hom_data.valuation_val_mul {K F : Type} [Field K] [Field F] {z : ring_hom_data K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 (z.A.mul_mem h h'), ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 h, ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 h', ← map_mul]
  rfl

private lemma ring_hom_data.ring_hom_preserves_pow_discriminant_height_main {K F : Type} [Field K] [Field F] {z : ring_hom_data K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 (z.A.pow_mem h k), ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 h, ← map_pow]
  rfl

private lemma ring_hom_data.ring_hom_preserves_one_discriminant_height_main {K F : Type} [Field K] [Field F] (z : ring_hom_data K F) : z.val 1 = 1 := by
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z.A.one_mem, ← map_one z.φ]
  rfl

private lemma ring_hom_data.valuation_zero_at_zero_valuation_residue_field_approximation {K F : Type} [Field K] [Field F] (z : ring_hom_data K F) : z.val 0 = 0 := by
  rw [ring_hom_data.val_agrees_with_phi_height_bound_roth_theorem_2 z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.beta_pow_bound {Q : System} {K F : Type} [Field K] [Field F] {z : ring_hom_data K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.ring_hom_preserves_pow_discriminant_height_main {Q : System} {K F : Type} [Field K] [Field F] {z : ring_hom_data K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact ring_hom_data.ring_hom_preserves_pow_discriminant_height_main h _
  · exact ring_hom_data.valuation_zero_at_zero_valuation_residue_field_approximation z

private lemma valuation_subring_data_reduced_basis_valuation.pow_norm_eq_list_norm (hPL : main_hypotheses_bundle_main_approximation_theorem) {E : Type} [Field E] [NumberField E] (w : valuation_subring_data_reduced_basis_valuation E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma finite_place_divisibility (hPL : main_hypotheses_bundle_main_approximation_theorem) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (h_size_component_2 : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := h_size_component_2
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (house_zero_eq_zero_house_function_and_theta_polynomials 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have h_closed_bound := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : valuation_subring_data_reduced_basis_valuation.bound (Sum.inr v : valuation_subring_data_reduced_basis_valuation E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [valuation_subring_data_reduced_basis_valuation.bound, valuation_subring_data_reduced_basis_valuation.norm]
    rw [he, hN, inv_one, max_self]
  rw [h_closed_bound.2.1] at hb
  have implies_sum_bounds : valuation_subring_data_reduced_basis_valuation.bound (Sum.inr v : valuation_subring_data_reduced_basis_valuation E) ⟨W, hW⟩ = 1 := by nlinarith [h_closed_bound.1]
  simp only [valuation_subring_data_reduced_basis_valuation.bound, valuation_subring_data_reduced_basis_valuation.norm, PNat.mk_coe] at implies_sum_bounds
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((house_zero_eq_zero_house_function_and_theta_polynomials _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans implies_sum_bounds.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans implies_sum_bounds.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma sum_log_weighted_monotone (hPL : main_hypotheses_bundle_main_approximation_theorem) {E : Type} [Field E] [NumberField E] {k : ℕ} (P A : valuation_subring_data_reduced_basis_valuation E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (valuation_subring_data_reduced_basis_valuation E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : valuation_subring_data_reduced_basis_valuation E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have h_pl_instance := hPL E
  have hmul : ∀ (w : valuation_subring_data_reduced_basis_valuation E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (h_pl_instance.1 w x y).1
  have hpos : ∀ (w : valuation_subring_data_reduced_basis_valuation E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (h_pl_instance.1 w x x).2.2.1 (fun h' => hx ((h_pl_instance.1 w x x).2.2.2.1.1 h'.symm))
  have house_one_le_one_house_function_and_theta_polynomials : ∀ w : valuation_subring_data_reduced_basis_valuation E, w.norm 1 = 1 := by
    intro w
    have h₁ := (h_pl_instance.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, valuation_subring_data_reduced_basis_valuation.pow_norm_eq_list_norm hPL, valuation_subring_data_reduced_basis_valuation.pow_norm_eq_list_norm hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_cutoff_estimate : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra h_w_mem_t
    exact hw (by simp [(hout w h_w_mem_t).1])
  have h_26 : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra h_w_mem_t
    exact hw (by simp [(hout w h_w_mem_t).2])
  have he : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm φ)).Finite := by
    refine ((h_pl_instance.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (P w))).Finite := hT.subset h_cutoff_estimate
  have ha : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (A w))).Finite := hT.subset h_26
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (⨆ i, w.norm (h i)) := h_pl_instance.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : valuation_subring_data_reduced_basis_valuation E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have h_sup_eq_one : ∀ w : valuation_subring_data_reduced_basis_valuation E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, house_one_le_one_house_function_and_theta_polynomials] at this
  have h_prod_nonneg : ∀ w : valuation_subring_data_reduced_basis_valuation E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [h_sup_eq_one w]) (ciSup_le fun i => hle w i)
  have h_alg_indep_apply : ∀ w : valuation_subring_data_reduced_basis_valuation E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (h_sup_eq_one w)
  have hg0 : ∀ w : valuation_subring_data_reduced_basis_valuation E, 0 ≤ log (w.norm (P w)) := fun w => (h_alg_indep_apply w).trans (h_prod_nonneg w)
  have hHs : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((h_prod_nonneg w).trans_eq h₁) (h_alg_indep_apply w))
  have h_log_norm_sum_eq : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg h_prod_nonneg
  have h_height_sum_3 : 0 ≤ ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm φ) = 0 := (h_pl_instance.2.2.1 φ hφ).2
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (r : ℝ) (u : valuation_subring_data_reduced_basis_valuation E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((aeval_homogeneous_scaling_span_integrality_transcendence _ _ hg).union (aeval_homogeneous_scaling_span_integrality_transcendence _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (aeval_homogeneous_scaling_span_integrality_transcendence _ _ hg) (aeval_homogeneous_scaling_span_integrality_transcendence _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have h_indicator_sum : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (P w)) ≤ L * ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma sigma_inequality_bound {s t m j : ℕ} {d K C C' σ : ℝ} (height_one_spectrum_of_maximal : s + 1 ≤ t) (h_m_le_j : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have logHeight_nat_bound : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ h_m_le_j
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have iterated_ratio_eq_g : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast logHeight_nat_bound
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have h_log_le_linear : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm h_log_le_linear
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem cone_main_result_cone_fundamental_theory_3 : cone_property_11 := by
  classical
  intro hPL h_weighted_homog_sum G G' h_inj_result h_param_16 h_coeff_3 h_approximation_3 h_witness_22 h_local_analytic_frac h_surj_9 s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR h_second_intro total_coeff_degree
    symplectic_faithful hS h_bound_97 cone_satisfaction
  have hR₀ := hR
  obtain ⟨hQs, homogeneous_submodule_as_span, ⟨existence_special_eigenvector, -, -, ⟨p₀, h_eigenvector_prop, h_last_14⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, h_s1_property, h_local_bound_4⟩ := h_local_analytic_frac s
  obtain ⟨m, j, L, f, hm, hj, hL, h_f_property_3, smooth_composite, rational_in_zmultiples_implies_zero, h_rational_prop, cone_witt_cond⟩ :=
    h_witness_22 (s₁ + 1) n Q X x hQ hQF (mono_exponent_x (by omega) hR₀)
  have h_eigenform : Q.periodic_function_structure X x s₁ m j L f := cone_witness_antitone (by omega) cone_witt_cond
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨h_choose_witness_2, h_tag⟩ := power_bound_U_sixty h_inj_result h_s1_property (k := j + L) (by omega)
  rw [← hs₂] at h_choose_witness_2 h_tag
  have h_s2_le_g : s₂ ≤ G s₂ := by have := growth_function_lower_bound_cone_fundamental_theory_2 h_inj_result.1 s₂; omega
  have h_good_hypothesis_3 : X.good_hypothesis z (G s₂) := cone_extension_antitone (h_choose_witness_2.trans h_tag) symplectic_faithful
  have h_good_hypothesis : X.good_hypothesis z (G (G s₂)) := cone_extension_antitone h_tag symplectic_faithful
  have h_s_le_s2 : s ≤ s₂ := by omega
  have hn : n ≤ s := homogeneous_submodule_as_span.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have h_w_nonneg : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.triple_from_pair x := (hQ.point X.K x existence_special_eigenvector).1
  have hxs : ∀ p, bounded_dependence_with_constant s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : bounded_dependence_with_constant s₂ X.τ f := evaluation_divisibility_monotone (by omega) h_rational_prop
  have mem_adjoin : ∀ y, bounded_dependence_with_constant s₂ X.τ y → y ∈ z.A := fun y hy => h_good_hypothesis_3 y (evaluation_divisibility_monotone h_s2_le_g hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => mem_adjoin _ (evaluation_divisibility_monotone h_s_le_s2 (hxs p))
  have h_z_nonzero : ∀ y, y ≠ 0 → bounded_dependence_with_constant s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy unique_derivation_implies_homogeneous_irreducibility => ((h_approximation_3 s₂ n X E z (by omega) h_good_hypothesis_3).2.1 y hy unique_derivation_implies_homogeneous_irreducibility).1
  have one_le_dim : Q.pow x p₀ = 1 := by simp [System.pow, h_eigenvector_prop, h_last_14]
  have h_nonzero_val : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.ring_hom_preserves_pow_discriminant_height_main (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, ring_hom_data.valuation_zero_at_zero_valuation_residue_field_approximation]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (h_z_nonzero _ h0 (evaluation_divisibility_monotone h_s_le_s2 (hxs p)))
    · exact absurd rfl hp
  have norm_zero_2 : ∀ w : valuation_subring_data_reduced_basis_valuation E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have approx_z_exists : ∀ w : valuation_subring_data_reduced_basis_valuation E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [one_le_dim]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', ring_hom_data.valuation_zero_at_zero_valuation_residue_field_approximation, norm_zero_2]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 p_is_maximal using approx_z_exists
  obtain ⟨N, h_cong_result, h_exists_n⟩ := h_surj_9 (G s₂)
  have h_size_component_2 : Q.W ∣ N := (Nat.dvd_factorial h_w_nonneg (hW.trans (h_s_le_s2.trans h_s2_le_g))).trans h_cong_result
  have h_rational_zmultiple := fun q (hq : Q.pow x q ≠ 0) => h_local_bound_4 s₂ n m j L Q X F E z x f q hQ hR₀ h_eigenform (by omega) rational_in_zmultiples_implies_zero hfs₂
    h_good_hypothesis_3 h_bound_97 hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, bounded_dependence_with_constant s X.τ a ∧ Q.weighted_homogeneous_support_condition (z.val ∘ x) v.1 (z.val a) ∧
      X.solution_point_data X.has_bounded_lift z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (h_rational_zmultiple (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, bounded_dependence_with_constant s X.τ a ∧ Q.weighted_homogeneous_support_condition (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ gen_set_at_j E S ∨ v (N : E) ≠ 1) →
        X.solution_point_data X.has_bounded_lift z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ gen_set_at_j E S → v (N : E) = 1 → X.regular_at_point z F v (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨nonvanishing_log_representation, hreg⟩ := (h_rational_zmultiple (p (.inr v)) (hp0 _)).2 v
    by_cases frame_derivative_formula : v ∉ gen_set_at_j E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, ball_image_subset⟩ := hreg (cone_satisfaction v frame_derivative_formula.1 (finite_place_divisibility hPL v h_w_nonneg h_size_component_2 frame_derivative_formula.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' frame_derivative_formula.1) (fun h' => absurd frame_derivative_formula.2 h'),
        fun _ _ => ball_image_subset⟩
    · obtain ⟨a, ha, hab, implies_hecke_eigenvec_and_sl2_triple_3⟩ := nonvanishing_log_representation
      exact ⟨a, ha, hab, fun _ => implies_hecke_eigenvec_and_sl2_triple_3, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ frame_derivative_formula⟩
  choose independent_2 h_independent_2 choose_independent w_independent using hinf
  choose ratio_sequence_2 h_ratio_bound_3 h_ratio_bound_5 ratio_sequence h_ratio_seq_prop using hfin
  let a : valuation_subring_data_reduced_basis_valuation E → X.K := Sum.elim independent_2 ratio_sequence_2
  have haS : ∀ w, bounded_dependence_with_constant s X.τ (a w) := fun w => by cases w <;> simp [a, h_independent_2, h_ratio_bound_3]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (choose_independent v).1
    | inr v => exact (h_ratio_bound_5 v).1
  have h_succ_le_pow_two : ∀ w, a w ∈ z.A := fun w => mem_adjoin _ (evaluation_divisibility_monotone h_s_le_s2 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ bounded_dependence_with_constant s₂ X.τ y}
  let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((h_coeff_3 B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (valuation_subring_data_reduced_basis_valuation E) := ⋃ y ∈ C, {w : valuation_subring_data_reduced_basis_valuation E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (h_z_nonzero y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → bounded_dependence_with_constant s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy unique_derivation_implies_homogeneous_irreducibility
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, unique_derivation_implies_homogeneous_irreducibility⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, ring_hom_data.valuation_zero_at_zero_valuation_residue_field_approximation])) (evaluation_divisibility_monotone h_s_le_s2 (haS w))⟩
    have hq := hp0 w
    rw [System.ring_hom_preserves_pow_discriminant_height_main (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [valuation_subring_data_reduced_basis_valuation.pow_norm_eq_list_norm hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, ring_hom_data.valuation_zero_at_zero_valuation_residue_field_approximation]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (evaluation_divisibility_monotone h_s_le_s2 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := mem_adjoin f hfs₂
  let b : valuation_subring_data_reduced_basis_valuation E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.beta_pow_bound (hxA (p w))) L
    have h₂ := z.A.pow_mem (h_succ_le_pow_two w) j
    rw [ring_hom_data.valuation_val_mul (z.A.mul_mem h₁ h₂) hfA, ring_hom_data.valuation_val_mul h₁ h₂, ring_hom_data.ring_hom_preserves_pow_discriminant_height_main (System.beta_pow_bound (hxA (p w))),
      ring_hom_data.ring_hom_preserves_pow_discriminant_height_main (h_succ_le_pow_two w)]
  have b_finite : {w : valuation_subring_data_reduced_basis_valuation E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra h_w_mem_t
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, valuation_subring_data_reduced_basis_valuation.pow_norm_eq_list_norm hPL, valuation_subring_data_reduced_basis_valuation.pow_norm_eq_list_norm hPL,
      (hout w h_w_mem_t).1, (hout w h_w_mem_t).2, hunit w h_w_mem_t f rational_in_zmultiples_implies_zero hfs₂]
    simp
  have hV := h_exists_n n m X F E z S b (cone_over_monotone (by omega) h_second_intro) hm (by omega) (by omega) h_good_hypothesis hS b_finite
    (fun v => w_independent v) (fun v => ⟨ratio_sequence v, h_ratio_seq_prop v⟩)
  simp_rw [hb] at hV
  unfold transcendence_cone_data.log_height_with_one at hV
  have construction_bound := sum_log_weighted_monotone hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (sum_log_abs_norm_places S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => h_nonzero_val _ (hp0 w)) ha0
    (h_z_nonzero f rational_in_zmultiples_implies_zero hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← ring_hom_data.ring_hom_preserves_one_discriminant_height_main z, ← one_le_dim]
        exact p_is_maximal w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact p_is_maximal w q) hout hL (by linarith)
  refine ⟨fun v => z.val (independent_2 v), fun v => z.val (ratio_sequence_2 v), choose_independent, h_ratio_bound_5, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v frame_derivative_formula => ?_
    by_contra h
    exact frame_derivative_formula (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ sum_log_abs_norm_places S + log |(discr  F : ℝ)| := by
      refine add_nonneg (h_weighted_homog_sum.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact sigma_inequality_bound (t := s₁ + 1) (by omega) smooth_composite hj hd hK (by exact_mod_cast h_tag) (Nat.cast_nonneg _) construction_bound

end bounded_height_framework.height_bound_conjectures_2.Cone
