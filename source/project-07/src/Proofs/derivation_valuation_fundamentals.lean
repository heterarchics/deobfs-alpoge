module
public import Proofs.height_bound_descent
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_abs_sums
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace lift_preserves_triple_property

theorem derivation_polynomial_evaluation_formula {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
    (D : Derivation R A A) (v : σ → A) (P : MvPolynomial σ R) :
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ R)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := R) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

theorem directional_derivative_composition {R ι σ : Type} [CommRing R] [Algebra R ℚ] [Fintype ι] [Fintype σ]
    (φ : σ → MvPolynomial ι ℚ) (P : MvPolynomial σ R) (x v : ι → ℚ) :
    ∑ l, v l * aeval x (pderiv l (aeval φ P)) =
      ∑ o, aeval x (aeval φ (pderiv o P)) * ∑ l, v l * aeval x (pderiv l (φ o)) := by
  have h : ∀ l, pderiv l (aeval φ P) = ∑ o, aeval φ (pderiv o P) * pderiv l (φ o) := fun l =>
    derivation_polynomial_evaluation_formula ((pderiv l : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).restrictScalars R) φ P
  simp_rw [h, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun l _ => by ring

theorem directional_derivative_of_variable_derivation_valuation_fundamentals {ι : Type} [Fintype ι] [DecidableEq ι] (x v : ι → ℚ) (i : ι) :
    ∑ l, v l * aeval x (pderiv l (X i : MvPolynomial ι ℚ)) = v i := by
  rw [Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne (Ne.symm h)]; simp) (by simp)]
  simp

theorem constant_if_zero_derivatives {σ F : Type} [Field F] [CharZero F] {p : MvPolynomial σ F}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  refine totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_eq_zero_iff σ p).mpr fun m hm i => ?_)
  by_contra hi
  have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  have h0 : (0 : MvPolynomial σ F).coeff (m - Finsupp.single i 1) = 0 := by simp
  rw [h i, h0, h1] at this
  have hpos : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact mul_ne_zero (mem_support_iff.mp hm) hpos this.symm

theorem pderiv_total_degree_bound_pderiv_degree_vanishing {σ F : Type} [Field F] {i : σ} {p : MvPolynomial σ F} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := fun m hm => by
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem exists_nonvanishing_derivative_at_root_derivation_valuation_fundamentals {ι F : Type} [Field F] [CharZero F] (p : ι → F) :
    ∀ (n : ℕ) (H : MvPolynomial ι F), H.totalDegree ≤ n → H ≠ 0 → eval p H = 0 →
      ∃ ℓ : List ι, ℓ.length ≤ n ∧ eval p (ℓ.foldr (fun i P => pderiv i P) H) = 0 ∧
        ∃ j, eval p (pderiv j (ℓ.foldr (fun i P => pderiv i P) H)) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro H hd hH hp
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    rw [hc, eval_C] at hp
    exact absurd (by rw [hc, hp, map_zero]) hH
  | succ n ih =>
    intro H hd hH hp
    by_cases hj : ∃ j, eval p (pderiv j H) ≠ 0
    · exact ⟨[], by simp, by simpa using hp, by simpa using hj⟩
    push Not at hj
    obtain ⟨j, hj'⟩ : ∃ j, pderiv j H ≠ 0 := by
      by_contra hc
      push Not at hc
      have hC := constant_if_zero_derivatives hc
      rw [hC, eval_C] at hp
      exact hH (by rw [hC, hp, map_zero])
    obtain ⟨ℓ, hl, h0, k, hk⟩ := ih (pderiv j H) (by have := pderiv_total_degree_bound_pderiv_degree_vanishing hj'; omega) hj' (hj j)
    refine ⟨ℓ ++ [j], by simp; omega, ?_, k, ?_⟩
    · simpa [List.foldr_append] using h0
    · simpa [List.foldr_append] using hk

variable {K F : Type} [Field K] [Field F]

theorem val_coe_eq_phi (z : valuation_data_diophantine_approximation_framework_2 K F) (a : z.A) : z.val a = z.φ a := by
  simp [valuation_data_diophantine_approximation_framework_2.val]

theorem val_respects_aeval (z : valuation_data_diophantine_approximation_framework_2 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  let w' : σ → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w P = ((aeval w' P : z.A) : K) :=
    (MvPolynomial.comp_aeval_apply w' (z.A.subtype.toIntAlgHom) P).symm
  refine ⟨h1 ▸ (aeval w' P).2, ?_⟩
  rw [h1, val_coe_eq_phi]
  have h2 := MvPolynomial.comp_aeval_apply w' (z.φ.toIntAlgHom) P
  simp only [RingHom.toIntAlgHom_apply] at h2
  have h3 : (fun i => z.φ (w' i)) = z.val ∘ w := funext fun i => (val_coe_eq_phi z (w' i)).symm
  rw [h2, h3]

theorem val_finite_sum_product (z : valuation_data_diophantine_approximation_framework_2 K F) {σ : Type} [Fintype σ] (a b : σ → K) (ha : ∀ o, a o ∈ z.A)
    (hb : ∀ o, b o ∈ z.A) : z.val (∑ o, a o * b o) = ∑ o, z.val (a o) * z.val (b o) := by
  have : ∑ o, a o * b o = ((∑ o, (⟨a o, ha o⟩ : z.A) * ⟨b o, hb o⟩ : z.A) : K) := by simp
  rw [this, val_coe_eq_phi, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_mul, ← val_coe_eq_phi, ← val_coe_eq_phi]

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [show (1 : K) = ((1 : z.A) : K) from rfl, val_coe_eq_phi, map_one]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [show (0 : K) = ((0 : z.A) : K) from rfl, val_coe_eq_phi, map_zero]

theorem val_map_det (z : valuation_data_diophantine_approximation_framework_2 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  rw [h1, val_coe_eq_phi, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M']
  exact (val_coe_eq_phi z _).symm


theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem bounded_via_injective_precomp {σ τ F : Type} [Field F] [NumberField F] {e : ℕ} {R : ℝ} (f : σ → τ)
    (hf : Function.Injective f) (v : τ → F) (h : height_bound_exists_diophantine_approximation_framework_2 e R (v ∘ f)) : height_bound_exists_diophantine_approximation_framework_2 e R v := by
  classical
  obtain ⟨H, hH, hd, hc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  have hR : 0 ≤ R := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hH)
    exact (height_nonneg_height_reduction_main_theorem _).trans (hc α)
  refine ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    (totalDegree_rename_le f H).trans hd, fun m => ?_, by rw [eval_rename]; exact homogeneous_form_eval_diophantine_approximation_main_2⟩
  by_cases hm : ∃ α, Finsupp.mapDomain f α = m
  · obtain ⟨α, rfl⟩ := hm
    rw [coeff_rename_mapDomain f hf]
    exact hc α
  · push Not at hm
    rw [coeff_rename_eq_zero f H m fun α hα => absurd hα (hm α), ht_zero_valuation_height_bounds_5]
    exact hR

theorem approximation_monotone_in_degree_approximation_ring_operations {τ A : Type} [CommRing A] {y : τ → A} {x : A} {a b : ℕ} (hx : bounded_dependence_with_constant a y x)
    (hab : a ≤ b) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift hab hb, he⟩

theorem small_integer {τ A : Type} [CommRing A] (y : τ → A) (n : ℤ) (hn : n.natAbs ≤ 2) :
    bounded_dependence_with_constant 2 y (n : A) := by
  refine ⟨X none - C n, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => n + 1) h
    simp at this
  · rw [sub_eq_add_neg]
    exact polynomial_l1_norm_height.add_height_succ (polynomial_l1_norm_height.X_var none)
      (polynomial_l1_norm_height.neg_height (polynomial_l1_norm_height.int_coeff_bounded (by simpa using hn)))

theorem element_x {τ A : Type} [CommRing A] (y : τ → A) (i : τ) : bounded_dependence_with_constant 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact polynomial_l1_norm_height.add_height_succ (polynomial_l1_norm_height.X_var none)
      (polynomial_l1_norm_height.neg_height (polynomial_l1_norm_height.X_var (some i)))

theorem linear_independent_from_alg_indep (h_dual_derivations : derivation_logarithmic_matrix.existence_dual_derivations) (h_deriv_span : adelic_transcendence_setup.finite_places_bijection.derivation_span_by_transcendence_basis)
    (X : transcendence_data_diophantine_approximation_framework_2) {b : ℕ} (t : Fin b → X.K) (ht : AlgebraicIndependent X.κ t) :
    LinearIndependent X.K (fun k l => X.D l (t k)) := by
  classical
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
  obtain ⟨D', hD'⟩ := h_dual_derivations X.K X.κ S Subtype.val hB
  have exp_nilpotent_intertiner := h_deriv_span X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hinj := ht.injective
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hl : ∀ l, ∑ k', a k' * X.D l (t k') = 0 := fun l => by
    simpa using congrFun ha l
  set E := D' ⟨t k, hS ⟨k, rfl⟩⟩
  have hE : ∀ k', E (t k') = ∑ j, E (X.T j) * X.D j (t k') := fun k' => by
    conv_lhs => rw [exp_nilpotent_intertiner E fun x hx => hD'.1 _ x hx]
    simp
  have hδ : ∀ k', E (t k') = if k = k' then 1 else 0 := fun k' => by
    have := hD'.2 ⟨t k, hS ⟨k, rfl⟩⟩ ⟨t k', hS ⟨k', rfl⟩⟩
    simp only at this
    rw [this]
    congr 1
    exact propext ⟨fun h => hinj (Subtype.ext_iff.1 h), fun h => by rw [h]⟩
  calc a k = ∑ k', a k' * E (t k') := by simp [hδ]
    _ = ∑ j, E (X.T j) * ∑ k', a k' * X.D j (t k') := by
        simp_rw [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hl]

theorem valuation_wronskian_nonzero_existence {K : Type} [Field K] {s b : ℕ} (c : Fin b → Fin s → K) (hc : LinearIndependent K c) :
    ∃ e : Fin b → Fin s, (Matrix.of fun a k => c k (e a)).det ≠ 0 := by
  classical
  let N : Matrix (Fin s) (Fin b) K := Matrix.of fun l k => c k l
  have hrank : N.transpose.rank = b := by
    have hT : N.transpose.row = c := by ext k l; rfl
    rw [Matrix.rank_eq_finrank_span_row, hT, finrank_span_eq_card hc]
    simp
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrank
  have htop : Submodule.span K (Set.range N.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank]; simp)
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' K N.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [h_deformation, htop])
  have hcard : Fintype.card κ = b := by
    rw [← Module.finrank_eq_card_basis B]
    simp
  let e' : Fin b ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e', fun h0 => ?_⟩
  have hrows : LinearIndependent K (Matrix.of fun i k => c k ((a ∘ e') i)).row :=
    (hli.comp e' e'.injective)
  exact (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit).1 hrows) |>.ne_zero h0

theorem exists_nonvanishing_row {s b : ℕ} (V : Fin s → Fin b → ℚ) (e : Fin b → Fin s)
    (he : (Matrix.of fun a k => V (e a) k).det ≠ 0) (h : Fin b → ℚ) (hh : h ≠ 0) :
    ∃ l, ∑ k, h k * V l k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hh
  refine Matrix.eq_zero_of_mulVec_eq_zero he (funext fun a => ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hc (e a)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aeval_aeval_composition_derivation_valuation_fundamentals {σ ι : Type} (φ : σ → MvPolynomial ι ℚ) (x : ι → ℚ) (Q : MvPolynomial σ ℤ) :
    aeval x (aeval φ Q) = aeval (fun o => aeval x (φ o)) Q :=
  MvPolynomial.comp_aeval_apply φ ((aeval x : MvPolynomial ι ℚ →ₐ[ℚ] ℚ).restrictScalars ℤ) Q

theorem bounded_monotone_params {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {v : σ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e R v) (he : e ≤ e') (hR : R ≤ R') : height_bound_exists_diophantine_approximation_framework_2 e' R' v := by
  obtain ⟨H, hH, hd, hc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, homogeneous_form_eval_diophantine_approximation_main_2⟩

end lift_preserves_triple_property

open lift_preserves_triple_property in
theorem instance_height_bound_descent_and_lift : lift_preserves_triple_property := by
  intro h_dual_derivations h_deriv_span G G' hL h_intro_55 auxiliary_inequality_main_result jacobian_nondegenerate X g b t r J h_index_var hti hsize hrel
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨h_intro_33, h_open_cover_2, quad_bound, symplectic_faithful⟩ := h_index_var
  obtain ⟨_, h_intro_var_28, _, _, _, _, h_invariant, derivation_bound, _⟩ := h_intro_55
  set L := G^[3] g with hessian_def
  have g_in_closure : g ≤ L := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g
  have bound_result : G L ≤ G' g := hL.le (i := 4) (Function.iterate_succ_apply' G 3 g).symm.le (by norm_num)
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans quad_bound.1
  have h_g_le_g_prime : (G L : ℝ) ≤ G' g := by exact_mod_cast bound_result
  have h_valuation_compat_2 : X.valuation_compatibility_state_machine_expansion L (G L) J := by
    refine ⟨⟨h_intro_33.indep, h_intro_33.base, h_intro_33.top, h_intro_33.card_le.trans g_in_closure,
      ⟨fun j => approximation_monotone_in_degree_approximation_ring_operations (h_intro_33.size.1 j) g_in_closure, fun l => approximation_monotone_in_degree_approximation_ring_operations (h_intro_33.size.2.1 l) g_in_closure,
        fun i => approximation_monotone_in_degree_approximation_ring_operations (h_intro_33.size.2.2 i) g_in_closure⟩⟩,
      ⟨fun l => (h_open_cover_2.1 l).trans ?_, fun i => (h_open_cover_2.2 i).trans ?_⟩,
      ⟨h_g_le_g_prime.trans quad_bound.1, fun k => (mul_le_mul_of_nonneg_right h_g_le_g_prime (height_nonneg_height_reduction_main_theorem _)).trans (quad_bound.2 k)⟩,
      fun f hf => symplectic_faithful f (approximation_monotone_in_degree_approximation_ring_operations hf bound_result)⟩ <;>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast g_in_closure) left_kernel_of_one_minus_eps
  have hmem : ∀ f, bounded_dependence_with_constant L X.y f → f ∈ X.z.A := fun f hf => h_valuation_compat_2.2.2.2 f (approximation_monotone_in_degree_approximation_ring_operations hf (hG.lower_tail_sup L).le)
  have kernel_nonzero : ∀ f, bounded_dependence_with_constant L X.y f → f ≠ 0 → X.z.val f ≠ 0 := fun f hf h0 => ((auxiliary_inequality_main_result X L J).2 h_valuation_compat_2 f hf).1 h0
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, h_intro_33.indep⟩
  have hcard := h_intro_33.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_thousand_le : g + 2 ≤ G g := hG.frame_growth_lower_bound g
  have h_iterate_bound_17 : 2 * G g ≤ G^[2] g := by
    have := hG.c_plus_8_le_C (i := 1) (b := g) (x := G g) (y := G g) le_rfl le_rfl
    rw [two_mul]; exact this
  have hdc_2 : ∀ l a, X.D l (X.c (X.j a)) = 0 := fun l a => X.vertical l _ (by
    rw [h_intro_33.base]; exact IntermediateField.subset_adjoin _ _ ⟨X.j a, rfl⟩)
  have bounded_submodule_family : ∀ l, E.good_tuple_structure_truncated_gauge_approximation (g + 2) (fun i => X.D l (E.y i)) := fun l => by
    refine ⟨by simp [E]; omega, by simp [E]; omega, fun i => ?_⟩
    rcases i with a | i
    · change bounded_dependence_with_constant (g + 2) X.y (X.D l (X.c (X.j a)))
      rw [hdc_2]
      exact approximation_monotone_in_degree_approximation_ring_operations (by simpa using small_integer X.y 0 (by norm_num)) (by omega)
    · change bounded_dependence_with_constant (g + 2) X.y (X.D l (X.T i))
      rw [X.dual]
      split_ifs
      · exact approximation_monotone_in_degree_approximation_ring_operations (by simpa using small_integer X.y 1 (by norm_num)) (by omega)
      · exact approximation_monotone_in_degree_approximation_ring_operations (by simpa using small_integer X.y 0 (by norm_num)) (by omega)
  have h_diff_det_2 : ∀ l k, bounded_dependence_with_constant (G (g + 2)) X.y (X.D l (t k)) := fun l k =>
    derivation_bound E (g + 2) (X.D l) (t k) (bounded_submodule_family l) (approximation_monotone_in_degree_approximation_ring_operations (hsize k) (by omega))
  have h_bounded_dependence_16 : ∀ l k, bounded_dependence_with_constant L X.y (X.D l (t k)) := fun l k =>
    approximation_monotone_in_degree_approximation_ring_operations (h_diff_det_2 l k) (hG.up (hG.iterate_bound_apply_g (i := 1) h_thousand_le) (by norm_num))
  have hli := linear_independent_from_alg_indep h_dual_derivations h_deriv_span X.totranscendence_data_diophantine_approximation_framework_2 t hti
  have hbs : b ≤ X.s := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e, he⟩ := valuation_wronskian_nonzero_existence _ hli
  let inductive_step_bounded_approximation_arrays : Fin X.s → Fin b → ℚ := fun l k => X.z.val (X.D l (t k))
  have hV : (Matrix.of fun a k => inductive_step_bounded_approximation_arrays (e a) k).det ≠ 0 := by
    have log_height_upper_bound_height_bounds_and_monotonicity : bounded_dependence_with_constant (G (G (g + 2))) X.y (Matrix.of fun a k => X.D (e a) (t k)).det :=
      (h_intro_var_28 E (G (g + 2)) (Fin b)).2 _ (by simp; have := hG.lower_tail_sup (g + 2); omega) fun a k => h_diff_det_2 _ _
    have := kernel_nonzero _ (approximation_monotone_in_degree_approximation_ring_operations log_height_upper_bound_height_bounds_and_monotonicity (hG.iterate_bound_apply_g (i := 2) (hG.iterate_bound_apply_g (i := 1) h_thousand_le))) he
    rw [val_map_det X.z (Matrix.of fun a k => X.D (e a) (t k)) fun a k => hmem _ (h_bounded_dependence_16 _ _)] at this
    simpa [inductive_step_bounded_approximation_arrays] using this
  let x : Fin b ⊕ Fin X.s → ℚ := Sum.elim (fun k => X.z.val (t k)) (fun i => X.z.val (X.T i))
  let prefix_filter_set : Finset (Fin b ⊕ Fin X.s) := Finset.univ.map Function.Embedding.inl
  let eT : Fin b → prefix_filter_set := fun k => ⟨Sum.inl k, by simp [prefix_filter_set]⟩
  have h_ramification_tower : Function.Bijective eT := by
    refine ⟨fun k k' h => by simpa [eT] using h, fun u => ?_⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 u.2
    exact ⟨k, Subtype.ext hk⟩
  have hTcard : prefix_filter_set.card ≤ g := by simp [prefix_filter_set]; omega
  obtain ⟨H₀, h_mem_ideal, total_coeff_degree, h_deg, homogeneous_form_eval_diophantine_approximation_main_2⟩ := bounded_via_injective_precomp eT h_ramification_tower.1 (fun u : prefix_filter_set => x u) hrel
  obtain ⟨ℓ, hℓ, h0, ring_int_embedding, hj0⟩ := exists_nonvanishing_derivative_at_root_derivation_valuation_fundamentals (fun u : prefix_filter_set => x u) g H₀ total_coeff_degree h_mem_ideal homogeneous_form_eval_diophantine_approximation_main_2
  set Q := ℓ.foldr (fun i P => pderiv i P) H₀ with hQ
  have discrete_gaussian_lattice : (fun k => eval (fun u : prefix_filter_set => x u) (pderiv (eT k) Q)) ≠ 0 := fun hz => by
    obtain ⟨k, hk⟩ := h_ramification_tower.2 ring_int_embedding
    exact hj0 (by rw [← hk]; exact congrFun hz k)
  obtain ⟨l, hl⟩ := exists_nonvanishing_row inductive_step_bounded_approximation_arrays e hV _ discrete_gaussian_lattice
  choose P hPb hP0 hP1 using fun k => h_invariant E g (t k) (hsize k)
  let construct_vector_from_key : Fin b → Option (Fin X.m ⊕ Fin X.s) → X.K := fun k o => o.elim (t k) X.y
  have hyA : ∀ k o, construct_vector_from_key k o ∈ X.z.A := fun k o => by
    rcases o with _ | a | i
    · exact hmem _ (approximation_monotone_in_degree_approximation_ring_operations (hsize k) g_in_closure)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  have hyS : ∀ k o, bounded_dependence_with_constant (2 * G g) X.y (construct_vector_from_key k o) := fun k o => by
    rcases o with _ | i
    · exact approximation_monotone_in_degree_approximation_ring_operations (hsize k) (by omega)
    · exact approximation_monotone_in_degree_approximation_ring_operations (element_x X.y i) (by omega)
  have analytic_bound : ∀ k o, bounded_dependence_with_constant L X.y (aeval (construct_vector_from_key k) (pderiv o (P k))) := fun k o => by
    have hb1 : main_estimates_and_descent (2 * G g) (1 : MvPolynomial (Option (Fin X.m ⊕ Fin X.s)) ℤ) := by
      rw [← C_1]; exact polynomial_l1_norm_height.int_coeff_bounded (by simpa using Nat.one_le_two_pow)
    have := (h_intro_var_28 E (2 * G g) (Option (Fin X.m ⊕ Fin X.s))).1 (construct_vector_from_key k) (aeval (construct_vector_from_key k) (pderiv o (P k))) (hyS k)
      ⟨pderiv o (P k), 1, polynomial_l1_norm_height.pderiv_height (hPb k) o, hb1, by simp, by simp⟩
    exact approximation_monotone_in_degree_approximation_ring_operations this (hG.iterate_bound_apply_g (i := 2) h_iterate_bound_17)
  let π := Fin X.m ⊕ H₀.support
  let p : π → ℚ := Sum.elim (fun a => X.z.val (X.c (X.j a))) (fun m => H₀.coeff m.1)
  let f : Fin b → Option (Fin X.m ⊕ Fin X.s) → π ⊕ (Fin b ⊕ Fin X.s) := fun k o =>
    o.elim (Sum.inr (Sum.inl k)) (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inr i)))
  let ρ : Fin b ⊕ Fin X.s → MvPolynomial (π ⊕ (Fin b ⊕ Fin X.s)) ℤ := Sum.elim (fun k => rename (f k) (P k))
    (fun i => if i = l then bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core.core_height_reduction_holds.lifted_iterated_derivative (Fin X.m) H₀ ℓ else 0)
  let T' : Finset (Fin b ⊕ Fin X.s) := (Finset.univ.erase l).map Function.Embedding.inr
  have hT' : ∀ i, i ≠ l → Sum.inr i ∈ T' := fun i hi =>
    Finset.mem_map.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  have h_subst_inl : ∀ k, subst p (ρ (Sum.inl k)) =
      aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (P k) :=
    fun k => by simp only [ρ, subst, Sum.elim_inl, aeval_rename]; rfl
  have hxk : ∀ k, (fun o => aeval x (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) =
      X.z.val ∘ construct_vector_from_key k := fun k => by
    funext o
    rcases o with _ | a | i <;> simp [f, p, x, construct_vector_from_key, filtration_data_structure_submodule_filtration_floor_decomposition.y]
  have h_subst_eq_rename : subst p (ρ (Sum.inr l)) = rename Subtype.val Q := by
    simp only [ρ, Sum.elim_inr, ite_true]
    exact bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core.core_height_reduction_holds.lifted_iterated_derivative_eval H₀ ℓ _
  have h_pow_ne_zero_3 : ∀ k, aeval (construct_vector_from_key k) (P k) = 0 := hP0
  have h_pderiv_nonzero : ∀ k, aeval (construct_vector_from_key k) (pderiv none (P k)) ≠ 0 := hP1
  have jacobian_nondegen : jacobian_nondegeneracy_algebraic_independence_bounding T' (fun i => subst p (ρ i)) x := by
    refine ⟨fun i hi => ?_, fun v cons_le_sum_pairs boolean_component_weight => ?_⟩
    · rcases i with k | i
      · dsimp only
        rw [h_subst_inl k, aeval_aeval_composition_derivation_valuation_fundamentals, hxk k, ← (val_respects_aeval X.z _ (hyA k) _).2, h_pow_ne_zero_3 k, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
      · have zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l := by
          by_contra h
          exact hi (hT' i h)
        dsimp only
        rw [zero_set_degree_bound_degree_bounds_and_linear_dependence, h_subst_eq_rename, aeval_rename]
        exact h0
    · have h_val_lt_one_5 : ∀ k, v (Sum.inl k) = v (Sum.inr l) * inductive_step_bounded_approximation_arrays l k := fun k => by
        have h1 := boolean_component_weight (Sum.inl k) (by simp [T'])
        dsimp only at h1
        rw [h_subst_inl k, directional_derivative_composition] at h1
        have hA : ∀ o, aeval x (aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (pderiv o (P k))) = X.z.val (aeval (construct_vector_from_key k) (pderiv o (P k))) :=
          fun o => by rw [aeval_aeval_composition_derivation_valuation_fundamentals, hxk k, (val_respects_aeval X.z _ (hyA k) _).2]
        have hW : ∀ o, ∑ u, v u * aeval x (pderiv u (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) = o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) :=
          fun o => by
            rcases o with _ | a | i
            · exact directional_derivative_of_variable_derivation_valuation_fundamentals x v (Sum.inl k)
            · show ∑ u, v u * aeval x (pderiv u (C (p (Sum.inl a)))) = 0
              simp
            · exact directional_derivative_of_variable_derivation_valuation_fundamentals x v (Sum.inr i)
        simp_rw [hA, hW] at h1
        have hD := derivation_polynomial_evaluation_formula ((X.D l).restrictScalars ℤ) (construct_vector_from_key k) (P k)
        rw [h_pow_ne_zero_3 k, map_zero] at hD
        have bound_le_t : ∀ o, ((X.D l).restrictScalars ℤ) (construct_vector_from_key k o) ∈ X.z.A := fun o => by
          rcases o with _ | a | i
          · exact hmem _ (h_bounded_dependence_16 l k)
          · show X.D l (X.c (X.j a)) ∈ X.z.A
            rw [hdc_2]; exact zero_mem _
          · show X.D l (X.T i) ∈ X.z.A
            rw [X.dual]; split_ifs
            · exact one_mem _
            · exact zero_mem _
        have hU := congrArg X.z.val hD
        rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, val_finite_sum_product X.z _ _ (fun o => (val_respects_aeval X.z _ (hyA k) _).1) bound_le_t] at hU
        have hUo : ∀ o, X.z.val (((X.D l).restrictScalars ℤ) (construct_vector_from_key k o)) =
            o.elim (inductive_step_bounded_approximation_arrays l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0) := fun o => by
          rcases o with _ | a | i
          · rfl
          · show X.z.val (X.D l (X.c (X.j a))) = 0
            rw [hdc_2, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
          · show X.z.val (X.D l (X.T i)) = if l = i then 1 else 0
            rw [X.dual]; split_ifs
            · exact valuation_maps_one_to_one_valuation_ring_hom_and_derivations X.z
            · exact valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations X.z
        simp_rw [hUo] at hU
        set c := v (Sum.inr l)
        have derivation_comb_zero : ∑ o, X.z.val (aeval (construct_vector_from_key k) (pderiv o (P k))) *
            (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * o.elim (inductive_step_bounded_approximation_arrays l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) = 0 := by
          have : ∀ o, X.z.val (aeval (construct_vector_from_key k) (pderiv o (P k))) *
              (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
                c * o.elim (inductive_step_bounded_approximation_arrays l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) =
              X.z.val (aeval (construct_vector_from_key k) (pderiv o (P k))) *
                o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * (X.z.val (aeval (construct_vector_from_key k) (pderiv o (P k))) *
                o.elim (inductive_step_bounded_approximation_arrays l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) := fun o => by ring
          rw [Finset.sum_congr rfl fun o _ => this o, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hU]
          ring
        rw [Fintype.sum_option, Fintype.sum_sum_type] at derivation_comb_zero
        have hz2 : ∀ i, X.z.val (aeval (construct_vector_from_key k) (pderiv (some (Sum.inr i)) (P k))) *
            (v (Sum.inr i) - c * (if l = i then 1 else 0)) = 0 := fun i => by
          by_cases hi : l = i
          · rw [ite_eq_left_iff.2 (fun h => absurd hi h) , ← hi]; ring
          · rw [ite_eq_right_iff.2 (fun h => absurd h hi), cons_le_sum_pairs _ (hT' i (Ne.symm hi))]; ring
        simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, sub_zero, mul_zero,
          Finset.sum_const_zero, hz2, add_zero] at derivation_comb_zero
        have hAn := kernel_nonzero _ (analytic_bound k none) (h_pderiv_nonzero k)
        rw [(val_respects_aeval X.z _ (hyA k) _).2] at hAn
        rw [(val_respects_aeval X.z _ (hyA k) _).2] at derivation_comb_zero
        have := (mul_eq_zero.1 derivation_comb_zero).resolve_left hAn
        linarith
      have h2 := boolean_component_weight (Sum.inr l) (by simp [T'])
      dsimp only at h2
      have h_aeval_eq_6 : ∀ R : MvPolynomial prefix_filter_set ℚ, rename Subtype.val R =
          aeval (fun u : prefix_filter_set => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) R := fun R => by
        rw [← aeval_X_left_apply (rename Subtype.val R), aeval_rename]; rfl
      rw [h_subst_eq_rename, h_aeval_eq_6, directional_derivative_composition] at h2
      simp_rw [directional_derivative_of_variable_derivation_valuation_fundamentals] at h2
      have hB : ∀ u' : prefix_filter_set, aeval x (aeval (fun u : prefix_filter_set => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ))
          (pderiv u' Q)) = eval (fun u : prefix_filter_set => x u) (pderiv u' Q) := fun u' => by
        rw [← h_aeval_eq_6, aeval_rename]
        rfl
      simp_rw [hB] at h2
      rw [← Fintype.sum_bijective eT h_ramification_tower (fun k => eval (fun u : prefix_filter_set => x u) (pderiv (eT k) Q) * v (Sum.inl k))
        (fun u' : prefix_filter_set => eval (fun u : prefix_filter_set => x u) (pderiv u' Q) * v u'.1) (fun k => rfl)] at h2
      simp_rw [h_val_lt_one_5] at h2
      have h3 : v (Sum.inr l) * ∑ k, eval (fun u : prefix_filter_set => x u) (pderiv (eT k) Q) * inductive_step_bounded_approximation_arrays l k = 0 := by
        rw [Finset.mul_sum, ← h2]
        exact Finset.sum_congr rfl fun k _ => by ring
      have v_eval_ratio_eq : v (Sum.inr l) = 0 := (mul_eq_zero.1 h3).resolve_right hl
      funext u
      rcases u with k | i
      · rw [h_val_lt_one_5, v_eval_ratio_eq, zero_mul]; rfl
      · by_cases hi : i = l
        · rw [hi, v_eval_ratio_eq]; rfl
        · exact cons_le_sum_pairs _ (hT' i hi)
  have h_g_le_l : G g ≤ L := hG.up (i := 1) (j := 3) (b := g) (x := G g) le_rfl (by norm_num)
  have hgg : g + g ≤ G g := hG.c_plus_8_le_C (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
  have hL2 : b + X.s ≤ L := by omega
  have hN : (g + 1) ^ g ≤ G^[2] g :=
    hG.two_pow_q_le_C (i := 1) (le_trans (Nat.le_succ _) h_thousand_le : g + 1 ≤ G g) (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)
  have hNN : (g + 1) ^ g * (g + 1) ^ g ≤ L := hG.entropy_subadditive (i := 2) hN hN
  have hbound : ∀ i, main_estimates_and_descent L (ρ i) := by
    intro i
    rcases i with k | i
    · exact polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h_g_le_l (polynomial_l1_norm_height.rename_height (hPb k) (f k))
    · show main_estimates_and_descent L (if i = l then _ else 0)
      split_ifs
      · obtain ⟨h1, h2⟩ := bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core.core_height_reduction_holds.lifted_poly_degree_and_card_bound (γ := Fin X.m) ℓ total_coeff_degree hTcard hℓ
        exact ⟨h1.trans (by omega), h2.trans (hNN.trans Nat.lt_two_pow_self.le)⟩
      · exact polynomial_l1_norm_height.content_zero_bounded L
  have apply_bound_result := jacobian_nondegenerate L ℚ π (Fin b ⊕ Fin X.s) p T' ρ x (by simp; omega) hbound jacobian_nondegen (Sum.inr l)
  let φ : Option T' → Fin X.s := fun o => o.elim l fun u => u.1.elim (fun _ => l) id
  have exists_inr_ne_zero : ∀ u : T', ∃ i, i ≠ l ∧ u.1 = Sum.inr i := fun u => by
    obtain ⟨i, hi, hu⟩ := Finset.mem_map.1 u.2
    exact ⟨i, (Finset.mem_erase.1 hi).1, hu.symm⟩
  have hφ : Function.Injective φ := by
    intro o o' h
    rcases o with _ | u <;> rcases o' with _ | u'
    · rfl
    · obtain ⟨i', hi', hu'⟩ := exists_inr_ne_zero u'
      simp only [φ, Option.elim, hu', Sum.elim_inr, id] at h
      exact absurd h.symm hi'
    · obtain ⟨i, hi, hu⟩ := exists_inr_ne_zero u
      simp only [φ, Option.elim, hu, Sum.elim_inr, id] at h
      exact absurd h hi
    · obtain ⟨i, hi, hu⟩ := exists_inr_ne_zero u
      obtain ⟨i', hi', hu'⟩ := exists_inr_ne_zero u'
      simp only [φ, Option.elim, hu, hu', Sum.elim_inr, id] at h
      exact congrArg some (Subtype.ext (by rw [hu, hu', h]))
  have hcomp : (X.z.val ∘ X.T) ∘ φ = fun o : Option T' => o.elim (x (Sum.inr l)) fun u => x u := by
    funext o
    rcases o with _ | u
    · rfl
    · obtain ⟨i, hi, hu⟩ := exists_inr_ne_zero u
      simp [φ, hu, x]
  have h_aux_2 := bounded_via_injective_precomp φ hφ (X.z.val ∘ X.T) (by rw [hcomp]; exact apply_bound_result)
  refine bounded_monotone_params h_aux_2 bound_result ?_
  set S := ∑ k, ht (X.z.val (X.c k)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => height_nonneg_height_reduction_main_theorem _
  have hr0 : 0 ≤ r := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h_mem_ideal)
    exact (height_nonneg_height_reduction_main_theorem _).trans (h_deg α)
  have h_sum_bound_13 : ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) ≤ g * S := by
    calc _ ≤ ∑ _a : Fin X.m, S := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun k => ht (X.z.val (X.c k))) (fun k _ => height_nonneg_height_reduction_main_theorem _)
            (Finset.mem_univ (X.j a))
      _ = X.m * S := by simp
      _ ≤ g * S := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : X.m ≤ g)) hS0
  have h_sum_eq_2 : ∑ m : H₀.support, ht (H₀.coeff m.1) ≤ ((g + 1) ^ g : ℕ) * r := by
    calc _ ≤ ∑ _m : H₀.support, r := Finset.sum_le_sum fun m _ => h_deg m.1
      _ = H₀.support.card * r := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core.core_height_reduction_holds.gheight_support_bound total_coeff_degree hTcard) hr0
  have radical_sum : ∑ k, ht (p k) =
      ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) + ∑ m : H₀.support, ht (H₀.coeff m.1) :=
    Fintype.sum_sum_type _
  set N := (g + 1) ^ g with card_def_2
  have hC : G L * (1 + g + N) ≤ G' g := by
    have h4 : G L ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).symm.le
    have nat_cast_mul_eq : 1 + g ≤ G^[2] g := hG.up (i := 1) (j := 2) (b := g) (x := 1 + g) (by show 1 + g ≤ G g; omega) (by norm_num)
    have h3 : 1 + g + N ≤ G^[4] g := hG.up (hG.c_plus_8_le_C (i := 2) nat_cast_mul_eq hN) (by norm_num)
    exact hL.le (hG.entropy_subadditive (i := 4) h4 h3) (by norm_num)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (G L : ℝ) * (1 + ∑ k, ht (p k)) ≤ G L * ((1 + g + N) * (1 + r + S)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [radical_sum]
        nlinarith [mul_nonneg hg0 hr0, mul_nonneg valuation_bound_submodule_2 hS0, mul_nonneg hg0 hS0, mul_nonneg valuation_bound_submodule_2 hr0]
    _ = ((G L * (1 + g + N) : ℕ) : ℝ) * (1 + r + S) := by push_cast; ring
    _ ≤ G' g * (1 + r + S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
