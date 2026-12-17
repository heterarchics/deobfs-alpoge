module
public import Proofs.valuation_bounded_sets

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V.transcendental_valuation_approximation

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [transcendental_extension_class_valuation_derivation_degree K F] {t : F}
set_option linter.unusedSectionVars false

structure transcendental_extension_transcendental_valuation_approximation_2 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (t : F) : Prop where
  tr : Transcendental K t

def valuation_exponential_bound_transcendental_valuation_approximation_2 (f : F) (D : derivation_structure_standard_etale_charts K F) : Prop := ∀ v : place_type_measure_minkowski_constructions K F, v.1 f = WithZero.exp (-D v)

def height_valuation_identity (t : F) (H : derivation_structure_standard_etale_charts K F) : Prop := ∀ v : place_type_measure_minkowski_constructions K F, WithZero.exp (H v) = max 1 (v.1 t)

theorem transcendental_extension_transcendental_valuation_approximation_2.fin (h : transcendental_extension_transcendental_valuation_approximation_2 K t) : FiniteDimensional K⟮t⟯ F := transcendental_finite_dimensional_valuation_derivation_degree h.tr

theorem transcendental_extension_transcendental_valuation_approximation_2.transcendental_substitution (_ : transcendental_extension_transcendental_valuation_approximation_2 K t) {u : F} (hu : Transcendental K u) : transcendental_extension_transcendental_valuation_approximation_2 K u := ⟨hu⟩

theorem transcendental_extension_transcendental_valuation_approximation_2.inv_2 (h : transcendental_extension_transcendental_valuation_approximation_2 K t) : transcendental_extension_transcendental_valuation_approximation_2 K t⁻¹ := ⟨fun c => h.tr (IsAlgebraic.inv_iff.1 c)⟩

theorem transcendental_extension_transcendental_valuation_approximation_2.exists_place_over_prime (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (a : K) : ∃ P : place_type_measure_minkowski_constructions K F, P.1 (t - algebraMap K F a) < 1 :=
  V.exists_place_over_prime h.tr a

theorem transcendental_extension_transcendental_valuation_approximation_2.lead (_ : transcendental_extension_transcendental_valuation_approximation_2 K t) (D : derivation_structure_standard_etale_charts K F) (P : place_type_measure_minkowski_constructions K F) : ∃ l : bounded_element_submodule D →ₗ[K] K,
    (∀ f : bounded_element_submodule D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : bounded_element_submodule D, l f = 0 ↔ (f : F) ∈ bounded_element_submodule (D - scaled_base_point P) := V.lead D P

theorem transcendental_extension_transcendental_valuation_approximation_2.ring_hom_to_spec_construction (_ : transcendental_extension_transcendental_valuation_approximation_2 K t) (P : place_type_measure_minkowski_constructions K F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap K F (P.ev f)) < 1 := P.ring_hom_to_spec_construction hf

open WithZero Polynomial

theorem finsupp_nonneg_degree_nonneg {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun x _ => h x

theorem ite_one_zero {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) : p D := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (finsupp_nonneg_degree_nonneg hD)
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have k : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e
        simp
        omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ k (ih k (by rw [map_sub, hN, Finsupp.degree_single]; omega))

theorem valuation_algebra_map_le_one_transcendental_valuation_approximation_2 (P : place_type_measure_minkowski_constructions K F) (a : K) : P.1 (algebraMap K F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem alg_closed_elem_algebraic_or_transcendental (K : Type) {F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : F) :
    (∃ a, f = algebraMap K F a) ∨ Transcendental K f := by
  refine (em (IsAlgebraic K f)).imp (fun h => ?_) id
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  exact ⟨a, ha.symm⟩

theorem valuation_aeval_le_one_transcendental_valuation_approximation_2 (P : place_type_measure_minkowski_constructions K F) {x : F} (h : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_algebra_map_le_one_transcendental_valuation_approximation_2 P _) (pow_le_one' h _)

theorem algebra_eval_extension (S : Finset (place_type_measure_minkowski_constructions K F)) {P Q : place_type_measure_minkowski_constructions K F} (hQ : P ≠ Q) :
    ∃ b, P.1 b = 1 ∧ Q.1 b < 1 ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
  classical
  obtain ⟨a, a1, a2⟩ : ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := by
    by_contra! e
    exact hQ (place_type_measure_minkowski_constructions.valuation_extensionality_valuation_derivation_degree_3 e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert P S).image fun R => R.ev a)
  have ceiling_quotient_formula : ∀ R : place_type_measure_minkowski_constructions K F, 1 < R.1 a → 1 < R.1 (a - algebraMap K F c) := fun R e => by
    rwa [R.1.map_sub_eq_of_lt_left ((valuation_algebra_map_le_one_transcendental_valuation_approximation_2 R c).trans_lt e)]
  have degree_formula_local_embedding_approximation : ∀ R ∈ insert P S, R.1 a ≤ 1 → R.1 (a - algebraMap K F c) = 1 := fun R hR e =>
    le_antisymm (R.1.map_sub_le e (valuation_algebra_map_le_one_transcendental_valuation_approximation_2 R c)) (not_lt.1 fun e' =>
      hc (Finset.mem_image.2 ⟨R, hR, R.ev_eq_section_hom e'⟩))
  refine ⟨(a - algebraMap K F c)⁻¹, by rw [map_inv₀, degree_formula_local_embedding_approximation P (by simp) a1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (ceiling_quotient_formula Q a2), fun R hR => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (R.1 a) 1 with e | e
  · exact (degree_formula_local_embedding_approximation R (by simp [hR]) e).ge
  · exact (ceiling_quotient_formula R e).le

theorem valuation_agreement_on_integral_closure {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

theorem approx (S : Finset (place_type_measure_minkowski_constructions K F)) (P : place_type_measure_minkowski_constructions K F) (n : place_type_measure_minkowski_constructions K F → ℤ) :
    ∃ z, P.1 z = exp (n P) ∧ ∀ Q ∈ S, Q.1 z ≤ exp (n Q) := by
  classical
  have u0 : P.u ^ (-n P) ≠ 0 := zpow_ne_zero _ fun e => by simpa [e] using P.valuation_uniformizer_properties.1.symm
  have k : ∀ Q : place_type_measure_minkowski_constructions K F, ∃ b, P.1 b = 1 ∧ Q.1 (P.u ^ (-n P) * b) ≤ exp (n Q) ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
    intro Q
    by_cases e : P = Q
    · refine ⟨1, map_one _, ?_, fun R _ => (map_one _).le⟩
      rw [← e, mul_one, map_zpow₀, P.valuation_uniformizer_properties.1, ← exp_zsmul]
      simp
    obtain ⟨b, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := algebra_eval_extension S e
    refine ⟨b ^ (log (Q.1 (P.u ^ (-n P))) - n Q).toNat, by rw [map_pow, exponential_size_bound, one_pow], ?_,
      fun R hR => by rw [map_pow]; exact pow_le_one' (card_le_two_pow_threshold R hR) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero Q.1).2 u0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (valuation_agreement_on_integral_closure.1 product_le_exponential) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b exponential_size_bound product_le_exponential card_le_two_pow_threshold using k
  refine ⟨P.u ^ (-n P) * ∏ Q ∈ S, b Q, ?_, fun Q hQ => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun Q _ => exponential_size_bound Q, map_zpow₀, P.valuation_uniformizer_properties.1, ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hQ, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun R _ => card_le_two_pow_threshold R Q hQ)).trans (product_le_exponential Q)

theorem auxiliary_finset (S : Finset (place_type_measure_minkowski_constructions K F)) {E : derivation_structure_standard_etale_charts K F} (hE : 0 ≤ E) : E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0 := by
  refine ite_one_zero (p := fun E : derivation_structure_standard_etale_charts K F => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun c _ => Subsingleton.elim _ _⟩)
    (fun E P hE ih hS => ?_) hE
  have le : ∀ Q, E Q ≤ (E + scaled_base_point P) Q := fun Q => by
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q
  have schwarz_lemma_monotonicity : ∀ Q, 0 ≤ E Q := hE
  have hP : P ∈ S := hS (Finsupp.mem_support_iff.2 (by have := schwarz_lemma_monotonicity P; simp; omega))
  obtain ⟨N, z, e, derivation_pair_in_closure, total_scale⟩ := ih fun Q hQ => hS (Finsupp.mem_support_iff.2 
    (((schwarz_lemma_monotonicity Q).lt_of_ne' (Finsupp.mem_support_iff.1 hQ)).trans_le (le Q)).ne')
  obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := approx S P fun Q => -E Q
  refine ⟨N + 1, Fin.cons w z, by simp [e], fun i Q hQ => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((between_points_inequality Q hQ).trans ?_) (fun i => derivation_pair_in_closure i Q hQ) i
    rw [← exp_zero, exp_le_exp]
    simpa using schwarz_lemma_monotonicity Q
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have k := total_scale (fun i => c i.succ) fun Q hQ => by
    rw [← add_sub_cancel_left (c 0 • w) (∑ i : Fin N, c i.succ • z i)]
    refine Q.1.map_sub_le ((hc Q hQ).trans (exp_le_exp.2 (neg_le_neg (le Q)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one_transcendental_valuation_approximation_2 Q _)).trans (between_points_inequality Q hQ)
  have k' : ∀ i : Fin N, c i.succ = 0 := congrFun k
  funext i
  refine Fin.cases (by_contra fun c0 => ?_) k' i
  have := hc P hP
  simp only [k', zero_smul, Finset.sum_const_zero, add_zero] at this
  rw [Algebra.smul_def, map_mul, P.2.2 _ c0, one_mul, period_matrix_col0, exp_le_exp] at this
  simp at this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem degree_bound_by_finrank {x : F} (h : transcendental_extension_transcendental_valuation_approximation_2 K x) {E : derivation_structure_standard_etale_charts K F} (hE : 0 ≤ E)
    (hx : ∀ P ∈ E.support, P.1 x ≤ exp (-E P)) : E.degree ≤ finrank K⟮x⟯ F := by
  obtain ⟨N, z, e, derivation_pair_in_closure, total_scale⟩ := auxiliary_finset E.support hE le_rfl
  have x0 : x ≠ 0 := fun e => h.tr (e ▸ isAlgebraic_zero)
  have k : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun n q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (total_scale (fun i => (q i).coeff 0) fun Q hQ => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (Q.1.map_sum_le fun i _ => ?_)).trans (hx Q hQ)
      rw [map_mul]
      refine mul_le_one' (valuation_aeval_le_one_transcendental_valuation_approximation_2 Q ((hx Q hQ).trans ?_) _) (derivation_pair_in_closure i Q hQ)
      rw [← exp_zero, exp_le_exp]
      simpa using hE Q)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left x0⟩
  have k' : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (k 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := k _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := h.fin
  have li : LinearIndependent (Algebra.adjoin K {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, k' n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [e, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯).1
    li).fintype_card_le_finrank

theorem coprime_zero_set_finite {x : F} (h : transcendental_extension_transcendental_valuation_approximation_2 K x) : {P : place_type_measure_minkowski_constructions K F | P.1 x < 1}.Finite := by
  classical
  by_contra i
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq i (finrank K⟮x⟯ F + 1)
  have e : ∀ P, (∑ Q ∈ S, scaled_base_point Q) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have := degree_bound_by_finrank h (E := ∑ Q ∈ S, scaled_base_point Q) (fun P => by rw [e]; split_ifs <;> simp) fun P hP => by
    rw [Finsupp.mem_support_iff, e] at hP
    rw [e]
    split_ifs at hP ⊢ with k
    · exact valuation_agreement_on_integral_closure.1 (hS k)
    · exact (hP rfl).elim
  simp [c] at this

theorem approx_neg_D_join_zero {f : F} {D : derivation_structure_standard_etale_charts K F} (h : valuation_exponential_bound_transcendental_valuation_approximation_2 f D) : height_valuation_identity f ((-D) ⊔ 0) := fun v => by
  rw [h v, ← exp_zero, Finsupp.sup_apply, max_comm]
  exact (Monotone.map_max fun _ _ => exp_le_exp.2)

theorem approx_inv_neg_D {f : F} {D : derivation_structure_standard_etale_charts K F} (h : valuation_exponential_bound_transcendental_valuation_approximation_2 f D) : valuation_exponential_bound_transcendental_valuation_approximation_2 f⁻¹ (-D) := fun v => by
  rw [map_inv₀, h v]
  simp

theorem approx_nonzero (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {f : F} {D : derivation_structure_standard_etale_charts K F} (hD : valuation_exponential_bound_transcendental_valuation_approximation_2 f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, -⟩ := h.exists_place_over_prime 0
  simpa using (hD P).symm

theorem adjoin_eq_finrank_of_mutual_membership {x y : F} (h₁ : x ∈ K⟮y⟯) (h₂ : y ∈ K⟮x⟯) : finrank K⟮x⟯ F = finrank K⟮y⟯ F :=
  congrArg (fun K : IntermediateField K F => finrank K F)
    (le_antisymm (adjoin_simple_le_iff.2 h₁) (adjoin_simple_le_iff.2 h₂))

theorem valuation_of_unit_is_bot (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (P : place_type_measure_minkowski_constructions K F) : bounded_element_submodule (-scaled_base_point P) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [mem_bounded_iff_valuation_bound] at hf
  rcases alg_closed_elem_algebraic_or_transcendental K f with ⟨a, rfl⟩ | k
  · by_contra e
    have := hf P
    rw [P.2.2 a fun k => e (by simp [k]), ← exp_zero, exp_le_exp] at this
    simp at this
  · obtain ⟨Q, hQ⟩ := (h.transcendental_substitution k).inv_2.exists_place_over_prime 0
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2
      ((map_ne_zero Q.1).2 fun e : f = 0 => k (e ▸ isAlgebraic_zero)))] at hQ
    refine (hQ.not_ge ((hf Q).trans ?_)).elim
    rw [← exp_zero, exp_le_exp]
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q

theorem hensel_derivative_val_one_factorization (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (D : derivation_structure_standard_etale_charts K F) (P : place_type_measure_minkowski_constructions K F) [FiniteDimensional K (bounded_element_submodule (D - scaled_base_point P))] :
    FiniteDimensional K (bounded_element_submodule D) ∧ bounded_dimension D ≤ bounded_dimension (D - scaled_base_point P) + 1 := by
  obtain ⟨l, -, hl⟩ := h.lead D P
  let e : LinearMap.ker l →ₗ[K] bounded_element_submodule (D - scaled_base_point P) :=
    ((bounded_element_submodule D).subtype ∘ₗ (LinearMap.ker l).subtype).codRestrict _ fun f => (hl _).1 f.2
  have i_e_anticommutation : Function.Injective e := fun f g k =>
    Subtype.ext (Subtype.ext (congrArg (fun x : bounded_element_submodule (D - scaled_base_point P) => (x : F)) k))
  have := Module.Finite.of_injective e i_e_anticommutation
  have := Module.Finite.equiv l.quotKerEquivRange.symm
  have : FiniteDimensional K (bounded_element_submodule D) := Module.Finite.of_submodule_quotient (LinearMap.ker l)
  refine ⟨this, ?_⟩
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_le_finrank_of_injective i_e_anticommutation
  have h3 := (LinearMap.range l).finrank_le
  rw [finrank_self] at h3
  unfold bounded_dimension
  omega

theorem step_family (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {E : derivation_structure_standard_etale_charts K F} (hE : 0 ≤ E) : ∀ D : derivation_structure_standard_etale_charts K F, FiniteDimensional K (bounded_element_submodule (D - E)) →
    FiniteDimensional K (bounded_element_submodule D) ∧ (bounded_dimension D : ℤ) ≤ bounded_dimension (D - E) + E.degree := by
  refine ite_one_zero (p := fun E : derivation_structure_standard_etale_charts K F => ∀ D : derivation_structure_standard_etale_charts K F, FiniteDimensional K (bounded_element_submodule (D - E)) →
    FiniteDimensional K (bounded_element_submodule D) ∧ (bounded_dimension D : ℤ) ≤ bounded_dimension (D - E) + E.degree)
    (fun D k => ⟨by rwa [sub_zero] at k, by simp⟩) (fun E P _ ih D k => ?_) hE
  rw [← sub_sub] at k ⊢
  obtain ⟨a, b⟩ := hensel_derivative_val_one_factorization h (D - E) P
  obtain ⟨c, d⟩ := ih D a
  refine ⟨c, ?_⟩
  rw [map_add, Finsupp.degree_single]
  simp only [scaled_base_point] at b
  omega

theorem indep_pair_indep (h : Transcendental K t) {n : ℕ} {b : Fin n → F} (hb : LinearIndependent K⟮t⟯ b)
    (r : ℕ) : LinearIndependent K fun q : Fin r × Fin n => t ^ q.1.1 * b q.2 := by
  have l1 : LinearIndependent K fun k : ℕ => AdjoinSimple.gen K t ^ k :=
    .of_comp K⟮t⟯.val.toLinearMap (by
      have := (basisMonomials K).linearIndependent.map' (aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      rw [show ⇑(aeval t).toLinearMap ∘ ⇑(basisMonomials K) = fun k => t ^ k from
        funext fun k => by simp [aeval_monomial]] at this
      exact this)
  exact linearIndependent_smul (l1.comp _ (Fin.val_injective (n := r))) hb

theorem plus_two_bounded_by_l {ι : Type} [Fintype ι] {s : ι → F} (h : LinearIndependent K s) {D : derivation_structure_standard_etale_charts K F}
    [FiniteDimensional K (bounded_element_submodule D)] (m : ∀ i, s i ∈ bounded_element_submodule D) : Fintype.card ι ≤ bounded_dimension D :=
  (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : bounded_element_submodule D)) (bounded_element_submodule D).subtype
    h).fintype_card_le_finrank

theorem transcendental_extension_transcendental_valuation_approximation_2.exists_divisor_for_nonzero_element (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {f : F} (hf : f ≠ 0) : ∃ D : derivation_structure_standard_etale_charts K F, valuation_exponential_bound_transcendental_valuation_approximation_2 f D := by
  have k : (Function.support fun v : place_type_measure_minkowski_constructions K F => -log (v.1 f)).Finite := by
    rcases alg_closed_elem_algebraic_or_transcendental K f with ⟨a, rfl⟩ | k
    · refine Set.finite_empty.subset fun v boolean_component_weight => boolean_component_weight ?_
      simp [v.2.2 a fun e => hf (by simp [e])]
    · refine ((coprime_zero_set_finite (h.transcendental_substitution k)).union (coprime_zero_set_finite (h.transcendental_substitution k).inv_2)).subset fun v boolean_component_weight => ?_
      have : v.1 f ≠ 1 := fun e => boolean_component_weight (by simp [e])
      refine this.lt_or_gt.imp id fun e => ?_
      show v.1 f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ e
  refine ⟨Finsupp.ofSupportFinite _ k, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, neg_neg, exp_log ((map_ne_zero v.1).2 hf)]

theorem height_valuation_identity.nonneg_s {H : derivation_structure_standard_etale_charts K F} (hH : height_valuation_identity t H) : 0 ≤ H := fun v =>
  exp_le_exp.1 ((le_max_left _ _).trans (hH v).ge)

theorem transcendental_extension_transcendental_valuation_approximation_2.finite_dimensional_extension_adjoin_eval_coefficients (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (D : derivation_structure_standard_etale_charts K F) : FiniteDimensional K (bounded_element_submodule D) := by
  obtain ⟨P, -⟩ := h.exists_place_over_prime 0
  refine (step_family h (E := (D + scaled_base_point P) ⊔ 0) le_sup_right D ?_).1
  have : bounded_element_submodule (D - (D + scaled_base_point P) ⊔ 0) ≤ ⊥ := valuation_of_unit_is_bot h P ▸ valuation_set_monotone_valuation_derivation_degree (by
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact le_sup_left)
  rw [le_bot_iff.1 this]
  infer_instance

theorem transcendental_extension_transcendental_valuation_approximation_2.v_bound_sub_effective_divisor (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (D : derivation_structure_standard_etale_charts K F) {E : derivation_structure_standard_etale_charts K F} (hE : 0 ≤ E) :
    (bounded_dimension D : ℤ) ≤ bounded_dimension (D - E) + E.degree := (step_family h hE D (h.finite_dimensional_extension_adjoin_eval_coefficients _)).2

theorem transcendental_extension_transcendental_valuation_approximation_2.degree_change_by_polynomial (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (D : derivation_structure_standard_etale_charts K F) (P : place_type_measure_minkowski_constructions K F) :
    bounded_dimension (D - scaled_base_point P) ≤ bounded_dimension D ∧ bounded_dimension D ≤ bounded_dimension (D - scaled_base_point P) + 1 := by
  have := h.finite_dimensional_extension_adjoin_eval_coefficients D
  have := h.finite_dimensional_extension_adjoin_eval_coefficients (D - scaled_base_point P)
  exact ⟨Submodule.finrank_mono (valuation_set_monotone_valuation_derivation_degree (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))),
    (hensel_derivative_val_one_factorization h D P).2⟩

theorem transcendental_extension_transcendental_valuation_approximation_2.transcendental_negative_degree (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {H : derivation_structure_standard_etale_charts K F} (hH : height_valuation_identity t H) :
    H.degree = finrank K⟮t⟯ F := by
  classical
  have := h.fin
  refine le_antisymm ?_ ?_
  · rw [← adjoin_eq_finrank_of_mutual_membership (inv_mem (mem_adjoin_simple_self K t))
      (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))]
    refine degree_bound_by_finrank h.inv_2 hH.nonneg_s fun P hP => ?_
    rcases max_choice 1 (P.1 t) with e | e
    · exact (Finsupp.mem_support_iff.1 hP (exp_eq_one.1 ((hH P).trans e))).elim
    · rw [map_inv₀, exp_neg, hH P, e]
  let b := finBasis K⟮t⟯ F
  choose D hD using fun i => h.exists_divisor_for_nonzero_element (b.ne_zero i)
  obtain ⟨C, C0, hC⟩ : ∃ C : derivation_structure_standard_etale_charts K F, 0 ≤ C ∧ ∀ i, b i ∈ bounded_element_submodule C :=
    ⟨∑ i, -D i ⊔ 0, Finset.sum_nonneg fun _ _ => le_sup_right, fun i => valuation_set_monotone_valuation_derivation_degree
      (le_sup_left.trans (Finset.single_le_sum (f := fun i => -D i ⊔ 0)
        (fun _ _ => le_sup_right) (Finset.mem_univ i))) (mem_bounded_iff_valuation_bound.2 fun v => (hD i v).le)⟩
  obtain ⟨P, -⟩ := h.exists_place_over_prime 0
  have key : ∀ r : ℕ, ((r + 1) * finrank K⟮t⟯ F : ℤ) ≤ r * H.degree + C.degree + 1 := fun r => by
    have := h.finite_dimensional_extension_adjoin_eval_coefficients (r • H + C)
    have H1_pi_plus_terms_le_exp_T := plus_two_bounded_by_l (indep_pair_indep h.tr b.linearIndependent (r + 1)) (D := r • H + C) fun q =>
      valuation_set_mul_closed_valuation_derivation_degree (mem_bounded_iff_valuation_bound.2 fun v => by
        rw [map_pow, Finsupp.smul_apply, exp_nsmul, hH v]
        exact (pow_le_pow_left' (le_max_right _ _) _).trans
          (pow_le_pow_right' (le_max_left _ _) (Nat.lt_succ_iff.1 q.1.2))) (hC _)
    have cp_log_q_times_H1_pi_le_q_times := h.v_bound_sub_effective_divisor (r • H + C) (E := r • H + C + scaled_base_point P)
      (add_nonneg (add_nonneg (nsmul_nonneg hH.nonneg_s r) C0) (Finsupp.single_nonneg.2 zero_le_one))
    rw [sub_add_cancel_left, bounded_dimension.eq_1 (-_), valuation_of_unit_is_bot h P] at cp_log_q_times_H1_pi_le_q_times
    simp only [Fintype.card_prod, Fintype.card_fin] at H1_pi_plus_terms_le_exp_T
    simp only [finrank_bot, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul] at cp_log_q_times_H1_pi_le_q_times
    zify at H1_pi_plus_terms_le_exp_T
    omega
  by_contra! e
  have ceiling_quotient_formula := key (C.degree + 1).toNat
  have degree_formula_local_embedding_approximation := finsupp_nonneg_degree_nonneg C0
  have unit_shift_lemma := finsupp_nonneg_degree_nonneg hH.nonneg_s
  rw [Int.toNat_of_nonneg (by omega)] at ceiling_quotient_formula
  have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 e) (by omega : 0 ≤ C.degree + 1 + 1)
  linarith

theorem transcendental_extension_transcendental_valuation_approximation_2.associated_divisor_has_degree_zero (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {f : F} {D : derivation_structure_standard_etale_charts K F} (hD : valuation_exponential_bound_transcendental_valuation_approximation_2 f D) : D.degree = 0 := by
  rcases alg_closed_elem_algebraic_or_transcendental K f with ⟨a, rfl⟩ | k
  · rw [show D = 0 from Finsupp.ext fun v => by
      simpa [v.2.2 a fun e => approx_nonzero h hD (by simp [e])] using (hD v).symm, map_zero]
  have h1 := (h.transcendental_substitution k).transcendental_negative_degree (approx_neg_D_join_zero hD)
  have h2 := (h.transcendental_substitution k).inv_2.transcendental_negative_degree (approx_neg_D_join_zero (approx_inv_neg_D hD))
  rw [adjoin_eq_finrank_of_mutual_membership (inv_mem (mem_adjoin_simple_self K f))
    (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)), ← h1] at h2
  rw [show D = - -D ⊔ 0 - -D ⊔ 0 from Finsupp.ext fun v => by simp, map_sub, h2, sub_self]

theorem transcendental_extension_transcendental_valuation_approximation_2.negative_degree_divisor_is_bot (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {D : derivation_structure_standard_etale_charts K F} (hD : D.degree < 0) : bounded_element_submodule D = ⊥ := by
  refine eq_bot_iff.2 fun f hf => by_contra fun e => ?_
  obtain ⟨E, hE⟩ := h.exists_divisor_for_nonzero_element (f := f) e
  have := finsupp_nonneg_degree_nonneg (D := D + E) fun v => by
    have := mem_bounded_iff_valuation_bound.1 hf v
    rw [hE v, exp_le_exp] at this
    simp
    omega
  rw [map_add, h.associated_divisor_has_degree_zero hE] at this
  omega

theorem transcendental_extension_transcendental_valuation_approximation_2.v_bound_le_degree_plus_one (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {D : derivation_structure_standard_etale_charts K F} (hD : -1 ≤ D.degree) : (bounded_dimension D : ℤ) ≤ D.degree + 1 := by
  obtain ⟨P, -⟩ := h.exists_place_over_prime 0
  have := h.v_bound_sub_effective_divisor D (E := Finsupp.single P (D.degree + 1))
    (Finsupp.single_nonneg.2 (by omega))
  rw [bounded_dimension.eq_1 (D - _), h.negative_degree_divisor_is_bot (by simp)] at this
  simpa using this

theorem module_shift_by_divisor_map_mul_left {f : F} (hf : f ≠ 0) {D : derivation_structure_standard_etale_charts K F} (hD : valuation_exponential_bound_transcendental_valuation_approximation_2 f D) (E : derivation_structure_standard_etale_charts K F) :
    bounded_element_submodule (E - D) = (bounded_element_submodule E).map (LinearMap.mulLeft K f) := by
  ext g
  refine ⟨fun h => ⟨f⁻¹ * g, ?_, mul_inv_cancel_left₀ hf g⟩, ?_⟩
  · simpa using valuation_set_mul_closed_valuation_derivation_degree (mem_bounded_iff_valuation_bound.2 fun v => (approx_inv_neg_D hD v).le : f⁻¹ ∈ bounded_element_submodule (- -D)) h
  · rintro ⟨g, h, rfl⟩
    rw [sub_eq_neg_add]
    exact valuation_set_mul_closed_valuation_derivation_degree (mem_bounded_iff_valuation_bound.2 fun v => (hD v).le) h

theorem nonneg_finsupp_decomposition {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := by
  obtain ⟨M, y, rfl⟩ : ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1 :=
    ite_one_zero (p := fun D : X →₀ ℤ => ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1)
      ⟨0, Fin.elim0, rfl⟩ (fun E P _ ⟨M, y, e⟩ =>
        ⟨M + 1, Fin.cons P y, by simp [Fin.sum_univ_succ, e, add_comm]⟩) hD
  obtain rfl : M = N := by simpa using hN
  exact ⟨y, rfl⟩

theorem transcendental_sub_algebra_map (h : transcendental_extension_transcendental_valuation_approximation_2 K t) (a : K) : transcendental_extension_transcendental_valuation_approximation_2 K (t - algebraMap K F a) :=
  h.transcendental_substitution fun e => h.tr (by simpa using e.add (isAlgebraic_algebraMap a))

theorem transcendental_extension_transcendental_valuation_approximation_2.polys_eval_finite_preimage (h : transcendental_extension_transcendental_valuation_approximation_2 K t) {S : Set K} (hS : S.Finite) :
    {P : place_type_measure_minkowski_constructions K F | P.ev t ∈ S}.Finite := by
  refine ((coprime_zero_set_finite h.inv_2).union (hS.biUnion fun a _ => coprime_zero_set_finite (transcendental_sub_algebra_map h a))).subset
    fun P hP => ?_
  rcases lt_or_ge 1 (P.1 t) with e | e
  · refine Or.inl (?_ : P.1 t⁻¹ < 1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ e
  · exact Or.inr (Set.mem_biUnion hP (h.ring_hom_to_spec_construction P e))

end valuation_derivation_degree.V.transcendental_valuation_approximation

end
