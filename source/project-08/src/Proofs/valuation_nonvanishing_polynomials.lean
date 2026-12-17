module
public import Proofs.derivation_matrix_heights
import Proofs.bidegree_bound_poly

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data bidegree_bound_height

private theorem aeval_total_degree_bound_heights_valuations_kahler {R σ τ S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hf i)

private theorem mv_poly_linear_independent_decomposition_heights_valuations_kahler {F K σ : Type} [Field F] [Field K] [Algebra F K]
    (p : MvPolynomial σ K) :
    ∃ (r : ℕ) (e : Fin r → K) (C : Fin r → MvPolynomial σ F), LinearIndependent F e ∧
      p = ∑ k, MvPolynomial.C (e k) * MvPolynomial.map (algebraMap F K) (C k) ∧
      ∀ k, (C k).totalDegree ≤ p.totalDegree := by
  classical
  set V : Submodule F K := Submodule.span F (↑(p.support.image fun m => p.coeff m) : Set K) with hV
  have hmem : ∀ m, p.coeff m ∈ V := by
    intro m
    by_cases hm : m ∈ p.support
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact V.zero_mem
  have : FiniteDimensional F V := FiniteDimensional.span_finset F _
  let b := Module.finBasis F V
  let c : (σ →₀ ℕ) → V := fun m => ⟨p.coeff m, hmem m⟩
  let C : Fin (finrank F V) → MvPolynomial σ F := fun k =>
    ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (c m) k)
  have hC : ∀ k m, (C k).coeff m = if m ∈ p.support then b.repr (c m) k else 0 := by
    intro k m
    simp only [C, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨finrank F V, fun k => (b k : K), C, ?_, ?_, fun k => ?_⟩
  · exact b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  · ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hC]
    by_cases hm : m ∈ p.support
    · simp only [hm, ite_true]
      have h := congrArg Subtype.val (b.sum_repr (c m))
      rw [Submodule.coe_sum] at h
      have h' : ∑ i, ((b.repr (c m) i • b i : V) : K) = p.coeff m := h
      rw [← h']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def, mul_comm]
    · simp [hm, MvPolynomial.notMem_support_iff.mp hm]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)

section Choice
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valuation_aeval_preservation_heights_valuations_kahler (hV : ultrafilter_limit_field_axioms) {ψ : Type} (Ψ : ψ → K) (O : upper_range_set F K)
    (hO : ∀ f, Ψ f ∈ O.1)
    (q : MvPolynomial ψ F) :
    valuation_apply_x O (MvPolynomial.aeval Ψ q) = MvPolynomial.eval (fun f => valuation_apply_x O (Ψ f)) q := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hmem : ∀ q : MvPolynomial ψ F, MvPolynomial.aeval Ψ q ∈ O.1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simpa [MvPolynomial.aeval_C] using O.2.1 c
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p i hp => simpa using mul_mem hp (hO i)
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b : K, a ∈ O.1 → b ∈ O.1 → valuation_apply_x O (a + b) = valuation_apply_x O a + valuation_apply_x O b := by
    intro a b ha hb
    have h1 : φ ⟨a + b, add_mem ha hb⟩ = valuation_apply_x O (a + b) := hφ _
    have h2 : φ ⟨a, ha⟩ = valuation_apply_x O a := hφ _
    have h3 : φ ⟨b, hb⟩ = valuation_apply_x O b := hφ _
    rw [← h1, ← h2, ← h3, ← map_add]
    rfl
  have hmul : ∀ a b : K, a ∈ O.1 → b ∈ O.1 → valuation_apply_x O (a * b) = valuation_apply_x O a * valuation_apply_x O b := by
    intro a b ha hb
    have h1 : φ ⟨a * b, mul_mem ha hb⟩ = valuation_apply_x O (a * b) := hφ _
    have h2 : φ ⟨a, ha⟩ = valuation_apply_x O a := hφ _
    have h3 : φ ⟨b, hb⟩ = valuation_apply_x O b := hφ _
    rw [← h1, ← h2, ← h3, ← map_mul]
    rfl
  induction q using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hc c
  | add p q hp hq => rw [map_add, bound_add_diophantine_approximation_bounds_7 _ _ (hmem p) (hmem q), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, hmul _ _ (hmem p) (hO i), hp]; simp

omit [NumberField F] in
private theorem simultaneous_nonvanishing_step {D : Derivation F K K} {A M : Type} [DecidableEq A] [DecidableEq M]
    (P : derivation_extension_data D (A ⊕ M)) {ψ : Type} (Ψ : ψ → K) (t : K) (T : Set (upper_range_set F K)) (kernel_nonzero : T.Nonempty)
        (character_span_and_polynomial_separation N : ℕ)
    (step : ∀ (q : MvPolynomial ψ F) (p : F[X]), q.totalDegree ≤ character_span_and_polynomial_separation → MvPolynomial.aeval Ψ q ≠ 0 →
        p ≠ 0 →
      p.natDegree ≤ N → ∃ O ∈ T, MvPolynomial.eval (fun f => valuation_apply_x O (Ψ f)) q ≠ 0 ∧ p.eval
          (valuation_apply_x O t) ≠ 0) :
    ∀ (n : ℕ) (e : Fin n → M) (Q : MvPolynomial (Fin n × ψ) F) (R : MvPolynomial (Fin n) F),
      Q.totalDegree ≤ character_span_and_polynomial_separation → R.totalDegree ≤ N →
      MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2)) Q ≠ 0 → R ≠ 0 →
      ∃ x : Fin n → upper_range_set F K, (∀ i, x i ∈ T) ∧
        MvPolynomial.eval (fun v => valuation_apply_x (x v.1) (Ψ v.2)) Q ≠ 0 ∧
        MvPolynomial.eval (fun i => valuation_apply_x (x i) t) R ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro e Q R _ _ hQ hR
    obtain ⟨O, hO⟩ := kernel_nonzero
    refine ⟨fun _ => O, fun _ => hO, ?_, ?_⟩
    · rw [MvPolynomial.eq_C_of_isEmpty Q] at hQ ⊢
      rw [MvPolynomial.eval_C]
      intro h0
      exact hQ (by rw [MvPolynomial.aeval_C, h0, map_zero])
    · rw [MvPolynomial.eq_C_of_isEmpty R] at hR ⊢
      rw [MvPolynomial.eval_C]
      intro h0
      exact hR (by rw [h0, map_zero])
  | succ n ih =>
    intro e Q R hq_exists h_has_fderiv hQ hR
    classical
    let sub : Fin (n + 1) × ψ → MvPolynomial (Fin n × ψ) K := fun v =>
      Fin.cases (MvPolynomial.C (Ψ v.2)) (fun a => MvPolynomial.X (a, v.2)) v.1
    have hsub : ∀ v, (sub v).totalDegree ≤ 1 := by
      rintro ⟨i, f⟩
      cases i using Fin.cases with
      | zero => simp [sub]
      | succ a => simp [sub, MvPolynomial.totalDegree_X]
    obtain ⟨r, matrix_dim, C, h_remainder_8, hsum, h_finrank_bound_2⟩ := mv_poly_linear_independent_decomposition_heights_valuations_kahler (F := F) (MvPolynomial.aeval sub Q)
    have total_degree_bound_4 : (MvPolynomial.aeval sub Q).totalDegree ≤ character_span_and_polynomial_separation :=
        (aeval_total_degree_bound_heights_valuations_kahler sub hsub Q).trans hq_exists
    let laurent_eval_linear_map : MvPolynomial (Fin n × ψ) K →+* P.L :=
      MvPolynomial.eval₂Hom (P.x (.inr (e 0))).toRingHom fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)
    have hL : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
        laurent_eval_linear_map (MvPolynomial.aeval sub Q') = MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2))
                                Q' := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C c => simp [laurent_eval_linear_map]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        congr 1
        obtain ⟨i, f⟩ := v
        cases i using Fin.cases with
        | zero => simp [laurent_eval_linear_map, sub]
        | succ a => simp [laurent_eval_linear_map, sub]
    have h_local_bound_3 : ∀ C' : MvPolynomial (Fin n × ψ) F, laurent_eval_linear_map (MvPolynomial.map (algebraMap F K) C') =
        MvPolynomial.aeval (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) C' := by
      intro C'
      induction C' using MvPolynomial.induction_on with
      | C c => simp [laurent_eval_linear_map]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
        congr 1
        simp [laurent_eval_linear_map]
    have log_sum_eq : MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2)) Q =
        ∑ k, P.x (.inr (e 0)) (matrix_dim k) * MvPolynomial.aeval
            (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) (C k) := by
      rw [← hL, hsum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, h_local_bound_3]
      simp [laurent_eval_linear_map]
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (log_sum_eq ▸ hQ)
    have hk₀' : MvPolynomial.aeval (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) (C k₀) ≠ 0 :=
      right_ne_zero_of_mul hk₀
    have hR' : MvPolynomial.finSuccEquiv F n R ≠ 0 := by
      rw [Ne, EmbeddingLike.map_eq_zero_iff]
      exact hR
    obtain ⟨j, hj⟩ : ∃ j, (MvPolynomial.finSuccEquiv F n R).coeff j ≠ 0 := by
      by_contra h
      push Not at h
      exact hR' (Polynomial.ext h)
    have h_j_def : ((MvPolynomial.finSuccEquiv F n R).coeff j).totalDegree ≤ N :=
      le_trans (Nat.le_add_right _ _)
          ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le R j hj).trans h_has_fderiv)
    obtain ⟨x', h_x'_mem, hxQ, hxR⟩ := ih (fun a => e a.succ) (C k₀) _ ((h_finrank_bound_2 k₀).trans total_degree_bound_4) h_j_def hk₀' hj
    let exponential_weight_set : Fin n × ψ → F := fun v => valuation_apply_x (x' v.1) (Ψ v.2)
    let h_mv_poly_def : Fin (n + 1) × ψ → MvPolynomial ψ F := fun v =>
      Fin.cases (MvPolynomial.X v.2) (fun a => MvPolynomial.C (valuation_apply_x (x' a) (Ψ v.2))) v.1
    have h_sub_result : ∀ v, (h_mv_poly_def v).totalDegree ≤ 1 := by
      rintro ⟨i, f⟩
      cases i using Fin.cases with
      | zero => simp [h_mv_poly_def, MvPolynomial.totalDegree_X]
      | succ a => simp [h_mv_poly_def]
    let eval_univariate_at_point : MvPolynomial (Fin n × ψ) K →+* K := MvPolynomial.eval fun v => algebraMap F K (exponential_weight_set v)
    have hK : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
        MvPolynomial.aeval Ψ (MvPolynomial.aeval h_mv_poly_def Q') = eval_univariate_at_point (MvPolynomial.aeval sub Q') := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C c => simp [eval_univariate_at_point]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        obtain ⟨i, f⟩ := v
        cases i using Fin.cases with
        | zero => simp [eval_univariate_at_point, sub, h_mv_poly_def]
        | succ a => simp [eval_univariate_at_point, sub, h_mv_poly_def, exponential_weight_set]
    have hKC : ∀ C' : MvPolynomial (Fin n × ψ) F, eval_univariate_at_point (MvPolynomial.map (algebraMap F K) C') =
        algebraMap F K (MvPolynomial.eval exponential_weight_set C') := by
      intro C'
      induction C' using MvPolynomial.induction_on with
      | C c => simp [eval_univariate_at_point]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X]
        congr 1
        simp [eval_univariate_at_point]
    set q : MvPolynomial ψ F := MvPolynomial.aeval h_mv_poly_def Q with hq
    have h_q_ne_zero_2 : MvPolynomial.aeval Ψ q ≠ 0 := by
      rw [hq, hK, hsum, map_sum]
      intro h0
      have h1 : ∑ k, MvPolynomial.eval exponential_weight_set (C k) • matrix_dim k = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hKC, Algebra.smul_def, mul_comm]
        simp [eval_univariate_at_point]
      exact hxQ (Fintype.linearIndependent_iff.mp h_remainder_8 _ h1 k₀)
    have h_fourth_component : q.totalDegree ≤ character_span_and_polynomial_separation := (aeval_total_degree_bound_heights_valuations_kahler h_mv_poly_def h_sub_result Q).trans hq_exists
    set p : F[X] := Polynomial.map (MvPolynomial.eval fun i => valuation_apply_x (x' i) t)
        (MvPolynomial.finSuccEquiv F n R) with hp
    have hpne : p ≠ 0 := by
      intro h0
      apply hxR
      have := congrArg (fun p : F[X] => p.coeff j) h0
      simpa [hp, Polynomial.coeff_map] using this
    have hpd : p.natDegree ≤ N := by
      refine (Polynomial.natDegree_map_le).trans ?_
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree R 0).trans h_has_fderiv
    obtain ⟨O, product_in_graded_ideal, rationals_in_subring, h_open_bound⟩ := step q p h_fourth_component h_q_ne_zero_2 hpne hpd
    refine ⟨Fin.cons O x', fun i => ?_, ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using product_in_graded_ideal
      | succ a => simpa using h_x'_mem a
    · have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
          MvPolynomial.eval
              (fun v => valuation_apply_x ((Fin.cons O x' : Fin (n + 1) → upper_range_set F K) v.1) (Ψ v.2)) Q' =
          MvPolynomial.eval (fun f => valuation_apply_x O (Ψ f)) (MvPolynomial.aeval h_mv_poly_def Q') := by
        intro Q'
        induction Q' using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p₁ v h₁ =>
          rw [map_mul, map_mul, map_mul, h₁]
          congr 1
          obtain ⟨i, f⟩ := v
          cases i using Fin.cases with
          | zero => simp [h_mv_poly_def]
          | succ a => simp [h_mv_poly_def]
      have := homogeneous_form_eval_diophantine_approximation_main_2 Q
      rw [this]
      exact rationals_in_subring
    · have : (fun i => valuation_apply_x ((Fin.cons O x' : Fin (n + 1) → upper_range_set F K) i) t) =
          (Fin.cons (valuation_apply_x O t) (fun i => valuation_apply_x (x' i) t) : Fin (n + 1) → F) := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ a => simp
      rw [this, MvPolynomial.eval_eq_eval_mv_eval']
      exact h_open_bound

end Choice

section Choice
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem encard_union_le_sum {α β : Type} (s : Finset β) (S : β → Set α) (m : ℕ∞)
    (h : ∀ c ∈ s, (S c).encard ≤ m) : (⋃ c ∈ s, S c).encard ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    push_cast
    rw [add_mul, one_mul, add_comm]
    exact add_le_add (ih fun c hc => h c (Finset.mem_insert_of_mem hc))
        (h a (Finset.mem_insert_self a s))

open IntermediateField in
private theorem bounded_point_existence (hV : ultrafilter_limit_field_axioms) {G : ℕ → ℕ} (hR : main_theorem_statement_heights_valuations_kahler G) {P₀ : F[X][X]} {t y : K}
    {g : ℕ}
    (infimum_related_value : entropy_axioms_full P₀ t y) (total_coeff_degree : bounded_bivariate_polynomial P₀ g) {ψ : Type} [Fintype ψ] (Ψ : ψ → K)
    (hΨ : ∀ f, ∃ H, homogeneous_eval_membership_relation F t y g H (Ψ f)) (T : Set (upper_range_set F K)) (hT : ∀ O ∈ T, ∀ f, Ψ f ∈ O.1)
        (character_span_and_polynomial_separation N : ℕ)
    (h_continuous_2 : ((G ((Fintype.card ψ + 1) * (character_span_and_polynomial_separation + 1) * (g + 1)) + N * (2 * g) : ℕ) : ℕ∞) < T.encard)
    (q : MvPolynomial ψ F) (p : F[X]) (hq : q.totalDegree ≤ character_span_and_polynomial_separation) (ha : MvPolynomial.aeval Ψ q ≠ 0)
    (hp : p ≠ 0) (h_prime_contains : p.natDegree ≤ N) :
    ∃ O ∈ T, MvPolynomial.eval (fun f => valuation_apply_x O (Ψ f)) q ≠ 0 ∧ p.eval (valuation_apply_x O t) ≠ 0 := by
  classical
  set n := (Fintype.card ψ + 1) * (character_span_and_polynomial_separation + 1) * (g + 1) with hn
  obtain ⟨D, hD⟩ := transcendental_derivation_exists infimum_related_value
  obtain ⟨H', h_apply_9, hrep⟩ := aeval_heights_valuations_kahler Ψ hΨ q hq (bounded_level_bound P₀)
  have hgn : g ≤ n := by
    rw [hn]
    calc g ≤ g + 1 := Nat.le_succ g
      _ = 1 * 1 * (g + 1) := by ring
      _ ≤ (Fintype.card ψ + 1) * (character_span_and_polynomial_separation + 1) * (g + 1) := by gcongr <;> omega
  have h_bounded_poly : bounded_bivariate_polynomial P₀ n := ⟨total_coeff_degree.1.trans hgn, fun i => (total_coeff_degree.2 i).trans hgn⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials := ((hR F K P₀ t y D n H' infimum_related_value hD h_bounded_poly h_apply_9).2 _ _ hrep hrep).2.1 ha
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (infimum_related_value.natDegree_eq ▸ infimum_related_value.natDegree_pos)
  have hrank : finrank F⟮t⟯ K ≤ g := infimum_related_value.natDegree_eq ▸ total_coeff_degree.1
  have bounded_integral_power_and_root : {O : upper_range_set F K | p.eval (valuation_apply_x O t) = 0}.encard ≤ ((N * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : {O : upper_range_set F K | p.eval (valuation_apply_x O t) = 0} ⊆
        ⋃ c ∈ p.roots.toFinset, {O : upper_range_set F K | valuation_apply_x O t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Multiset.mem_toFinset, exists_prop]
      exact ⟨_, (Polynomial.mem_roots hp).mpr hO, rfl⟩
    have h_det_norm_lower_bound := encard_union_le_sum p.roots.toFinset (fun c => {O : upper_range_set F K | valuation_apply_x O t = c})
      ((2 * g : ℕ) : ℕ∞) fun c _ =>
        ((hV F K).2 t infimum_related_value.transcendental hfin c).trans
          (by exact_mod_cast Nat.mul_le_mul_left 2 hrank)
    have hcard : p.roots.toFinset.card ≤ N :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans h_prime_contains)
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := h_det_norm_lower_bound
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (2 * g) hcard
  have key : ∀ S₁ S₂ : Set (upper_range_set F K), S₁.encard ≤ (G n : ℕ∞) → S₂.encard ≤
      ((N * (2 * g) : ℕ) : ℕ∞) →
      (∀ O ∈ T, O ∈ S₁ ∨ O ∈ S₂) → False := by
    intro S₁ S₂ h₁ h₂ hcov
    have hle : T.encard ≤ ((G n + N * (2 * g) : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard fun O hO => hcov O hO).trans ((Set.encard_union_le _ _).trans ?_)
      push_cast
      exact add_le_add h₁ (by exact_mod_cast h₂)
    exact absurd (h_continuous_2.trans_le hle) (lt_irrefl _)
  by_contra hcon
  push Not at hcon
  refine key _ _ house_zero_eq_zero_house_function_and_theta_polynomials bounded_integral_power_and_root fun O hO => ?_
  by_cases h0 : MvPolynomial.eval (fun f => valuation_apply_x O (Ψ f)) q = 0
  · left
    left
    rw [valuation_aeval_preservation_heights_valuations_kahler hV Ψ O (hT O hO) q]
    exact h0
  · exact Or.inr (hcon O hO h0)

end Choice

theorem main_result_25 : main_theorem_part_two_heights_valuations_kahler := by
  intro hV hB G hG hR F K _ _ _ _ P₀ t y D g N H A M φ _ _ _ _ _ P Φ 𝒲 R T infimum_related_value total_coeff_degree hcard hrep hT
      h_5 r_nonneg
    h_sign_order_bounds h_continuous_2
  classical
  obtain ⟨hlt, -, -, hmono, h_growth_3, -⟩ := hB G hG
  let Ψ : Option φ → K := fun o => o.elim t Φ
  have hΨ : ∀ o, ∃ H, homogeneous_eval_membership_relation F t y (g + 1) H (Ψ o) := by
    rintro (_ | f)
    · obtain ⟨H₁, h₁⟩ := identity_height_bound (F := F) t y
      exact ⟨H₁, condition_monotone_in_parameters h₁ (by omega) le_rfl⟩
    · exact ⟨H, condition_monotone_in_parameters (hrep f) (by omega) le_rfl⟩
  have psi_in_orbit : ∀ O ∈ T, ∀ o, Ψ o ∈ O.1 := by
    rintro O hO (_ | f)
    · exact (hT O hO).1
    · exact (hT O hO).2 f
  have h_last_component_7 : bounded_bivariate_polynomial P₀ (g + 1) :=
      ⟨total_coeff_degree.1.trans (by omega), fun i => (total_coeff_degree.2 i).trans (by omega)⟩
  let eqv := Fintype.equivFin M
  let Q : MvPolynomial (Fin (Fintype.card M) × Option φ) F :=
    MvPolynomial.rename (fun v : M × φ => (eqv v.1, some v.2)) (∏ h ∈ 𝒲, h)
  let R' : MvPolynomial (Fin (Fintype.card M)) F := MvPolynomial.rename eqv R
  have hq_exists : Q.totalDegree ≤ g * g := by
    refine (MvPolynomial.totalDegree_rename_le _ _).trans
        ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ g fun h hh => (h_5 h hh).1).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h_has_fderiv : R'.totalDegree ≤ N := (MvPolynomial.totalDegree_rename_le _ _).trans h_sign_order_bounds
  have hQ : MvPolynomial.aeval (fun v => P.x (.inr (eqv.symm v.1)) (Ψ v.2)) Q ≠ 0 := by
    rw [MvPolynomial.aeval_rename, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun h hh => ?_
    have hf : ((fun v : Fin (Fintype.card M) × Option φ => P.x (.inr (eqv.symm v.1)) (Ψ v.2)) ∘
        fun v : M × φ => (eqv v.1, some v.2)) = fun p : M × φ => P.x (.inr p.1) (Φ p.2) := by
      funext v
      simp [Ψ]
    rw [hf]
    exact (h_5 h hh).2
  have hR' : R' ≠ 0 := fun h0 =>
    r_nonneg (MvPolynomial.rename_injective _ eqv.injective (by rw [map_zero]; exact h0))
  have kernel_nonzero : T.Nonempty := Set.encard_pos.mp (zero_le.trans_lt h_continuous_2)
  set b := g + N with hb
  have lift : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ b b hij le_rfl)
  have hg0 : g ≤ G^[1] b := lift (by simp [hb]) (Nat.zero_le 1)
  have valuation_bound_submodule_2 : N ≤ G^[1] b := lift (by simp [hb]) (Nat.zero_le 1)
  have h1 : 1 ≤ G^[1] b := by
    change 1 ≤ G b
    exact Nat.lt_of_le_of_lt (Nat.zero_le b) (hlt b)
  have hg1 : g + 1 ≤ G^[2] b := (h_growth_3 1 b g 1 hg0 h1).1
  have h2 : 1 + 1 ≤ G^[2] b := (h_growth_3 1 b 1 1 h1 h1).1
  have hφg : Fintype.card φ ≤ g := by omega
  have hgg : g * g + 1 ≤ G^[3] b := (h_growth_3 2 b (g * g) 1 (lift (h_growth_3 1 b g g hg0 hg0).2.1 le_rfl)
    (lift h1 (by norm_num))).1
  have hg2 : g + 1 + 1 ≤ G^[3] b := (h_growth_3 2 b (g + 1) 1 hg1 (lift h1 (by norm_num))).1
  have hc1 : Fintype.card (Option φ) + 1 ≤ G^[3] b := by
    rw [Fintype.card_option]
    exact le_trans (by omega) hg2
  have filtration_weight : (Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1) ≤ G^[5] b :=
    (h_growth_3 4 b _ _ (h_growth_3 3 b _ _ hc1 hgg).2.1 (lift hg2 (by norm_num))).2.1
  have h_gap_strict : G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) ≤ G^[6] b :=
    (h_growth_3 5 b _ _ filtration_weight filtration_weight).2.2.2.2.2
  have h_param_bound_5 : N * (2 * (g + 1)) ≤ G^[6] b := by
    have h2g : 2 * (g + 1) ≤ G^[3] b := by
      have := (h_growth_3 2 b (1 + 1) (g + 1) h2 hg1).2.1
      simpa [two_mul] using this
    exact lift (h_growth_3 3 b N _ (lift valuation_bound_submodule_2 (by norm_num)) h2g).2.1 (by norm_num)
  have hsum : G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) + N * (2 * (g + 1)) ≤
      G^[40] b :=
    lift (h_growth_3 6 b _ _ h_gap_strict h_param_bound_5).1 (by norm_num)
  have h_main_claim :
      ((G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) + N * (2 * (g + 1)) : ℕ) :
      ℕ∞) <
      T.encard := lt_of_le_of_lt (by exact_mod_cast hsum) h_continuous_2
  obtain ⟨x', h_prod_ne_zero, hxQ, hxR⟩ := simultaneous_nonvanishing_step P Ψ t T kernel_nonzero (g * g) N
    (fun q p hq ha hp h_prime_contains => bounded_point_existence hV hR infimum_related_value h_last_component_7 Ψ hΨ T psi_in_orbit (g * g) N h_main_claim q p hq ha hp
        h_prime_contains)
    (Fintype.card M) eqv.symm Q R' hq_exists h_has_fderiv hQ hR'
  refine ⟨fun i => x' (eqv i), fun i => h_prod_ne_zero _, fun h hh => ?_, ?_⟩
  · rw [MvPolynomial.eval_rename, map_prod] at hxQ
    exact Finset.prod_ne_zero_iff.mp hxQ h hh
  · rw [MvPolynomial.eval_rename] at hxR
    exact hxR

end valuation_height_bounds_4.heights_valuations_kahler
