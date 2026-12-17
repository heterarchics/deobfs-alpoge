module
public import Proofs.germ_derivations_valuation
public import Proofs.linear_poly_degree_bound
public import Proofs.nonvanishing_bounded_complexity
public import Proofs.integrality_degree_monotone_2
public import Proofs.polynomial_l1_norm_height
public import Proofs.height_exponential_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis poly_of_mv_poly_bounded_algebraic_height_bounds_5 mv_polynomial_l1_norm_polynomial_l1_norm_height)
open Fintype (card)

namespace iterates_imply
open height_exponential_and_tower_bounds

variable {K μ : Type} [Field K] [CharZero K]

def submodule_2 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def polynomial_X_pow_times_renamed {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem aeval_matches_integer_combination {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (polynomial_X_pow_times_renamed A i) = submodule_2 A y i := by
  simp [polynomial_X_pow_times_renamed, submodule_2, map_sum]

theorem integral_elements_in_adjoin_are_integral {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem dual_basis_of_independent [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (submodule_2 A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (submodule_2 A y j) fun i => submodule_2 A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (submodule_2 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (submodule_2 A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (submodule_2 A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (submodule_2 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (submodule_2 A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.monotone_bound_integral_basis.subalgebra_elem_is_integral (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [submodule_2]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have house_pow_le_pow_house : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (submodule_2 A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (house_pow_le_pow_house _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, h_product_bound_6, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (house_pow_le_pow_house _ hn)) hind
    obtain ⟨c, h_entropy_bound_5, hc⟩ := bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.nonvanishing_implies_integrality_shift bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.nonvanishing_point_exists_bounded_complexity_framework_3 ℚ K
      {i // i ≠ j} (submodule_2 A y j) (fun i => submodule_2 A y i) P D hP0 h_product_bound_6 hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have group_convolution_form : ∀ k, submodule_2 A' y k = submodule_2 A y (e k) - (c (e k) : K) * submodule_2 A y j := by
      intro k
      simp only [submodule_2, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast h_entropy_bound_5 _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have h_set_eq_singleton : Set.range (submodule_2 A' y) =
          Set.range fun i : {i // i ≠ j} => submodule_2 A y i - (c i : K) * submodule_2 A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (group_convolution_form k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [group_convolution_form]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (submodule_2 A' y))) (submodule_2 A y j) := by
        rw [h_set_eq_singleton]
        exact hc
      have cubic_diophantine_bound_for_helper_fn : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (submodule_2 A' y))) (submodule_2 A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : submodule_2 A y i = submodule_2 A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * submodule_2 A y j := by
            rw [group_convolution_form]
            simp
          rw [hi]
          refine (bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.monotone_bound_integral_basis.subalgebra_elem_is_integral
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.monotone_bound_integral_basis.subalgebra_elem_is_integral (natCast_mem _ _)
      exact bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.monotone_bound_integral_basis.integral_subalgebra_monotone
        (fun x hx => integral_elements_in_adjoin_are_integral cubic_diophantine_bound_for_helper_fn hx) (hint m)

theorem dependent_family_has_algebraic_element {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra pred_trace
  have h_alg_independent_2 := (hS.option_iff_transcendental (w j)).2 pred_trace
  have opaque_X_property_from_group_data : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((opaque_X_property_from_group_data i h).trans (opaque_X_property_from_group_data i' h').symm)
  have h_algebraic_indep : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert h_alg_independent_2.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [opaque_X_property_from_group_data i h]
  have := hmax _ h_algebraic_indep
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem monotone_in_L {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : field_extension_data X L y f) : field_extension_data X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.multivariate_polynomial_height_axioms_hold _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem map_total_degree_leq_original_frobenius_iterate_valuation {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem integer_linear_combination_approximation [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : MainHypothesis X b (polynomial_X_pow_times_renamed A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_finset_sum_le _ _) (le_trans ?_ hM)
    calc ∑ m, mv_polynomial_l1_norm_polynomial_l1_norm_height (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_monomial]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem approximation_of_linear_combination_integral_element_approximation_2 (hS : germ_transcendence_height) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, field_extension_data X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : field_extension_data X (L + threshold_power a 1) T (submodule_2 A y i) := by
  have d_pow_ineq : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← aeval_matches_integer_combination]
  exact (hS a X L s K μ T y hT hs h_a_le_l hX d_pow_ineq hy).1 _ (integer_linear_combination_approximation A hL hA hM i)

theorem dependent_combination_has_nonzero_polynomial_annihilation (hS : germ_transcendence_height) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, field_extension_data X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (not_indep_x : ¬ AlgebraicIndependent ℚ (submodule_2 A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + threshold_power a 1 + threshold_power a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (submodule_2 A y j) fun i => submodule_2 A y i) P = 0 := by
  classical
  obtain ⟨j, S, h_mem_filter_10, hind, halg⟩ := dependent_family_has_algebraic_element (submodule_2 A y) not_indep_x
  have hw : ∀ i, field_extension_data X (L + threshold_power a 1) T (submodule_2 A y i) := approximation_of_linear_combination_integral_element_approximation_2 hS T y A M hT hs h_a_le_l hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + threshold_power a 1) s K S T (fun i : S => submodule_2 A y i) hT hs
    (h_a_le_l.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (submodule_2 A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => h_mem_filter_10 (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((map_total_degree_leq_original_frobenius_iterate_valuation _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (submodule_2 A y j) fun i => submodule_2 A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (submodule_2 A y j) fun i => submodule_2 A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem option_equiv_eval_const {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem optionEquivLeft_map_compat_integral_element_approximation_2 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem optionElim_degree_sum_adds_k {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem optionEquivLeft_coefficient_bound {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : MainHypothesis X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, MainHypothesis X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have total_coeff_degree : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (optionElim_degree_sum_adds_k d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra kernel_nonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp kernel_nonzero
    have := total_coeff_degree k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := total_coeff_degree k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd

theorem integral_element_divisor_monic {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, pm_intertwining, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) pm_intertwining
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have bounded_integral_power_and_root : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, option_equiv_eval_const, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint bounded_integral_power_and_root)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← option_equiv_eval_const, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end iterates_imply

open iterates_imply height_exponential_and_tower_bounds in
theorem main_result_assembly_height_bound_roth_theorem_3 : iterates_imply := by
  intro h_left_kernel_7 hFH hS a X L s K μ _ _ _ T y b hT hs h_a_le_l hX hμ hy hb hint
  classical
  set L₀ := L + threshold_power a 2 with l_nonneg
  set D := size (L₀ + threshold_power a 1 + threshold_power a 1) with hD
  have a_le_l0 : a ≤ L₀ := le_trans h_a_le_l (Nat.le_add_right _ _)
  have hy₀ : ∀ m, field_extension_data X L₀ T (y m) := fun m => monotone_in_L hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := polynomial_exp_bound_height_exponential_and_tower_bounds hX hμ
  obtain ⟨r, A, hr, hA, hind, h_decomp_2⟩ := dual_basis_of_independent y D (fun ι _ A hι hA not_indep_x =>
    dependent_combination_has_nonzero_polynomial_annihilation hS T y ((D + 1) ^ card μ) hT hs a_le_l0 hX hμ hy₀ hM ι A hι hA not_indep_x)
  set z := submodule_2 A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.monotone_bound_integral_basis.integral_subalgebra_monotone (fun x hx => integral_elements_in_adjoin_are_integral h_decomp_2 hx) hint
  have hzs : ∀ i, field_extension_data X (L₀ + threshold_power a 1) T (z i) := fun i => approximation_of_linear_combination_integral_element_approximation_2 hS T y A _ hT hs a_le_l0 hX hμ hy₀ hA hM i
  have h_card_fin_le_pow : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨transcendence_degree_inequalities, transcendence_degree_bound, h_trans_deg, hPz⟩ := (hS a X (L₀ + threshold_power a 1) s K (Fin r) T z hT hs (a_le_l0.trans (Nat.le_add_right _ _))
    hX h_card_fin_le_pow hzs).2 b (monotone_in_L hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set degree_bound_instances := MvPolynomial.map (Int.castRingHom ℚ) transcendence_degree_inequalities with eq_witness_def
  have int_cast_map_injective : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have h_witness_ne_zero : degree_bound_instances ≠ 0 := fun h => transcendence_degree_bound (int_cast_map_injective _ (by rw [← eq_witness_def, h, map_zero]))
  have h_pow_bound_3 : aeval (fun o : Option (Fin r) => o.elim b z) degree_bound_instances = 0 := by
    rw [eq_witness_def, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, h_intro_param, h_int_structure, hW⟩ := integral_element_divisor_monic z b hind hbz degree_bound_instances h_pow_bound_3
  have implies_sum_bounds : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, h_int_structure.coeff_natDegree]
    simp
  have total_degree_bound_6 : degree_bound_instances.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans h_trans_deg.1
  have w_integral_x : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := h_intro_param
    have h_w_nonneg : W ≠ 0 := by rintro rfl; exact h_witness_ne_zero (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact h_witness_ne_zero (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain h_w_nonneg hV0
    rw [← hV] at this
    omega
  have h_log_x_ge_one : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_coeff_height : ∀ α, diophantine_approximation_height_bounds.ht (degree_bound_instances.coeff α) ≤ D * Real.log X := by
    intro α
    rw [eq_witness_def, MvPolynomial.coeff_map, eq_intCast]
    have hle : (transcendence_degree_inequalities.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ h_trans_deg.2
      by_cases hα : α ∈ transcendence_degree_inequalities.support
      · exact Finset.single_le_sum (f := fun β => (transcendence_degree_inequalities.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (ht_bounded_by_log _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have h_coeff_bound_6 := hFH a D ℚ (Option (Fin r)) degree_bound_instances W (D * Real.log X) hcard h_witness_ne_zero total_degree_bound_6 h_coeff_height h_intro_param implies_sum_bounds
  generalize hG : (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors a)^[81] = G at h_coeff_bound_6
  have approx_comap_prop : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (h_left_kernel_7 a).2.1 81 b
  have h_alg_indep_apply : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) h_log_x_ge_one; linarith)
  obtain ⟨N, wronskian_vanishing_order, hN, h_final_8, h_bound_15, h_tower_bounds⟩ := clear_denominators_bounded_height_exponential_and_tower_bounds W (a + 1) D _ h_alg_indep_apply
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) w_integral_x h_coeff_bound_6
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have l_ne_one : mv_polynomial_l1_norm_polynomial_l1_norm_height wronskian_vanishing_order ≤ X ^ e := by
    have h1 := exp_bound_by_power_height_exponential_and_tower_bounds hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (mv_polynomial_l1_norm_polynomial_l1_norm_height wronskian_vanishing_order : ℝ) ≤ (X : ℝ) ^ e := by
      refine h_tower_bounds.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := exp_sum_inequality G h_a_le_l approx_comap_prop
  have choice_admissible_2 : MainHypothesis X e wronskian_vanishing_order := ⟨h_bound_15.trans hfin.1, l_ne_one⟩
  set Q := optionEquivLeft ℤ (Fin r) wronskian_vanishing_order with q_zero_eq
  set ψ := (aeval (polynomial_X_pow_times_renamed A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [q_zero_eq, optionEquivLeft_map_compat_integral_element_approximation_2, h_final_8, map_mul, optionEquivLeft_C]
  have term_gzdsyv : Q.leadingCoeff = C (N : ℤ) := by
    apply int_cast_map_injective (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (int_cast_map_injective (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, h_int_structure.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have h_psi_fixes_c : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have h_c0_le_n : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + threshold_power a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨h_aeval_bound_2, one_minus_eps_commutes_with_ad⟩ := optionEquivLeft_coefficient_bound wronskian_vanishing_order choice_admissible_2
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (h_aeval_bound_2.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [term_gzdsyv, h_psi_fixes_c]; exact h_c0_le_n), term_gzdsyv, h_psi_fixes_c]
  · rw [Polynomial.coeff_map]
    have hsub := (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.multivariate_polynomial_height_axioms_hold (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (polynomial_X_pow_times_renamed A) (one_minus_eps_commutes_with_ad k)
      (integer_linear_combination_approximation A Nat.one_le_two_pow hA hM)
    exact (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.multivariate_polynomial_height_axioms_hold μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, aeval_matches_integer_combination, hz]
    rw [Polynomial.eval₂_map, hcomp, option_equiv_eval_const, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, h_final_8,
      map_mul, hW, mul_zero]

end bounded_height_framework.V.height_bound_roth_theorem
