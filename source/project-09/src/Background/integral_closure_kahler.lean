import Mathlib
import Background.kahler_differential_basis
import Background.differential_ideal_closure
import Background.derivation_ideal_closure
import Background.smooth_ideal_order

namespace ideal_sheaf_smooth_resolution

namespace integral_closure_kahler_differential

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem gen_mul_self_in_span (h : ι) :
    mv_polynomial_var_image k ι S h • kaehler_differential_derivation k ι S h ∈
      derivations_stabilizing_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) :=
  smul_deriv_stabilizes_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (mv_polynomial_var_image k ι S h)) (kaehler_differential_derivation k ι S h)

theorem other_gen_in_span {i h : ι} (ih_result_4 : i ≠ h) :
    kaehler_differential_derivation k ι S i ∈ derivations_stabilizing_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) := by
  rw [deriv_stabilizes_principal_iff, kaehler_differential_derivation_off_diagonal k ι S i h ih_result_4]
  exact Submodule.zero_mem _

theorem gen_mul_ideal_elem_in_map (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    mv_polynomial_var_image k ι S h * kaehler_differential_derivation k ι S h g ∈
      deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J := by
  have hmem := deriv_image_in_closure k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J
    (mv_polynomial_var_image k ι S h • kaehler_differential_derivation k ι S h)
    (gen_mul_self_in_span k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem other_gen_ideal_elem_in_map {i h : ι} (ih_result_4 : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    kaehler_differential_derivation k ι S i g ∈ deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J :=
  deriv_image_in_closure k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J
    (kaehler_differential_derivation k ι S i) (other_gen_in_span k ι S ih_result_4) hg

def enlarged_ideal_by_generator_image (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, kaehler_differential_derivation k ι S h g = x}

private theorem enlarged_ideal_unfold (h : ι) (J : Ideal S) :
    enlarged_ideal_by_generator_image k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, kaehler_differential_derivation k ι S h g = x} := rfl

theorem integral_closure_le_integral_closure_kahler_differential (h : ι) (J : Ideal S) : J ≤ enlarged_ideal_by_generator_image k ι S h J := by
  rw [enlarged_ideal_unfold]
  exact le_sup_left

theorem integral_closure_mem_of_mem (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    kaehler_differential_derivation k ι S h g ∈ enlarged_ideal_by_generator_image k ι S h J := by
  rw [enlarged_ideal_unfold]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem integral_closure_le_iff (h : ι) (J K : Ideal S) :
    enlarged_ideal_by_generator_image k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, kaehler_differential_derivation k ι S h g ∈ K := by
  rw [enlarged_ideal_unfold, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem integral_closure_le_of (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, kaehler_differential_derivation k ι S h g ∈ K) : enlarged_ideal_by_generator_image k ι S h J ≤ K :=
  (integral_closure_le_iff k ι S h J K).mpr ⟨hJK, hD⟩

theorem integral_closure_monotone_integral_closure_kahler_differential (h : ι) : Monotone (enlarged_ideal_by_generator_image k ι S h) := by
  intro I J hIJ
  rw [integral_closure_le_iff]
  refine ⟨hIJ.trans (integral_closure_le_integral_closure_kahler_differential k ι S h J), fun g hg => ?_⟩
  exact integral_closure_mem_of_mem k ι S h J (hIJ hg)

theorem integral_closure_mono_integral_closure_kahler_differential (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    enlarged_ideal_by_generator_image k ι S h I ≤ enlarged_ideal_by_generator_image k ι S h J :=
  integral_closure_monotone_integral_closure_kahler_differential k ι S h hIJ

theorem integral_closure_le_radical (h : ι) (J : Ideal S) :
    enlarged_ideal_by_generator_image k ι S h J ≤ derivation_closure_ideal k J := by
  rw [integral_closure_le_iff]
  refine ⟨differential_ideal_contains_original k J, fun g hg => ?_⟩
  exact derivation_maps_into_differential_ideal k J (kaehler_differential_derivation k ι S h) hg

theorem integral_closure_span_mem (h : ι) {G : Set S} {T : Ideal S}
    (subordinate_pair_2 : Ideal.span G ≤ T) (hG : ∀ g ∈ G, kaehler_differential_derivation k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : kaehler_differential_derivation k ι S h g ∈ T :=
  derivation_span_membership_ideal_sheaf_smooth_resolution (kaehler_differential_derivation k ι S h) subordinate_pair_2 hG hg

def iterate_integral_closure (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => enlarged_ideal_by_generator_image k ι S h (iterate_integral_closure h l J)

theorem iterate_integral_closure_zero (h : ι) (J : Ideal S) :
    iterate_integral_closure k ι S h 0 J = J := rfl

theorem iterate_integral_closure_succ (h : ι) (l : ℕ) (J : Ideal S) :
    iterate_integral_closure k ι S h (l + 1) J =
      enlarged_ideal_by_generator_image k ι S h (iterate_integral_closure k ι S h l J) := rfl

theorem iterate_integral_closure_one (h : ι) (J : Ideal S) :
    iterate_integral_closure k ι S h 1 J = enlarged_ideal_by_generator_image k ι S h J := rfl

theorem iterate_integral_closure_ge (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ iterate_integral_closure k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [iterate_integral_closure_succ]
      exact ih.trans (integral_closure_le_integral_closure_kahler_differential k ι S h _)

theorem iterate_integral_closure_monotone (h : ι) (l : ℕ) :
    Monotone (iterate_integral_closure k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [iterate_integral_closure_succ, iterate_integral_closure_succ]
      exact integral_closure_monotone_integral_closure_kahler_differential k ι S h (ih hIJ)

theorem iterate_integral_closure_le_succ (h : ι) (l : ℕ) (J : Ideal S) :
    iterate_integral_closure k ι S h l J ≤ iterate_integral_closure k ι S h (l + 1) J := by
  rw [iterate_integral_closure_succ]
  exact integral_closure_le_integral_closure_kahler_differential k ι S h _

theorem iterate_integral_closure_add (h : ι) (l m : ℕ) (J : Ideal S) :
    iterate_integral_closure k ι S h (l + m) J =
      iterate_integral_closure k ι S h l (iterate_integral_closure k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, iterate_integral_closure_zero]
  | succ l ih =>
      rw [Nat.succ_add, iterate_integral_closure_succ, iterate_integral_closure_succ, ih]

theorem diff_operator_monotone_in_order (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    iterate_integral_closure k ι S h l J ≤ iterate_integral_closure k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, iterate_integral_closure_add]
  exact iterate_integral_closure_ge k ι S h d _

theorem diff_operator_bounded_by_symbolic_power (h : ι) (l : ℕ) (J : Ideal S) :
    iterate_integral_closure k ι S h l J ≤ jacobic_iterate k l J := by
  induction l with
  | zero => rw [iterate_integral_closure_zero, jacobic_iterate_zero]
  | succ l ih =>
      rw [iterate_integral_closure_succ, jacobic_iterate_succ]
      exact (integral_closure_le_radical k ι S h _).trans (differential_ideal_monotone k ih)

private def evaluation_additive_map (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_derivations_evaluate_pointwise (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (evaluation_additive_map k S g) f s

theorem derivation_expansion_formula_integral_closure_kahler_differential [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (mv_polynomial_var_image k ι S i) * kaehler_differential_derivation k ι S i g := by
  have h1 : D g = (∑ i, D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (derivation_basis_expansion_integral_closure_kahler_differential k ι S D)
  have h2 : (∑ i, D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i : Derivation k S S) g
      = ∑ i, D (mv_polynomial_var_image k ι S i) * kaehler_differential_derivation k ι S i g :=
    sum_derivations_evaluate_pointwise k ι S Finset.univ (fun i => D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i) g
  exact h1.trans h2

private theorem order_le_divided_by_principal_and_diff [Fintype ι] (h : ι) (I : Ideal S) :
    derivation_closure_ideal k I ≤
      deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) I ⊔ enlarged_ideal_by_generator_image k ι S h I := by
  rw [differential_ideal_le_iff]
  refine ⟨(deriv_closure_contains_J k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [derivation_expansion_formula_integral_closure_kahler_differential k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (integral_closure_mem_of_mem k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (other_gen_ideal_elem_in_map k ι S hi I hg))

private def diff_stable_ideal (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ kaehler_differential_derivation k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K imaginary_part_inequality hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K main_implication_one_holds_number_theoretic_transfer hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : kaehler_differential_derivation k ι S h (c * x)
        = c * kaehler_differential_derivation k ι S h x + x * kaehler_differential_derivation k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show kaehler_differential_derivation k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem diff_stable_ideal_mem_iff (h : ι) (K : Ideal S) (g : S) :
    g ∈ diff_stable_ideal k ι S h K ↔ g ∈ K ∧ kaehler_differential_derivation k ι S h g ∈ K := Iff.rfl

private theorem diff_commutes_with_colon_one_step [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    enlarged_ideal_by_generator_image k ι S h
        (deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) I) ≤
      deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) (enlarged_ideal_by_generator_image k ι S h I) := by
  have key : deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) I ≤
      diff_stable_ideal k ι S h
        (deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S))
          (enlarged_ideal_by_generator_image k ι S h I)) := by
    rw [colon_mem_iff]
    constructor
    · intro g hg
      rw [diff_stable_ideal_mem_iff]
      refine ⟨?_, ?_⟩
      · exact deriv_closure_contains_J k _ _ (integral_closure_le_integral_closure_kahler_differential k ι S h I hg)
      · exact deriv_closure_contains_J k _ _ (integral_closure_mem_of_mem k ι S h I hg)
    · intro D hD y hy
      rw [diff_stable_ideal_mem_iff]
      have h_eval_in_a_2 : D (mv_polynomial_var_image k ι S h) ∈ Ideal.span ({mv_polynomial_var_image k ι S h} : Set S) :=
        (deriv_stabilizes_principal_iff k (mv_polynomial_var_image k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_eval_in_a_2
      refine ⟨?_, ?_⟩
      · exact colon_monotone k _ (integral_closure_le_integral_closure_kahler_differential k ι S h I)
          (deriv_image_in_closure k _ I D hD hy)
      · rw [derivation_expansion_formula_integral_closure_kahler_differential k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact gen_mul_ideal_elem_in_map k ι S h
              (enlarged_ideal_by_generator_image k ι S h I)
              (integral_closure_mem_of_mem k ι S h I hy)
          · rw [smul_eq_mul, formally_etale_derivations_commute k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact other_gen_ideal_elem_in_map k ι S hi
              (enlarged_ideal_by_generator_image k ι S h I)
              (integral_closure_mem_of_mem k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact deriv_closure_contains_J k _ _ (integral_closure_mem_of_mem k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact colon_monotone k _ (integral_closure_le_integral_closure_kahler_differential k ι S h I)
              (other_gen_ideal_elem_in_map k ι S hi I hy)
  refine integral_closure_le_of k ι S h ?_ ?_
  · intro g hg
    exact ((diff_stable_ideal_mem_iff k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((diff_stable_ideal_mem_iff k ι S h _ g).mp (key hg)).2

private theorem diff_commutes_with_colon_iterated [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    enlarged_ideal_by_generator_image k ι S h
        (colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) m I) ≤
      colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) m
        (enlarged_ideal_by_generator_image k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [colon_iterate_zero])
  | succ m ih =>
      rw [colon_iterate_succ, colon_iterate_succ]
      exact (diff_commutes_with_colon_one_step k ι S h _).trans (colon_monotone k _ ih)

theorem symbolic_power_bounded_by_iterated_colon_diff [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    jacobic_iterate k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) (n - l)
          (iterate_integral_closure k ι S h l J) := by
  induction n with
  | zero =>
      rw [jacobic_iterate_zero]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) (0 - m)
          (iterate_integral_closure k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [jacobic_iterate_succ]
      refine le_trans (differential_ideal_monotone k ih) ?_
      refine le_trans (differential_ideal_iSup_le k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (differential_ideal_iSup_le k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (order_le_divided_by_principal_and_diff k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← colon_iterate_succ, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) (n + 1 - m)
            (iterate_integral_closure k ι S h m J)) l (by omega)
      · refine le_trans (diff_commutes_with_colon_iterated k ι S h (n - l) _) ?_
        rw [← iterate_integral_closure_succ, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) (n + 1 - m)
            (iterate_integral_closure k ι S h m J)) (l + 1) (by omega)

theorem span_of_generators_characterization [Fintype ι] (h : ι) :
    derivations_stabilizing_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) =
      Submodule.span S
        (insert (mv_polynomial_var_image k ι S h • kaehler_differential_derivation k ι S h)
          ((fun i => kaehler_differential_derivation k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [deriv_stabilizes_principal_iff] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_basis_expansion_integral_closure_kahler_differential k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact gen_mul_self_in_span k ι S h
    · exact other_gen_in_span k ι S hi

theorem colon_ideal_containment_iff [Fintype ι] (h : ι) (J K : Ideal S) :
    deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, mv_polynomial_var_image k ι S h * kaehler_differential_derivation k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, kaehler_differential_derivation k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(deriv_closure_contains_J k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (gen_mul_ideal_elem_in_map k ι S h J hg)
    · intro i hi g hg
      exact hle (other_gen_ideal_elem_in_map k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [colon_mem_iff]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [deriv_stabilizes_principal_iff] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_expansion_formula_integral_closure_kahler_differential k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem colon_ideal_as_sup_of_spans [Fintype ι] (h : ι) (J : Ideal S) :
    deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, mv_polynomial_var_image k ι S h * kaehler_differential_derivation k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, kaehler_differential_derivation k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [colon_ideal_containment_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, kaehler_differential_derivation k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (deriv_closure_contains_J k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact gen_mul_ideal_elem_in_map k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact other_gen_ideal_elem_in_map k ι S hi J hg

theorem colon_ideal_as_single_span [Fintype ι] (h : ι) (J : Ideal S) :
    deriv_closure_of_ideal k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, mv_polynomial_var_image k ι S h * kaehler_differential_derivation k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, kaehler_differential_derivation k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [colon_ideal_containment_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact deriv_closure_contains_J k (Ideal.span ({mv_polynomial_var_image k ι S h} : Set S)) J hx
    · exact gen_mul_ideal_elem_in_map k ι S h J hg
    · exact other_gen_ideal_elem_in_map k ι S hi J hg

end integral_closure_kahler_differential

end ideal_sheaf_smooth_resolution
