import Proofs.dvr_derivation_valuation
import Proofs.derivations_algebraic_closure
import Proofs.alg_indep_monomials

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open IntermediateField MvPolynomial transcendence_height_bounds algebraic_independence_derivations

variable {M r : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def summand_weight (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, is_affine_chart_center X O b ∧ exists_nonvanishing_homogeneous X B O b then 1 else 0

theorem indicator_eq_one_when_condition_holds {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, is_affine_chart_center X O b ∧ exists_nonvanishing_homogeneous X B O b) : summand_weight X B O = 1 := by
  unfold summand_weight
  split_ifs
  rfl

theorem indicator_eq_zero_when_condition_fails {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, is_affine_chart_center X O b ∧ exists_nonvanishing_homogeneous X B O b)) : summand_weight X B O = 0 := by
  unfold summand_weight
  split_ifs
  rfl

theorem matrix_det_equals_vandermonde_variant {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => derivations_from_coordinate_map X i (w j : X.K)).det = witness_determinant (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem valuation_eq_one_if_unit_in_subring {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have kernel_nonzero : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 kernel_nonzero)).1 h₂')

theorem elim_2 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, is_affine_chart_center X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have corollary_Q : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => corollary_Q (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 corollary_Q)).2 (hb i (Finset.mem_univ _))

theorem existence_of_unit_vector_with_valuation_bound {m : ℕ} {f : X.K} (hf : ∀ O b, is_affine_chart_center X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.max_det_abs u) ^ m ∧ (exists_nonvanishing_homogeneous X B O b → ∀ l, O.valuation (u l) = 1)) :
    descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using rationals_in_valuation_subring_algebraic_independence_derivations_3 X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, is_affine_chart_center X O b ∧ exists_nonvanishing_homogeneous X B O b
  · obtain ⟨b, opaque_X_property_from_group_data, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b opaque_X_property_from_group_data
    have fatou_component : O.valuation (X.max_det_abs u) = O.valuation (witness_determinant (fun j => X.D j) u) :=
      valuation_equality_for_unit_vectors O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [matrix_det_equals_vandermonde_variant, indicator_eq_one_when_condition_holds X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← fatou_component]
    exact hfu
  · obtain ⟨b, opaque_X_property_from_group_data⟩ := elim_2 X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b opaque_X_property_from_group_data
    obtain ⟨w, hw, hwv⟩ := exists_integral_vector_bounding_valuation O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [matrix_det_equals_vandermonde_variant, indicator_eq_zero_when_condition_fails X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.max_det_abs u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.max_det_abs u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem valuation_predicate_implies (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m g) : X.bounded_degree_polynomial_family B m 0 g := by
  classical
  intro O b hO hb hi
  have h_discrete_val_ring := dvr_from_special_valuation_subring X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pi_ne_zero_2 : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O h_discrete_val_ring (base_field_in_valuation_subring X hq) π hπ
  rw [matrix_det_equals_vandermonde_variant] at hw
  have left_kernel_of_one_minus_eps : witness_determinant (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ summand_weight X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ pi_ne_zero_2)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, is_affine_chart_center X O b ∧ exists_nonvanishing_homogeneous X B O b
  · rw [indicator_eq_one_when_condition_holds X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have det_ratio_eq : witness_determinant (fun j => X.D j) (fun l => (w' l : X.K)) = witness_determinant (fun j => X.D j) fun l => (w l : X.K) := by
      unfold witness_determinant
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.max_det_abs fun l => (w' l : X.K)) =
        O.valuation (witness_determinant (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← det_ratio_eq]
      exact valuation_equality_for_unit_vectors O _ hv1
    have val_lub_ne_zero : X.max_det_abs (fun l => (w' l : X.K)) ≠ 0 := fun h0 => left_kernel_of_one_minus_eps (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), val_lub_ne_zero, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 left_kernel_of_one_minus_eps)))).2 hw
  · rw [indicator_eq_zero_when_condition_fails X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := derivation_valuation_bound_by_irreducible O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) left_kernel_of_one_minus_eps
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have h_val_ne_zero : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 pi_ne_zero_2))
    have hvu : O.valuation (atom_2 (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ h_val_ne_zero).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (witness_determinant (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (atom_2 (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.max_det_abs u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem is_algebraic_of_subfield_extension {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem exists_algebraic_intermediate_field (hL : admits_good_parametrization X B) : ∃ l, Algebra.IsAlgebraic (ratio_field_of_valuation_conditions (derivations_from_coordinate_map X) (summand_weight X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have cone_witt_cond : ∀ i, descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m (f i) := fun i => existence_of_unit_vector_with_valuation_bound X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have null_space_span_bound_bounded_integral_element := transcendence_basis_preserved_algebraic_independence_derivations_3 X hz
  have hle : adjoin (algebraic_closure_abbrev X) (Set.range z) ≤ ratio_field_of_valuation_conditions (derivations_from_coordinate_map X) (summand_weight X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, cone_witt_cond _, cone_witt_cond _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (algebraic_closure_abbrev X) (Set.range z)) X.K := null_space_span_bound_bounded_integral_element.isAlgebraic_field
  exact ⟨m, is_algebraic_of_subfield_extension hle⟩

theorem valuation_subring_equals_unit_when_inverse_in {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : summand_weight X B O = 1 := by
  refine indicator_eq_one_when_condition_holds X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact valuation_eq_one_if_unit_in_subring hj hmem (hO _ (Set.mem_insert _ _))

theorem adjoin_top_implies_algebraically_independent_ratios {m : ℕ} (h : adjoin (algebraic_closure_abbrev X) {a | ∃ g g', descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m g ∧
    descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m (g i)) ∧
      (∀ i, descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m g ∧ descent_data_frobenius_lifting (derivations_from_coordinate_map X) (summand_weight X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (algebraic_closure_abbrev X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (algebraic_closure_abbrev X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := algebraic_closure_abbrev X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (transcendence_basis_preserved_algebraic_independence_derivations_3 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (algebraic_closure_abbrev X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => height_one_spectrum_of_maximal (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem wronskian_growth_implies_bound_instance : minimal_degree_function_property := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (algebraic_closure_abbrev X) X.K (X.x ∘ X.T) (derivations_from_coordinate_map X) (top_intermediate_field_fg_algebraic_independence_derivations_3 X) (algebraic_element_in_bottom_algebraic_independence_derivations_3 X)
    (transcendence_basis_preserved_algebraic_independence_derivations_3 X X.basis) (jacobian_matrix_is_identity X) (summand_weight X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => valuation_subring_equals_unit_when_inverse_in X B hj O fun t ht => hO t (by simpa using ht)) (exists_algebraic_intermediate_field X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := adjoin_top_implies_algebraically_independent_ratios X B hgen
  have kernel_nonzero : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.bounded_degree_polynomial_family B (m₀ X.n) 0 (g i) := fun i =>
    valuation_predicate_implies X B hn (hm₀ _) (kernel_nonzero i).1 (hg i)
  have hr' : ∀ i, X.bounded_degree_polynomial_family B (m₀ X.n) 0 (g' i) := fun i =>
    valuation_predicate_implies X B hn (hm₀ _) (kernel_nonzero i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.bounded_degree_polynomial_family B (m₀ X.n) 0 (a j)) →
      X.bounded_degree_polynomial_family B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using bounded_degree_polynomial_family.finset_prod_x (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (kernel_nonzero j).2]
      · simp
    rw [this]
    exact hind

end bounded_height_framework.transcendence_schanuel
