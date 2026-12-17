import Proofs.valuation_ring_powers
import Proofs.valuation_discriminant_transcendence

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open IntermediateField Module transcendence_height_bounds

theorem integral_element_is_algebraic_algebraic_independence_derivations_3 {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have h_deg : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 h_deg)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M)

abbrev algebraic_closure_abbrev : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem derivation_vanishes_on_algebraic_closure_algebraic_independence_derivations_3 (δ : Derivation ℚ X.K X.K) : ∀ a ∈ algebraic_closure_abbrev X, δ a = 0 :=
  fun _ ha => derivation_vanishes_on_algebraic_algebraic_independence_derivations_3 δ (mem_algebraicClosure_iff.1 ha)

def derivation_restrict_to_algebraic_closure (δ : Derivation ℚ X.K X.K) : Derivation (algebraic_closure_abbrev X) X.K X.K :=
  restrict_to_k_derivation _ δ (derivation_vanishes_on_algebraic_closure_algebraic_independence_derivations_3 X δ)

@[simp]
theorem derivation_extension_eval (δ : Derivation ℚ X.K X.K) (a : X.K) : derivation_restrict_to_algebraic_closure X δ a = δ a := rfl

theorem algebraic_element_in_bottom_algebraic_independence_derivations_3 (a : X.K) (ha : IsAlgebraic (algebraic_closure_abbrev X) a) :
    a ∈ (⊥ : IntermediateField (algebraic_closure_abbrev X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem transcendence_basis_preserved_algebraic_independence_derivations_3 {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (algebraic_closure_abbrev X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (algebraic_closure_abbrev X)).1 hz

theorem top_intermediate_field_fg_algebraic_independence_derivations_3 : (⊤ : IntermediateField (algebraic_closure_abbrev X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (algebraic_closure_abbrev X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (algebraic_closure_abbrev X) (Set.range X.x)) hy

theorem rationals_in_valuation_subring_algebraic_independence_derivations_3 {O : ValuationSubring X.K}
    (hk : ∀ c : algebraic_closure_abbrev X, algebraMap (algebraic_closure_abbrev X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : algebraic_closure_abbrev X)

theorem base_field_in_valuation_subring {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : algebraic_closure_abbrev X) : algebraMap (algebraic_closure_abbrev X) X.K c ∈ O :=
  alg_closed_algebraic_implies_in_field O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem derivation_kernel_to_independent_set (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : det_wronskian_divisibility (fun i => derivation_restrict_to_algebraic_closure X (X.D i)) m g) : valuation_transcendence.integrality_condition_valuation_transcendence X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (dvr_from_special_valuation_subring X hn hO) (base_field_in_valuation_subring X hO.1)
  have hj : valuation_transcendence.det_ratio_def X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => derivation_restrict_to_algebraic_closure X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : valuation_transcendence.det_ratio_def X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem algebraic_independence_existence_algebraic_independence_derivations_3 (hn : 0 < X.n) (hG : computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel X.K) : transcendence_wronskian_condition (algebraic_closure_abbrev X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have pred_trace := hind.transcendental ⟨0, hn⟩
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := fun h0 => pred_trace (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => integral_element_is_algebraic_algebraic_independence_derivations_3 fun O hO => by
        have h := hf i O hO
        have h_set_eq_singleton : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, computable_polynomial_axioms_and_schanuel.det_ratio_def X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [h_set_eq_singleton] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply pred_trace
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with z_def
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := jacobian_matrix_algebraic_independence_derivations_3 X.D z
  have left_kernel_of_one_minus_eps : J.det ≠ 0 := jacobian_determinant_nonzero_algebraic_independence_derivations_3 X.D hz
  have hreg : ∀ i, det_wronskian_divisibility (fun l => derivation_restrict_to_algebraic_closure X (global_map X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, computable_polynomial_axioms_and_schanuel.det_ratio_def X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => derivation_restrict_to_algebraic_closure X (global_map X.D z i) (u j)).det := by
      intro u
      have h1 := dual_jacobian_determinant_formula X.D z (fun a => (u a : X.K))
      have h2 : computable_polynomial_axioms_and_schanuel.det_ratio_def X.D (fun a => (u a : X.K)) = (jacobian_matrix_algebraic_independence_derivations_3 X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (jacobian_matrix_algebraic_independence_derivations_3 (global_map X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ left_kernel_of_one_minus_eps, one_mul]
    obtain ⟨a, ha, u, hu⟩ := span_element_decomposition_with_constant O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => derivation_restrict_to_algebraic_closure X (global_map X.D z i) (u j)).det) hm _ hψ
      (hf i O (rationals_in_valuation_subring_algebraic_independence_derivations_3 X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ left_kernel_of_one_minus_eps)]
  refine ⟨top_intermediate_field_fg_algebraic_independence_derivations_3 X, X.n, z, fun l => derivation_restrict_to_algebraic_closure X (global_map X.D z l), m, f 0 / J.det ^ m,
    transcendence_basis_preserved_algebraic_independence_derivations_3 X hz, dual_jacobian_at_basis_is_identity X.D hz, hm,
    div_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero _ left_kernel_of_one_minus_eps), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [z_def]
    field_simp
  rw [this]
  exact hreg _

def derivations_from_coordinate_map : Fin X.n → Derivation (algebraic_closure_abbrev X) X.K X.K := fun i => derivation_restrict_to_algebraic_closure X (X.D i)

theorem jacobian_matrix_is_identity : (Matrix.of fun i j => derivations_from_coordinate_map X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [derivations_from_coordinate_map, X.dual, Matrix.one_apply]

theorem exists_good_evaluation_point {m : ℕ} (h : adjoin (algebraic_closure_abbrev X) {a | ∃ g g', det_wronskian_divisibility (derivations_from_coordinate_map X) m g ∧
    det_wronskian_divisibility (derivations_from_coordinate_map X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, det_wronskian_divisibility (derivations_from_coordinate_map X) m (g i)) ∧
      (∀ i, det_wronskian_divisibility (derivations_from_coordinate_map X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', det_wronskian_divisibility (derivations_from_coordinate_map X) m g ∧ det_wronskian_divisibility (derivations_from_coordinate_map X) m g' ∧ a = g / g'}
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
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (algebraic_closure_abbrev X) X.K (X.x ∘ X.T) (derivations_from_coordinate_map X) (algebraic_element_in_bottom_algebraic_independence_derivations_3 X) (algebraic_independence_existence_algebraic_independence_derivations_3 X hn hG)
    (transcendence_basis_preserved_algebraic_independence_derivations_3 X X.basis) (jacobian_matrix_is_identity X)
  obtain ⟨g, g', hg, hg', hind⟩ := exists_good_evaluation_point X hgen
  have kernel_nonzero : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, valuation_transcendence.integrality_condition_valuation_transcendence X (m₀ X.n) (g i) := fun i =>
    derivation_kernel_to_independent_set X hn (hm₀ _) (kernel_nonzero i).1 (hg i)
  have hr' : ∀ i, valuation_transcendence.integrality_condition_valuation_transcendence X (m₀ X.n) (g' i) := fun i =>
    derivation_kernel_to_independent_set X hn (hm₀ _) (kernel_nonzero i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, valuation_transcendence.integrality_condition_valuation_transcendence X (m₀ X.n) (a j)) →
      valuation_transcendence.integrality_condition_valuation_transcendence X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using valuation_transcendence.integrality_condition_valuation_transcendence.finset_prod_x (ha ⟨0, hn⟩) ha Finset.univ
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

end bounded_height_framework.algebraic_independence_derivations
