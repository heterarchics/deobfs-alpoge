module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}

private theorem mvpoly_bound_monotone {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, mvpoly_bound_monotone h hb, hz⟩

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (1 : K) := by
  classical
  have kernel_nonzero : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right kernel_nonzero.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair kernel_nonzero, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem one_is_approximable_at_every_degree {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def construct_pair_from_basis (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  adjoin_eq_top_4 := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.unit_ratio_nonvanishing.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  shift_deriv := shift_deriv
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def index_shift_succ_schwarz_lemma_height_bounds (𝒜 : V.covering_data_divisor_valuation_covering_data q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem x_composed_with_index_shift_equals_tau (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (construct_pair_from_basis 𝒜 shift_deriv).x ∘ index_shift_succ_schwarz_lemma_height_bounds 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem degree_bound_from_schwarz_lemma_height_bounds {𝒜 : V.covering_data_divisor_valuation_covering_data q s} {g g' : ℕ} (h : 𝒜.size_bound_class g) (hg : g + 1 ≤ g')
    (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : pair_good_condition g' (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => one_is_approximable_at_every_degree g'⟩
  · change s + 1 ≤ g'
    omega
  · change bounded_dependence_with_constant g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact base_case_schanuel_main_existence _ (by omega)
    · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (by omega) (ht 0 j)

theorem dual_basis_property_schwarz_lemma_height_bounds (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) : height_bound_implication_chain.pair_orthogonality_condition (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) := by
  intro i j
  exact homogeneous_poly_deriv_at_zero i j

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
