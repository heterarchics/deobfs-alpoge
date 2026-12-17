module
public import Proofs.matrix_block_valuation_bounds

@[expose] public section

namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2

private lemma sum_natAbs_over_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private lemma sum_natAbs_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_natAbs_over_support_subset (P + Q) support_add,
    sum_natAbs_over_support_subset P Finset.subset_union_left,
    sum_natAbs_over_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
  exact Int.natAbs_add_le _ _

private lemma sum_natAbs_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with hc
  · simp [hc]
  · simp

private lemma degree_two_root_bounded_dependence {τ K : Type} [CommRing K] (y : τ → K) (x : K)
    (H : MvPolynomial (Option τ) ℤ) (h0 : H ≠ 0) (hd : H.totalDegree ≤ 2)
    (hs : ∑ a ∈ H.support, (H.coeff a).natAbs ≤ 4)
    (hx : aeval (fun o : Option τ => o.elim x y) H = 0) : bounded_dependence_with_constant 2 y x :=
  ⟨H, h0, ⟨hd, by simpa using hs⟩, hx⟩

private lemma approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hx⟩ := h
  exact ⟨H, h0, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right two_pos hg)⟩, hx⟩

private lemma bounded_dependence_at_value {τ K : Type} [CommRing K] (y : τ → K) (t : τ) :
    bounded_dependence_with_constant 2 y (y t) := by
  classical
  refine degree_two_root_bounded_dependence y (y t)
    (monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some t) 1) (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff (Finsupp.single none 1)) h
    simp [coeff_monomial, Finsupp.single_eq_single_iff] at this
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · refine (sum_natAbs_add_le _ _).trans ?_
    rw [sum_natAbs_monomial, sum_natAbs_monomial]
    norm_num
  · simp [aeval_monomial]

private lemma bounded_dependence_at_one_plus_value {τ K : Type} [CommRing K] (y : τ → K) (t : τ) :
    bounded_dependence_with_constant 2 y (1 + y t) := by
  classical
  refine degree_two_root_bounded_dependence y (1 + y t)
    (monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some t) 1) (-1) +
      monomial 0 (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff 0) h
    simp [coeff_monomial] at this
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · refine (sum_natAbs_add_le _ _).trans ?_
    refine (Nat.add_le_add_right (sum_natAbs_add_le _ _) _).trans ?_
    rw [sum_natAbs_monomial, sum_natAbs_monomial, sum_natAbs_monomial]
    norm_num
  · simp [aeval_monomial]

private lemma bounded_dependence_at_one_plus_inverse {τ K : Type} [Field K] (y : τ → K) (t : τ) (ht : y t ≠ 0) :
    bounded_dependence_with_constant 2 y (1 + (y t)⁻¹) := by
  classical
  refine degree_two_root_bounded_dependence y (1 + (y t)⁻¹)
    (monomial (Finsupp.single none 1 + Finsupp.single (some t) 1) 1 +
      monomial (Finsupp.single (some t) 1) (-1) + monomial 0 (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff 0) h
    simp [coeff_monomial] at this
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      refine (totalDegree_monomial_le _ _).trans ?_
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    · simp
    · simp
  · refine (sum_natAbs_add_le _ _).trans ?_
    refine (Nat.add_le_add_right (sum_natAbs_add_le _ _) _).trans ?_
    rw [sum_natAbs_monomial, sum_natAbs_monomial, sum_natAbs_monomial]
    norm_num
  · simp [aeval_monomial, Finsupp.prod_add_index', pow_add]
    field_simp
    ring

theorem main_theorem_v : finite_set_extension_to_large_set := by
  classical
  intro X g S hX hS
  have hsg : X.s ≤ g := by
    have := hX.card_le
    omega
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have hd := X.dual i i
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [h] at hd
  have hy : ∀ i, X.y (Sum.inr i) = X.T i := fun i => rfl
  let Φ : Finset X.K := S.filter (· ≠ 0) ∪ (Finset.univ.image X.T ∪
    Finset.univ.image (fun i => 1 + X.T i) ∪ Finset.univ.image (fun i => 1 + (X.T i)⁻¹))
  have hcard : Φ.card ≤ 4 * g + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := (Finset.card_filter_le S (· ≠ 0)).trans hS.1
    have h2 := Finset.card_union_le (Finset.univ.image X.T ∪
      Finset.univ.image (fun i => 1 + X.T i)) (Finset.univ.image (fun i => 1 + (X.T i)⁻¹))
    have h3 := Finset.card_union_le (Finset.univ.image X.T)
      (Finset.univ.image (fun i => 1 + X.T i))
    have h4 := (Finset.card_image_le (s := Finset.univ) (f := X.T)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    have h5 := (Finset.card_image_le (s := Finset.univ) (f := fun i => 1 + X.T i)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    have reduction_coordinate_height_dichotomy := (Finset.card_image_le (s := Finset.univ) (f := fun i => 1 + (X.T i)⁻¹)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    omega
  have hle : 2 ≤ 4 * g + 2 := by omega
  have hsize : ∀ f ∈ Φ, bounded_dependence_with_constant (4 * g + 2) X.y f := by
    intro f hf
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨bilinear_form_action_on_f_i, -⟩ | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact approximation_monotone_in_degree_approximation_ring_operations (hS.2 f bilinear_form_action_on_f_i) (by omega)
    · rw [← hy]; exact approximation_monotone_in_degree_approximation_ring_operations (bounded_dependence_at_value _ _) hle
    · rw [← hy]; exact approximation_monotone_in_degree_approximation_ring_operations (bounded_dependence_at_one_plus_value _ _) hle
    · rw [← hy]
      exact approximation_monotone_in_degree_approximation_ring_operations (bounded_dependence_at_one_plus_inverse _ _ (by rw [hy]; exact (hT i).1)) hle
  have kernel_nonzero : ∀ f ∈ Φ, f ≠ 0 := by
    intro f hf
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨-, rational_in_zmultiples_implies_zero⟩ | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact rational_in_zmultiples_implies_zero
    · exact (hT i).1
    · intro h
      exact (hT i).2 (eq_neg_of_add_eq_zero_right h)
    · intro h
      apply (hT i).2
      have h' : (X.T i)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
      rw [← inv_inv (X.T i), h', inv_neg, inv_one]
  refine ⟨Φ, ⟨⟨hcard, hsize⟩, kernel_nonzero, fun i => ?_⟩, fun f hf rational_in_zmultiples_implies_zero => ?_⟩
  · simp [Φ]
  · simp [Φ, hf, rational_in_zmultiples_implies_zero]

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
