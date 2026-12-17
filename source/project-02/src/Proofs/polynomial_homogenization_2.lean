module
public import Proofs.valuation_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.homogenization_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding derivations_and_power_series_independence

variable {r : ℕ}

private def indicator_weight_fn : Option (Fin (r + 1)) → ℕ := fun v => v.elim 0 fun _ => 1

private theorem weight_le_degree_homogenization_height_bounds (d : Option (Fin (r + 1)) →₀ ℕ) :
    Finsupp.weight indicator_weight_fn d ≤ d.degree := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  rcases i with _ | i <;> simp [indicator_weight_fn]

private def pad_degree_to_N (o : Fin (r + 1)) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) : Option (Fin (r + 1)) →₀ ℕ :=
  d + Finsupp.single (some o) (N - Finsupp.weight indicator_weight_fn d)

private theorem pad_degree_weight_eq_N (o : Fin (r + 1)) {N : ℕ} {d : Option (Fin (r + 1)) →₀ ℕ}
    (hd : Finsupp.weight indicator_weight_fn d ≤ N) : Finsupp.weight indicator_weight_fn (pad_degree_to_N o N d) = N := by
  rw [pad_degree_to_N, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp only [indicator_weight_fn, Option.elim, smul_eq_mul, mul_one]
  omega

private def degree_shift_sum (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    MvPolynomial (Option (Fin (r + 1))) ℤ :=
  ∑ d ∈ h.support, monomial (pad_degree_to_N o h.totalDegree d) (h.coeff d)

private theorem homogenize_support_surjective (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    {e : Option (Fin (r + 1)) →₀ ℕ} (he : e ∈ (degree_shift_sum o h).support) :
    ∃ d ∈ h.support, pad_degree_to_N o h.totalDegree d = e := by
  classical
  obtain ⟨d, hd, h2⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact ⟨d, hd, (Finset.mem_singleton.1 (support_monomial_subset h2)).symm⟩

private theorem homogenize_degree_bound (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    (degree_shift_sum o h).totalDegree ≤ 2 * h.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun d hd => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (pad_degree_to_N o h.totalDegree d) ≤ _
  have h1 : Finsupp.degree d ≤ h.totalDegree := le_totalDegree hd
  have h2 := weight_le_degree_homogenization_height_bounds d
  rw [pad_degree_to_N, map_add, Finsupp.degree_single]
  omega

private theorem homogenize_coeff_sum_bound_homogenization_height_bounds (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    ∑ e ∈ (degree_shift_sum o h).support, ((degree_shift_sum o h).coeff e).natAbs ≤
      ∑ d ∈ h.support, (h.coeff d).natAbs := by
  classical
  calc _ ≤ ∑ e ∈ (degree_shift_sum o h).support, ∑ d ∈ h.support,
        (if pad_degree_to_N o h.totalDegree d = e then (h.coeff d).natAbs else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [degree_shift_sum, coeff_sum]
        refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
        rw [coeff_monomial]
        split_ifs <;> simp
    _ = ∑ d ∈ h.support, ∑ e ∈ (degree_shift_sum o h).support,
        (if pad_degree_to_N o h.totalDegree d = e then (h.coeff d).natAbs else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
        simp only [Finset.sum_ite_eq]
        split_ifs <;> simp

private theorem aeval_preserves_homogeneity_homogenization_height_bounds {σ τ k : Type} [CommRing k] (w : σ → ℕ) (f : σ → MvPolynomial τ k)
    (hf : ∀ v, (f v).IsHomogeneous (w v)) {N : ℕ} (P : MvPolynomial σ ℤ)
    (hP : ∀ d ∈ P.support, Finsupp.weight w d = N) : (aeval f P).IsHomogeneous N := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, ← hP d hd, Finsupp.weight_apply]
  have total_coeff_degree : (d.sum fun i c => c • w i) = 0 + ∑ v ∈ d.support, w v * d v := by
    simp [Finsupp.sum, mul_comm]
  rw [total_coeff_degree]
  exact (isHomogeneous_C τ (algebraMap ℤ k (P.coeff d))).mul
    (IsHomogeneous.prod d.support (fun v => f v ^ d v) (fun v => w v * d v) fun v _ => (hf v).pow (d v))

private theorem aeval_monomial_pad_invariant (o : Fin (r + 1)) {R : Type} [CommRing R] (t : R) (x : Fin (r + 1) → R)
    (hx : x o = 1) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) (c : ℤ) :
    aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial (pad_degree_to_N o N d) c) =
      aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial d c) := by
  rw [aeval_monomial, aeval_monomial, pad_degree_to_N, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index
    (h := fun (v : Option (Fin (r + 1))) (k : ℕ) => v.elim t x ^ k) (pow_zero _)]
  simp [hx]

theorem homogeneous_lift_with_evaluation_preservation {r : ℕ} (o : Fin (r + 1)) {n : ℕ} (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (hh : bounded_height_number_field_structure n h) :
    ∃ (H : MvPolynomial (Option (Fin (r + 1))) ℤ) (m : ℕ), bounded_height_number_field_structure (2 * n) H ∧
      (∀ (k : Type) [CommRing k] (θ : k), (eval_poly_ring_hom θ H).IsHomogeneous m) ∧
      ∀ (R : Type) [CommRing R] (t : R) (x : Fin (r + 1) → R), x o = 1 →
        aeval (fun v : Option (Fin (r + 1)) => v.elim t x) H = aeval (fun v : Option (Fin (r + 1)) => v.elim t x) h := by
  classical
  refine ⟨degree_shift_sum o h, h.totalDegree, ⟨?_, ?_⟩, fun k _ θ => ?_, fun R _ t x hx => ?_⟩
  · exact (homogenize_degree_bound o h).trans (by have := hh.1; omega)
  · exact (homogenize_coeff_sum_bound_homogenization_height_bounds o h).trans
      (hh.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [derivations_and_power_series_independence.eval_poly_ring_hom]
    refine aeval_preserves_homogeneity_homogenization_height_bounds indicator_weight_fn _ (fun v => ?_) _ fun e he => ?_
    · rcases v with _ | l
      exacts [isHomogeneous_C _ θ, isHomogeneous_X _ l]
    · obtain ⟨d, hd, rfl⟩ := homogenize_support_surjective o h he
      exact pad_degree_weight_eq_N o ((weight_le_degree_homogenization_height_bounds d).trans (le_totalDegree hd))
  · rw [degree_shift_sum, map_sum]
    conv_rhs => rw [h.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => aeval_monomial_pad_invariant o t x hx _ d _

end valuation_height_bounds_3.derivation_height_main.homogenization_height_bounds
