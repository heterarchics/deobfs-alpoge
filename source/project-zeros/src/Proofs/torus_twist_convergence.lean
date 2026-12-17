module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.witt_vector_unit_product

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime]

namespace torus_twist_convergence

variable {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ}

theorem congr_torus_twist_convergence {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : approx_convergence p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : approx_convergence p x' y' :=
  ((approx_convergence.of_equality fun D i => (hx D i).symm).trans h).trans (approx_convergence.of_equality hy)

theorem index_type_indep {N : filtration_pair Ω} {y : Ω.F} (h : eventually_bounded_family N p fun _ (_ : Unit) => y) (ι : Type) :
    eventually_bounded_family N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem tor_commute (X : equivariant_zeta_structure m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    Commute ((X.sum_inr_zero_extension k).tor p D s) ((X.sum_inr_zero_extension k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, filtration_pair.tor_coe, filtration_pair.tor_coe]
  exact ((X.single_index_compatible_with_action k' k _) _).symm.eq

theorem smoothing_torus (X : equivariant_zeta_structure m Ω κ) {ι : Type} {y : Ω.F} (h : eventually_bounded_family (X.sum_inr_zero_extension 0) p fun _ (_ : ι) => y)
    (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := equivariant_zeta_structure.tor_multiplicative_bound h h t
  have hn := tor_inverse_pairing_2 X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension 0).tor p D (t i))
  refine ha.trans (congr_torus_twist_convergence hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem scalar_mult_torus (X : equivariant_zeta_structure m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : ι) => y)
    (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (n • k)).tor p D (t i)) • y)
      fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using smoothing_torus X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := equivariant_zeta_structure.tor_multiplicative_bound (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D (t i))
    refine ha.trans (congr_torus_twist_convergence hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem sum_decomposition_torus_twist_convergence (X : equivariant_zeta_structure m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : ι) => y)
    (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (j : ℕ) :
    approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => units_to_order_iso_sub (recursive_unit_product (fun l => X.coordinate_cell l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [recursive_unit_product] using smoothing_torus X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.coordinate_cell j = X.sum_inr_zero_extension (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [recursive_unit_product, hnl]
    have ha := equivariant_zeta_structure.tor_multiplicative_bound (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (scalar_mult_torus X hy t (Finsupp.single j 1) j).smul fun D i =>
      units_to_order_iso_sub ((X.sum_inr_zero_extension (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.sum_inr_zero_extension (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine congr_torus_twist_convergence hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (tor_commute X _ _ D (t i) (t i)).eq]
    have e2 : approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single j 1)).tor p D (t i) ^ j *
          recursive_unit_product (fun l => X.coordinate_cell l) p D (t i) j) • y := by
      refine congr_torus_twist_convergence hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((tor_commute X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end torus_twist_convergence

open torus_twist_convergence in
theorem inverse_torus_product {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => y) (t : ℕ → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    approx_convergence p (fun D (_ : Unit) =>
                       units_to_order_iso_sub ((X.sum_inr_zero_extension (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => units_to_order_iso_sub (recursive_unit_product (fun l => X.coordinate_cell l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : ℕ) => y := fun k => index_type_indep (hy k) ℕ
  rw [hs]
  have h1 := tor_inverse_pairing_2 X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := sum_decomposition_torus_twist_convergence X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
