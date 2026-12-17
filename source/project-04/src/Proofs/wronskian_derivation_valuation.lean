import Proofs.smooth_jet_coupling
import Proofs.local_ring_stalk_subring

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def derivation_basis_extension {n : ℕ} (E : Fin n → Derivation k K K) : Fin (n + 1) → derivation_with_scalar_type k K :=
  Fin.cons (0, 1) fun j => (E j, 0)

theorem linear_indep_nonvanishing_det {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, reindexed_matrix_det B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, homogeneous_submodule_as_span, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

theorem wronskian_determinant_factorization {n P : ℕ} (v : Module.Basis (Fin (n + 1)) K (derivation_with_scalar_type k K))
    (ω : Fin P → Module.Dual K (derivation_with_scalar_type k K)) (E : Fin n → Derivation k K K)
    (α : Fin (n + 1) → Fin P) :
    reindexed_matrix_det (cons_derivations_and_epsilon (fun a => (ω a).comp (LinearMap.inl K _ _)) (fun a => ω a (0, 1)) E) α =
      (Matrix.of fun i m => v.repr (derivation_basis_extension E i) m).det *
        (Matrix.of fun m c => ω (α c) (v m)).det := by
  rw [← Matrix.det_mul]
  unfold reindexed_matrix_det
  congr 1
  ext i c
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have h : ∀ w : derivation_with_scalar_type k K, ω (α c) w = ∑ m, v.repr w m * ω (α c) (v m) := by
    intro w
    conv_lhs => rw [← v.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [← h]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cons_derivations_and_epsilon, derivation_basis_extension]
  · simp [cons_derivations_and_epsilon, derivation_basis_extension]

theorem derivation_basis_det_shift {n : ℕ} (v : Module.Basis (Fin (n + 1)) K (derivation_with_scalar_type k K))
    (fatou_component : v 0 = (0, 1)) (E : Fin n → Derivation k K K) :
    (Matrix.of fun i m => v.repr (derivation_basis_extension E i) m).det =
      (Matrix.of fun j m => v.repr (E j, 0) m.succ).det := by
  have h0 : v.repr ((0, 1) : derivation_with_scalar_type k K) = Finsupp.single 0 1 := by
    rw [← fatou_component, Module.Basis.repr_self]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h0, Matrix.submatrix, derivation_basis_extension]

theorem derivation_det_proportional {n : ℕ} (E : Fin n → Derivation k K K) (z ζ u μ : Fin n → K)
    (hE : ∀ j m, E j (z m) / ζ m = E j (u m) / u m * μ m) :
    (Matrix.of fun j m => E j (z m) / ζ m).det = schneider_transcendence_height.det_ratio_def E u * ∏ m, μ m := by
  have : (Matrix.of fun j m => E j (z m) / ζ m) =
      (Matrix.of fun j m => E j (u m) / u m) * Matrix.diagonal μ := by
    ext j m
    simp [Matrix.mul_diagonal, hE]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem valuation_ring_membership_from_ratios {Y : presentation_data_descent_data_frobenius_lifting k K} {O : ValuationSubring K}
    (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin (Y.M + 1)} (hb : ∀ i, Y.x i / Y.x b ∈ O)
    {w : K} (hw : w ∈ Y.invert_coordinate b) : w ∈ O := by
  unfold presentation_data_descent_data_frobenius_lifting.invert_coordinate at hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
  | algebraMap r => exact hO r
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

theorem maximal_prime_existence_valuation {Y : presentation_data_descent_data_frobenius_lifting k K} {O : ValuationSubring K} {b : Fin (Y.M + 1)}
    (hch : ∀ w ∈ Y.invert_coordinate b, w ∈ O) :
    ∃ q : PrimeSpectrum (Y.invert_coordinate b), q.asIdeal.IsMaximal ∧
      ∀ t : Y.invert_coordinate b, t ∉ q.asIdeal → O.valuation (t : K) = 1 := by
  let f : Y.invert_coordinate b →+* O :=
    { toFun := fun t => ⟨t, hch t t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let p := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hp : p ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.invert_coordinate b) ∈ p := h ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨M, hM, h_mem_filter_snd⟩ := Ideal.exists_le_maximal p hp
  refine ⟨⟨M, hM.isPrime⟩, hM, fun t ht => ?_⟩
  have htp : f t ∉ IsLocalRing.maximalIdeal O := fun h => ht (h_mem_filter_snd (Ideal.mem_comap.2 h))
  rw [ValuationSubring.valuation_lt_one_iff] at htp
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hch _ t.2)) (not_lt.mp htp)

theorem unit_valuation_is_one_witt_vector_dual_submodule {O : ValuationSubring K} {w : K} (hw : w ∈ O) (hw' : w⁻¹ ∈ O)
    (h0 : w ≠ 0) : O.valuation w = 1 := by
  let u : Oˣ :=
    ⟨⟨w, hw⟩, ⟨w⁻¹, hw'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩
  exact O.valuation_unit u

theorem localized_module_valuation_ring_membership {Y : presentation_data_descent_data_frobenius_lifting k K} {O : ValuationSubring K} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.invert_coordinate b)} (hch : ∀ w ∈ Y.invert_coordinate b, w ∈ O)
    (hq : ∀ t : Y.invert_coordinate b, t ∉ q.asIdeal → O.valuation (t : K) = 1) {w : K}
    (hw : w ∈ Y.germ_image_set b q) : w ∈ O := by
  obtain ⟨s, hs, theta_series_eq⟩ := hw
  have hs1 := hq s hs
  have hs0 : (s : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [this]
  refine O.mul_mem _ _ (hch _ theta_series_eq) ?_
  rw [← O.valuation_le_one_iff, map_inv₀, hs1, inv_one]

theorem exists_unit_in_fiber {Y : presentation_data_descent_data_frobenius_lifting k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.invert_coordinate b)}
    {w : K} (hw : w ∈ Y.germ_image_set b q) : ∃ u : K, (u = w ∨ u = w + 1) ∧ u ≠ 0 ∧
      u ∈ Y.germ_image_set b q ∧ u⁻¹ ∈ Y.germ_image_set b q := by
  obtain ⟨s, hs, theta_series_eq⟩ := hw
  have key : ∀ (u : K) (t : Y.invert_coordinate b), (s : K) * u = t → t ∉ q.asIdeal →
      u ≠ 0 ∧ u ∈ Y.germ_image_set b q ∧ u⁻¹ ∈ Y.germ_image_set b q := by
    intro u t hu ht
    have height_of_finite_family_nonneg : (t : K) ≠ 0 := fun h => ht (by
      rw [show t = 0 from Subtype.ext h]
      exact q.asIdeal.zero_mem)
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu
      exact height_of_finite_family_nonneg hu.symm
    refine ⟨hu0, ⟨s, hs, by rw [hu]; exact t.2⟩, ⟨t, ht, ?_⟩⟩
    rw [← hu, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    exact s.2
  let r : Y.invert_coordinate b := ⟨(s : K) * w, theta_series_eq⟩
  by_cases hr : r ∈ q.asIdeal
  · refine ⟨w + 1, Or.inr rfl, key (w + 1) (r + s) (by simp [r, mul_add]) ?_⟩
    intro h
    exact hs (by simpa using q.asIdeal.sub_mem h hr)
  · exact ⟨w, Or.inl rfl, key w r rfl hr⟩

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
