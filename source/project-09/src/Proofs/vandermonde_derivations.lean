import Proofs.ideal_sheaf_implication_chain
import Proofs.algebraic_valuation_bound
import Proofs.kaehler_differential_basis

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation

namespace derivations_vandermonde

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem exists_nonzero_vandermonde_det {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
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

def kernel_intermediate_field_kernel_intermediate_field_3 (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem derivation_vanishes_on_adjoin_top {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ kernel_intermediate_field_kernel_intermediate_field_3 E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem dual_derivations_linearly_independent_derivations_vandermonde (Y : generating_tuple_data k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (derivation_extension_main_multivariable_approximation Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hypothesis_name : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, derivation_extension_main_multivariable_approximation] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using hypothesis_name 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have he_apply : ∀ z, E z = 0 :=
    derivation_vanishes_on_adjoin_top Y.x Y.adjoin_eq_top_2 E fun i => by simpa [hE, h0] using hypothesis_name i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := he_apply (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def embed_matrix_with_identity (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem det_of_embedded_matrix (T : Matrix (Fin n) (Fin n) K) : (embed_matrix_with_identity T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [embed_matrix_with_identity, Matrix.submatrix]
  rfl

theorem vandermonde_det_change_of_basis {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    reindexed_matrix_det (derivation_extension_main_multivariable_approximation x D') α = T.det * reindexed_matrix_det (derivation_extension_main_multivariable_approximation x D) α := by
  have h_matrix_def_2 : (Matrix.of fun a b => derivation_extension_main_multivariable_approximation x D' a (α b)) =
      embed_matrix_with_identity T * Matrix.of fun a b => derivation_extension_main_multivariable_approximation x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, embed_matrix_with_identity, derivation_extension_main_multivariable_approximation]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, embed_matrix_with_identity, derivation_extension_main_multivariable_approximation, hT]
  rw [reindexed_matrix_det, reindexed_matrix_det, h_matrix_def_2, Matrix.det_mul, det_of_embedded_matrix]

end derivations_vandermonde

open derivations_vandermonde

theorem main_result : spanning_to_transcendence_data_implication := by
  intro h_shift_integrality k K _ _ _ _ n Y hK
  classical
  obtain ⟨h_k_witness, xi_ne_zero⟩ := hK
  obtain ⟨norm_quotient_bound, hD0⟩ := dual_derivations_exist_ideal_sheaf_smooth_resolution xi_ne_zero
  obtain ⟨α0, hα0⟩ := exists_nonzero_vandermonde_det _ (dual_derivations_linearly_independent_derivations_vandermonde Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * reindexed_matrix_det (derivation_extension_main_multivariable_approximation Y.x norm_quotient_bound) p.2
  have norm_nonneg_z : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.adjoin_eq_top_2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, h_deformation, zeta_nonneg, hbasis, hdom⟩ := h_shift_integrality k K _ n z (0, α0) ⟨h_k_witness, xi_ne_zero⟩ norm_nonneg_z hadj
  obtain ⟨D, hD⟩ := dual_derivations_exist_ideal_sheaf_smooth_resolution hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => norm_quotient_bound j (ζ m.succ / ζ 0)
  have hT : ∀ j w, norm_quotient_bound j w = ∑ m, T j m * D m w := fun j w => derivation_expansion_main_multivariable_approximation hbasis hD (norm_quotient_bound j) w
  have det_bound_divisibility : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_k_witness j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_det_formula := vandermonde_det_change_of_basis Y.x D norm_quotient_bound T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h_deformation i)
  have complex_sign_to_zmod2 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero zeta_nonneg det_bound_divisibility, ?_, ?_⟩
  · intro i
    rw [complex_sign_to_zmod2, ← hc i]
    simp only [swap_properties, z, h_det_formula, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).le_mul_left_mono (T.det)⁻¹
    simp only [z, h_det_formula] at h
    convert h using 1
    · funext i
      exact complex_sign_to_zmod2 i
    · field_simp

end bounded_height_framework.main_multivariable_approximation
