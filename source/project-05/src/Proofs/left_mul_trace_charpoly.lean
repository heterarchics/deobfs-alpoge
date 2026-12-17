module
public import Proofs.lagrange_interpolation_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial

variable {B : Type} [CommRing B] {m : B[X]}

def left_mul_matrix_adjoin_root (hm : m.Monic) (a : B[X]) :
    Matrix (Fin (AdjoinRoot.powerBasis' hm).dim) (Fin (AdjoinRoot.powerBasis' hm).dim) B :=
  Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk m a)

theorem left_mul_matrix_divisibility (hm : m.Monic) (a : B[X]) (k : Fin (AdjoinRoot.powerBasis' hm).dim) :
    m ∣ a * X ^ (k : ℕ) - ∑ j, C (left_mul_matrix_adjoin_root hm a j k) * X ^ (j : ℕ) := by
  have hb : ∀ i, (AdjoinRoot.powerBasis' hm).basis i = AdjoinRoot.root m ^ (i : ℕ) := fun i => by
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero, map_sum, map_mul (AdjoinRoot.mk m), map_pow (AdjoinRoot.mk m),
    AdjoinRoot.mk_X, ← hb k,
    ← (AdjoinRoot.powerBasis' hm).basis.sum_repr (AdjoinRoot.mk m a * (AdjoinRoot.powerBasis' hm).basis k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [left_mul_matrix_adjoin_root, Algebra.leftMulMatrix_eq_repr_mul, map_mul (AdjoinRoot.mk m), map_pow (AdjoinRoot.mk m),
    AdjoinRoot.mk_X, AdjoinRoot.mk_C, hb j, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

theorem charpoly_comp_divisibility (hm : m.Monic) (a : B[X]) : m ∣ (left_mul_matrix_adjoin_root hm a).charpoly.comp a := by
  have h : Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis
      (aeval (AdjoinRoot.mk m a) (left_mul_matrix_adjoin_root hm a).charpoly) = 0 := by
    rw [← aeval_algHom_apply]; exact Matrix.aeval_self_charpoly _
  have h' := Algebra.leftMulMatrix_injective _ (h.trans (map_zero _).symm)
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq]
  exact h'

theorem is_coprime_via_comp_unit {g : B[X]} (a : B[X]) (hg : m ∣ g.comp a) {R : Type} [CommRing R]
    (χ : B →+* R) (hu : IsUnit (χ (g.coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  obtain ⟨q, hq⟩ := hg
  obtain ⟨h, hh⟩ : X ∣ g - C (g.coeff 0) := X_dvd_sub_C
  have hc := congrArg (fun p => p.comp a) hh
  simp only [sub_comp, C_comp, mul_comp, X_comp] at hc
  have key : C (g.coeff 0) = m * q - a * h.comp a := by linear_combination hq - hc
  have hk := congrArg (Polynomial.map χ) key
  simp only [Polynomial.map_C, Polynomial.map_sub, Polynomial.map_mul] at hk
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hk
  have hC : C ((u⁻¹ : Rˣ) : R) * C (u : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  refine ⟨C ((u⁻¹ : Rˣ) : R) * q.map χ, -(C ((u⁻¹ : Rˣ) : R) * (h.comp a).map χ), ?_⟩
  linear_combination (-C ((u⁻¹ : Rˣ) : R)) * hk + hC

theorem vandermonde_conjugacy_trace_charpoly {K : Type} [Field K] {d : ℕ} (v w : Fin d → K)
    (boolean_component_weight : Function.Injective v) (M : Matrix (Fin d) (Fin d) K)
    (h : Matrix.vandermonde v * M = Matrix.diagonal w * Matrix.vandermonde v) :
    M.trace = ∑ k, w k ∧ M.charpoly = ∏ k, (X - C (w k)) := by
  have hV : IsUnit (Matrix.vandermonde v).det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 boolean_component_weight)
  have hM : M = (Matrix.vandermonde v)⁻¹ * (Matrix.diagonal w * Matrix.vandermonde v) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul]
  have hD : Matrix.diagonal w * Matrix.vandermonde v * (Matrix.vandermonde v)⁻¹ = Matrix.diagonal w := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
  constructor
  · rw [hM, Matrix.trace_mul_comm, hD, Matrix.trace_diagonal]
  · rw [hM, Matrix.charpoly_mul_comm, hD, Matrix.charpoly_diagonal]

theorem trace_charpoly_via_roots (hm : m.Monic) (a : B[X]) {K : Type} [Field K] (φ : B →+* K)
    (v : Fin (AdjoinRoot.powerBasis' hm).dim → K) (boolean_component_weight : Function.Injective v)
    (bounded_integral_power_and_root : ∀ k, m.eval₂ φ (v k) = 0) :
    φ (left_mul_matrix_adjoin_root hm a).trace = ∑ k, a.eval₂ φ (v k) ∧
      (left_mul_matrix_adjoin_root hm a).charpoly.map φ = ∏ k, (X - C (a.eval₂ φ (v k))) := by
  have h_cvx_f_in_m0 : Matrix.vandermonde v * (left_mul_matrix_adjoin_root hm a).map φ =
      Matrix.diagonal (fun k => a.eval₂ φ (v k)) * Matrix.vandermonde v := by
    ext k l
    obtain ⟨q, hq⟩ := left_mul_matrix_divisibility hm a l
    have hk := congrArg (Polynomial.eval₂ φ (v k)) hq
    simp only [eval₂_mul, eval₂_sub, eval₂_finset_sum, eval₂_C, eval₂_X_pow, bounded_integral_power_and_root, zero_mul, sub_eq_zero] at hk
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply, Matrix.map_apply]
    rw [hk]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨pred_trace, hch⟩ := vandermonde_conjugacy_trace_charpoly v _ boolean_component_weight _ h_cvx_f_in_m0
  refine ⟨?_, by rw [← Matrix.charpoly_map, hch]⟩
  rw [← pred_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

theorem trace_charpoly_eval_split (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R]
    (χ : B →+* R) {ι : Type} [Fintype ι] (ρ : ι → R) (hρ : Function.Injective ρ)
    (hs : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (left_mul_matrix_adjoin_root hm a).trace = ∑ i, a.eval₂ χ (ρ i) ∧
      (left_mul_matrix_adjoin_root hm a).charpoly.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  have hcard : Fintype.card ι = (AdjoinRoot.powerBasis' hm).dim := by
    have h1 := congrArg natDegree hs
    rw [hm.natDegree_map, natDegree_finset_prod_X_sub_C_eq_card] at h1
    rw [AdjoinRoot.powerBasis'_dim, h1, Finset.card_univ]
  obtain ⟨e⟩ : Nonempty (Fin (AdjoinRoot.powerBasis' hm).dim ≃ ι) := ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have bounded_integral_power_and_root : ∀ k, m.eval₂ ((algebraMap R (FractionRing R)).comp χ) (algebraMap R _ (ρ (e k))) = 0 := by
    intro k
    rw [← eval₂_map, hs]
    simp only [eval₂_finset_prod, eval₂_sub, eval₂_X, eval₂_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (e k)) (sub_self _)
  obtain ⟨pred_trace, hch⟩ := trace_charpoly_via_roots hm a ((algebraMap R (FractionRing R)).comp χ)
    (fun k => algebraMap R _ (ρ (e k))) (fun k l h => e.injective (hρ (hinj h))) bounded_integral_power_and_root
  have hw : ∀ k, a.eval₂ ((algebraMap R (FractionRing R)).comp χ) (algebraMap R _ (ρ (e k))) =
      algebraMap R (FractionRing R) (a.eval₂ χ (ρ (e k))) := fun k => (hom_eval₂ a χ _ _).symm
  simp only [hw] at pred_trace hch
  constructor
  · apply hinj
    change ((algebraMap R (FractionRing R)).comp χ) (left_mul_matrix_adjoin_root hm a).trace = _
    rw [pred_trace, map_sum]
    exact e.sum_comp fun i => algebraMap R (FractionRing R) (a.eval₂ χ (ρ i))
  · apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_map, hch, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact e.prod_comp fun i => X - C (algebraMap R (FractionRing R) (a.eval₂ χ (ρ i)))

theorem local_factorization_property_local_embedding_approximation_3 : local_factorization_property_local_embedding_approximation_2 := by
  intro B _ m a hm
  refine ⟨(left_mul_matrix_adjoin_root hm a).trace, (left_mul_matrix_adjoin_root hm a).charpoly, ?_, ?_,
    fun R _ χ hu => is_coprime_via_comp_unit a (charpoly_comp_divisibility hm a) χ hu⟩
  · rcases subsingleton_or_nontrivial B with hB | hB
    · rw [natDegree_of_subsingleton]; exact Nat.zero_le _
    · exact ((Matrix.charpoly_natDegree_eq_dim _).trans (by rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim])).le
  · intro R _ _ χ ι _ ρ hρ hs
    exact trace_charpoly_eval_split hm a χ ρ hρ hs

end bounded_height_framework.height_bound_implications.Loc
