module
public import Proofs.derivation_constant_coeff
public import Proofs.wronskian_determinant
public import Proofs.mv_polynomial_l1_norm_2
public import Proofs.height_bound_degree_split
public import Proofs.derivation_basis_jacobian
public import Proofs.double_exponential_growth_bounds
public import Proofs.aeval_option_substitution
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_rename_elim {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y n_dim = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim n_dim witt_index_inr_inr_inr_inl) q) =
      aeval (y ∘ witt_index_inr_inr_inr_inl) (eval_poly_ring_hom θ q) := by
  rw [aeval_rename,
    aeval_option_elimination θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim n_dim witt_index_inr_inr_inr_inl) hy]
  rfl

private theorem degree_bound_inequality_schmidt_bunnell_jacobian {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m := by
      unfold algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem main_approximation_theorem_schmidt_bunnell_jacobian {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {w_type : Type} [Fintype w_type] {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ)
    (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι)
    (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (linear_term_eq : x n_dim = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (Z : number_field_data_structure_derivations_and_power_series_independence k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_ev_and_height_bound : Z.o = o) (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l)))
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (schmidt_subspace_conditions : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, bounded_height_number_field_structure (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w schmidt_subspace_conditions * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) (P I)) ∧
      (∀ I, e (Z.reindexed_matrix_det (fun a i => Z.submodule_2 ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w schmidt_subspace_conditions) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x schmidt_subspace_conditions ^ Z.n * wronskian_determinant_schmidt_bunnell_jacobian ω z o (pderiv_constant_coeff w) witt_index_inr_inr_inr_inl ν I := by
  classical
  have place_log_norm_eq := hD.r_plus_one_le_g
  choose q hqb hq using hD.every_omega_c_is_represented
  have h_w_eq_theta : w n_dim = algebraMap k (MvPowerSeries T F) θ := by
    rw [wt_eq_prod_formula, linear_term_eq, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have h_aeval_eq_submodule : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim n_dim witt_index_inr_inr_inr_inl) (q a o l)) =
      aeval (fun l' => w (witt_index_inr_inr_inr_inl l')) (ω.c a o l) := fun a l => by
    have h := aeval_rename_elim θ witt_index_inr_inr_inr_inl n_dim w h_w_eq_theta (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim n_dim witt_index_inr_inr_inr_inl) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [aeval_rename_elim θ witt_index_inr_inr_inr_inl n_dim x linear_term_eq, hq, show x ∘ witt_index_inr_inr_inr_inl = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim n_dim witt_index_inr_inr_inr_inl) (q (I i) o l) * N (ν s) (witt_index_inr_inr_inr_inl l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, bounded_height_number_field_structure (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := bounded_height_number_field_structure.growth_bound_finset_sum Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        bounded_height_number_field_structure.mul (bounded_height_number_field_structure.mono hgm
          (bounded_height_number_field_structure.rename (fun o' : Option (Fin (r + 1)) => o'.elim n_dim witt_index_inr_inr_inr_inl) (hqb (I i) o l)))
          (hN (ν s) (witt_index_inr_inr_inr_inl l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact bounded_height_number_field_structure.mono (by omega) hsum
    have det_bound_divisibility := bounded_height_number_field_structure.det (Q I) hentry
    rw [Fintype.card_fin] at det_bound_divisibility
    exact bounded_height_number_field_structure.mono (degree_bound_inequality_schmidt_bunnell_jacobian hn) det_bound_divisibility
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w schmidt_subspace_conditions) * e (Z.submodule_2 ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [derivative_commutes_with_alg_hom Z ω e (fun l => w (witt_index_inr_inr_inr_inl l)) h_e_on_witt_generators ν h_z_eq_eval, h_ev_and_height_bound, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, h_aeval_eq_submodule]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.submodule_2 ω (I i) (Z.D s)))
      (A (aeval w schmidt_subspace_conditions))
    rw [Fintype.card_fin] at hs
    rw [show Z.reindexed_matrix_det (fun a i => Z.submodule_2 ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.submodule_2 ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * pderiv_constant_coeff w (ν s) (witt_index_inr_inr_inr_inl l)) (aeval x schmidt_subspace_conditions)
    rw [Fintype.card_fin] at hs
    rw [wronskian_determinant_schmidt_bunnell_jacobian, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← derivative_cc_product_identity x w hw0 schmidt_subspace_conditions _ (ν s) (witt_index_inr_inr_inr_inl l) (hDN _ _)]
    ring

end valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
