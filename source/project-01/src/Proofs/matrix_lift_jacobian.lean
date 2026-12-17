import Proofs.diophantine_axiom_framework
import Proofs.matrix_substituted_polynomial

set_option autoImplicit false

noncomputable section

open MvPolynomial
open derivation_frame_existence (pair_to_matrix eval_matrix_of_X_gives_matrix)

namespace ideal_saturation_main_theorems
namespace matrix_lift_to_mv_polynomial
variable {s N : ℕ} {R : Type} [CommRing R]

def det_nonzero_adjoin (F : approximate_eigen_valuation s N R) : approximate_eigen_valuation s N (MvPolynomial (Fin N × Fin N) R) := matrix_substitution_polynomial (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)

theorem eval_map_C_id (x : Fin N × Fin N → R) (F : approximate_eigen_valuation s N R) : map (eval x) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = F := by
  rw [map_map, show (eval x).comp (C : R →+* MvPolynomial (Fin N × Fin N) R) = RingHom.id R from RingHom.ext fun a => eval_C a, map_id]

theorem ev (pointwise_subset_of_family_eq : polynomial_action_properties) (x : Fin N × Fin N → R) (F : approximate_eigen_valuation s N R) : map (eval x) (det_nonzero_adjoin F) = matrix_substitution_polynomial (pair_to_matrix x) F := by
  have h := ((pointwise_subset_of_family_eq s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.1 R (eval x)).1 (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  rw [eval_matrix_of_X_gives_matrix, eval_map_C_id] at h
  exact h

theorem pderiv_lift_coeff (pointwise_subset_of_family_eq : polynomial_action_properties) (F : approximate_eigen_valuation s N R) (r : Fin N × Fin N) (α : tree_node_tree_pullback_submodule s N →₀ ℕ) :
    pderiv r ((det_nonzero_adjoin F).coeff α) = (∑ l, X (l, r.2) * det_nonzero_adjoin (pderiv (l, r.1) F)).coeff α := by
  classical
  have h1 := ((pointwise_subset_of_family_eq s N (MvPolynomial (Fin N × Fin N) R) (det_nonzero_adjoin F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (pointwise_subset_of_family_eq s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : derivation_coefficient_map_ideal_saturation_main_theorems (pderiv r : Derivation R (MvPolynomial (Fin N × Fin N) R) (MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  have h5 : matrix_substitution_polynomial (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (0 : approximate_eigen_valuation s N (MvPolynomial (Fin N × Fin N) R)) = 0 := by
    unfold matrix_substitution_polynomial
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold det_nonzero_adjoin
  rw [h4]
  refine congrArg (fun G : approximate_eigen_valuation s N (MvPolynomial (Fin N × Fin N) R) => G.coeff α) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 r.2) = 1 := pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 j) = 0 := pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) i j) = 0 := pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem psi_alpha (pointwise_subset_of_family_eq : polynomial_action_properties) (F : approximate_eigen_valuation s N R) (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) (x : Fin N × Fin N → R) :
    eval x ((pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)).det * (jacobian_coefficient_matrix I (det_nonzero_adjoin F)).det) = (pair_to_matrix x).det * (jacobian_coefficient_matrix I (matrix_substitution_polynomial (pair_to_matrix x) F)).det := by
  have h := ((pointwise_subset_of_family_eq s N (MvPolynomial (Fin N × Fin N) R) (det_nonzero_adjoin F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [ev pointwise_subset_of_family_eq] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, eval_matrix_of_X_gives_matrix, h]

theorem to_matrix (pointwise_subset_of_family_eq : polynomial_action_properties) (F : approximate_eigen_valuation s N R) (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) (x : Fin N × Fin N → R) (hx : pair_to_matrix x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((det_nonzero_adjoin F).coeff (I q))).det = (jacobian_coefficient_matrix I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((det_nonzero_adjoin F).coeff (I q))) = (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)
  rw [pderiv_lift_coeff pointwise_subset_of_family_eq, ← coeff_map, map_sum]
  refine congrArg (fun G : approximate_eigen_valuation s N R => G.coeff (I q)) (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, map_X, ev pointwise_subset_of_family_eq, hx, (pointwise_subset_of_family_eq s N R (pderiv (l, r.1) F)).1]

end matrix_lift_to_mv_polynomial
open matrix_lift_to_mv_polynomial

theorem lift_implies_derivation_frame_existence : polynomial_action_properties → derivation_frame_existence.Lift → valuation_reduction := by
  intro pointwise_subset_of_family_eq li s N c d k L _ _ _ _ _ O F hO hG
  classical
  obtain ⟨F₀, rfl, -, I, hu⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  let x₀ : Fin N × Fin N → O := fun r => (1 : Matrix (Fin N) (Fin N) O) r.1 r.2
  have hx₀ : pair_to_matrix x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin N × Fin N) (fun q => (det_nonzero_adjoin F₀).coeff (I q))
    ((pair_to_matrix (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) O)).det * (jacobian_coefficient_matrix I (det_nonzero_adjoin F₀)).det) x₀ (by
      rw [map_mul, psi_alpha pointwise_subset_of_family_eq, to_matrix pointwise_subset_of_family_eq F₀ I x₀ hx₀, hx₀, (pointwise_subset_of_family_eq s N O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [psi_alpha pointwise_subset_of_family_eq] at hx2
  have h1 : IsUnit (pair_to_matrix x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (jacobian_coefficient_matrix I (matrix_substitution_polynomial (pair_to_matrix x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin N) O := Matrix.GeneralLinearGroup.mk'' (pair_to_matrix x) h1
  let g : GL (Fin N) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (pair_to_matrix x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : matrix_substitution_polynomial g.val (map O.subtype F₀) = map O.subtype (matrix_substitution_polynomial (pair_to_matrix x) F₀) := by
    rw [hg]
    exact (((pointwise_subset_of_family_eq s N O F₀).2.2.2.2.2.1 L O.subtype).1 (pair_to_matrix x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (pair_to_matrix x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← ev pointwise_subset_of_family_eq, coeff_map, ← hc]
    rfl
  · rw [hsub, ((pointwise_subset_of_family_eq s N O (matrix_substitution_polynomial (pair_to_matrix x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end ideal_saturation_main_theorems
