module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

namespace dual_kaehler_differential_transfer

theorem hasse_derivative_map_commutes {K F : Type} [Field K] [Field F] [Algebra dual_algebraic_closure_Q K] [Algebra dual_algebraic_closure_Q F] (ι : K →ₐ[dual_algebraic_closure_Q] F)
    {n : ℕ} (z : K) (c y : Fin n → K)
    (h : KaehlerDifferential.D dual_algebraic_closure_Q K z = ∑ l, c l • KaehlerDifferential.D dual_algebraic_closure_Q K (y l)) :
    KaehlerDifferential.D dual_algebraic_closure_Q F (ι z) = ∑ l, ι (c l) • KaehlerDifferential.D dual_algebraic_closure_Q F (ι (y l)) := by
  letI : Algebra K F := ι.toRingHom.toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q K F := IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  have := congrArg (KaehlerDifferential.map dual_algebraic_closure_Q dual_algebraic_closure_Q K F) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at this
  refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact (algebraMap_smul F (c l) _).symm

end dual_kaehler_differential_transfer

open dual_kaehler_differential_transfer in
public theorem dual_product_form_multiplicativity_dual_space_heights_2 : dual_prop_implication_c := by
  intro hB _ J _ E _ _ F _ _ i g G e φ ψ x f hx group_convolution_form
  classical
  have hD : ∀ j, ∃ D : Fin g → Derivation dual_algebraic_closure_Q (E j) (E j), ∀ z,
      KaehlerDifferential.D dual_algebraic_closure_Q (E j) z = ∑ l, D l z • KaehlerDifferential.D dual_algebraic_closure_Q (E j) (x j l) :=
    fun j => ((hB dual_algebraic_closure_Q (E j) g (x j)).2.2 (hx j)).2.2
  choose D hD using hD
  let a : ∀ j, Matrix (Fin g) (Fin g) (E j) := fun j k l => D j l (f j k)
  have hφ : ∀ j, φ j = ψ j * (a j).det := by
    intro j
    have h1 := (hB dual_algebraic_closure_Q (E j) g (x j)).1 (ψ j) (f j) (a j) (fun k => hD j (f j k))
    obtain ⟨c, -, hu⟩ := ((hB dual_algebraic_closure_Q (E j) g (x j)).2.2 (hx j)).1 (eval_2 dual_algebraic_closure_Q (φ j) (x j))
    rw [hu (φ j) rfl, hu (ψ j * (a j).det) (by rw [group_convolution_form j, h1])]
  let B : J → Matrix (Fin g) (Fin g) F := fun j => (i j).toRingHom.mapMatrix (a j)
  let σ : Fin G ≃ Fin g × J := e.trans (Equiv.prodComm _ _)
  let x'' : J × Fin g → F := fun q => i q.1 (x q.1 q.2)
  let f'' : J × Fin g → F := fun q => i q.1 (f q.1 q.2)
  let A : Matrix (Fin G) (Fin G) F := (Matrix.blockDiagonal B).submatrix σ σ
  have key : ∀ q : J × Fin g, KaehlerDifferential.D dual_algebraic_closure_Q F (f'' q) =
      ∑ l, B q.1 q.2 l • KaehlerDifferential.D dual_algebraic_closure_Q F (x'' (q.1, l)) := fun q =>
    hasse_derivative_map_commutes (i q.1) (f q.1 q.2) (a q.1 q.2) (x q.1) (hD q.1 (f q.1 q.2))
  have hrel : ∀ n, KaehlerDifferential.D dual_algebraic_closure_Q F (f'' (e n)) =
      ∑ m, A n m • KaehlerDifferential.D dual_algebraic_closure_Q F (x'' (e m)) := by
    intro n
    have h1 : ∑ m, A n m • KaehlerDifferential.D dual_algebraic_closure_Q F (x'' (e m)) =
        ∑ p : Fin g × J, Matrix.blockDiagonal B (σ n) p • KaehlerDifferential.D dual_algebraic_closure_Q F (x'' (p.2, p.1)) :=
      Fintype.sum_equiv σ _ _ fun m => rfl
    rw [h1, Fintype.sum_prod_type, key]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.blockDiagonal_apply, ite_smul, zero_smul, σ, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have det_bound_divisibility : A.det = ∏ j, i j (a j).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    exact Finset.prod_congr rfl fun j _ => ((i j).toRingHom.map_det (a j)).symm
  have hF := (hB dual_algebraic_closure_Q F G fun n => x'' (e n)).1 (∏ j, i j (ψ j)) (fun n => f'' (e n)) A hrel
  change eval_2 dual_algebraic_closure_Q (∏ j, i j (φ j)) (fun n => x'' (e n)) = eval_2 dual_algebraic_closure_Q (∏ j, i j (ψ j)) fun n => f'' (e n)
  rw [hF, det_bound_divisibility, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [hφ j, map_mul]

end bounded_height_framework_2.gaussian_theta_transformations.Dual
