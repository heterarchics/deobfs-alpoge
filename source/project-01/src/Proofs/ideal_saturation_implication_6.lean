import Proofs.irreducibility_framework
import Proofs.galois_valuation_independence
import Proofs.valuation_subring_dual_basis
import Proofs.valuation_subring_extension_4

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open derivation_frame_existence sum_product_exchange_nonvanishing polynomial_structure_invariance
theorem implication_to_ideal_saturation_main_theorems : auxiliary_data_spectral_sl2_analytic → prop_descent_to_base_field := by
  intro o k K _ _ _ _ p m τ π pi_ne_zero_3
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨I₀, h₀⟩ := Function.ne_iff.1 pi_ne_zero_3
  obtain ⟨J, _, σ, r, hy, n0⟩ := conj (K := K) π h₀
  choose y hy using hy
  obtain ⟨j₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n0
  refine ⟨(r + 1) * m, fun I => y fun ν s => I (finProdFinEquiv (ν, s)), fun z => n0 ?_, fun O Z h => ?_⟩
  · have := congrArg (algebraMap K (AlgebraicClosure K)) (congrFun z fun x => I₀ (finProdFinEquiv.symm x).2)
    rw [hy, Pi.zero_apply, map_zero] at this
    simpa only [Equiv.symm_apply_apply, Fin.prod_const] using this
  obtain ⟨h_valuation_subring_6, e₀⟩ := p_adic_quotient_completion.ext (L := AlgebraicClosure K) O
  have c : ∀ j, (h_valuation_subring_6.comap (σ j : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun j => by
    rw [← e₀]
    ext x
    show σ j (algebraMap K _ x) ∈ h_valuation_subring_6 ↔ algebraMap K _ x ∈ h_valuation_subring_6
    rw [AlgHom.commutes]
  choose q z d M M' hz hd hD inv hs using fun j => h _ (c j)
  obtain ⟨n, e, t, h1, h2⟩ := sum_product_exchange_nonvanishing.extend_derivations_to_adjoin j₀ O _ q (fun i => ev k (z i.1 i.2) (z i.1 i.2)) (fun a => ev k (τ a) 1) d M M'
    (fun j x hx => ValuationSubring.mem_comap.1 ((c j).ge hx)) inv hd (fun D j b => by
      obtain ⟨D', e⟩ := ((o.derivation_axioms_2 k (AlgebraicClosure K)).2.2 K).1 D
      simpa only [ev_eq_z, e, div_one, map_div₀] using hD j D' b) (integrality_gluing O _)
  choose w hw embed_torsion using h2
  have key : ∀ j i (I : Fin m → Fin n), algebraMap K _ (one_2 τ i) * rel_prod_x π (fun s a => algebraMap K _ (t a (I s))) ∈
      h_valuation_subring_6.comap (σ j : AlgebraicClosure K →+* AlgebraicClosure K) := fun j i I => by
    simp only [embed_torsion j, rel_prod_x]
    rw [sum_product_exchange_identity π (fun s => w j (I s)) (M' j), Finset.mul_sum]
    exact sum_mem fun B _ => mul_left_comm (G := AlgebraicClosure K) _ _ _ ▸ mul_mem (prod_mem fun s _ => hw j _ _) (hs j i B)
  refine ⟨n, fun l => z (e l).1 (e l).2, t, fun l => hz _ _, fun D a => (div_one _).symm.trans (h1 D a), fun i I => ?_⟩
  have v : algebraMap K (AlgebraicClosure K) (one_2 τ i * rel_prod_x (fun I => y fun ν s => I (finProdFinEquiv (ν, s))) fun s a => t a (I s)) =
      ∑ j, σ j (algebraMap K _ (one_2 τ i) * rel_prod_x (fun I => ∏ ν, π fun s => I (finProdFinEquiv (ν, s))) fun s a => algebraMap K _ (t a (I s))) := by
    simp only [rel_prod_x, map_mul, map_sum, hy, ← map_prod (algebraMap K (AlgebraicClosure K)), AlgHom.commutes, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← e₀, ValuationSubring.mem_comap, v]
  refine sum_mem fun j _ => (ValuationSubring.mem_comap (f := (σ j : AlgebraicClosure K →+* AlgebraicClosure K))).1 ?_
  rw [rel_prod_x, fin_prod_sum_exchange π fun s a => algebraMap K _ (t a (I s)), Fin.prod_univ_succ, ← mul_assoc]
  refine mul_mem (key j i _) (prod_mem fun ν _ => ?_)
  have := key j 0 fun s => I (finProdFinEquiv (ν.succ, s))
  rwa [show one_2 τ 0 = 1 from rfl, map_one, one_mul] at this
end ideal_saturation_main_theorems
