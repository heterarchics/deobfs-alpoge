import Proofs.det_factorization_monic_poly
import Proofs.separable_det_nonzero
import Proofs.ring_element_decomposition

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem opaque_conclusion_b_chain : conclusion_b_genus_resultant_chain := by
  intro hC hG hF hD h_intro_var_32 h_val_bound_11 g k d hk
  obtain ⟨c₀, hc₀, h_val_bound_11⟩ := h_val_bound_11 k (2 * g) hk
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ : ℂ) two_pos
  refine ⟨c, fun h => hc₀ (by rw [h, zero_pow two_ne_zero] at hc; exact_mod_cast hc.symm), ?_⟩
  intro R _ C φ f h hV hφ hf hm _ hh
  obtain ⟨χ, I, hχ, hI⟩ := torsion_bound_galois_module h_intro_var_32 hV hk hφ hm
  refine ⟨I h, I fun i => f ^ (i : ℕ), fun a i => I (Function.update (fun i => f ^ (i : ℕ)) i (h a)), ?_⟩
  intro ρ φ' f' h' u hφ' hf' hh' hu T hT
  have hV' := ((hC g R C hV).2.2.2.2 ℂ ρ).1
  have hA := hG.1 g _ hV'
  obtain ⟨⟨b, hb⟩, -⟩ := hF _ g k φ' f' hA hk hu.1 hu.2.1
  let e : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), config_element_in_ring _ _⟩
  obtain ⟨M, hM⟩ := hb.equiv_between_generators e
  obtain ⟨N, hN⟩ := hb.equiv_between_generators h'
  obtain ⟨N', hN'⟩ := hb.equiv_between_generators fun i => f' ^ (i : ℕ)
  obtain ⟨c', hc', det_bound_divisibility, hI⟩ := hI ρ φ' b e M hφ' hb (fun _ => rfl) hM
  obtain ⟨D, hD', -, hg⟩ := h_val_bound_11 _ g φ' f' e hA hu.1 hu.2.1 fun a => f_k_weierstrass hC hV' (Nat.le_add_right _ _)
  have house_pow_le_pow_house : ∀ i : Fin k, (f' ^ (i : ℕ)).1 = (f ^ (i : ℕ)).map ρ := fun i => by
    rw [← hahn_series_map_ring_hom_apply_hahn_series_integralize, map_pow, hahn_series_map_ring_hom_apply_hahn_series_integralize, ← hf', Subalgebra.coe_pow]
  have hE := hI _ _ N' (fun i => pow_mem hf _) house_pow_le_pow_house hN'
  refine ⟨?_, fun h0 => matrix_det_nonzero_at_separable hF hA hk hu hN' hT ?_, fun x hx a => ?_⟩
  · rw [(hD _ g k φ' f' hA hk hu.1 hu.2.1).2.1 b h' N T hN, hI h h' N hh hh' hN, eval_mul, eval_C, eval_map]
    have := det_squared_relation_for_eigenvalues hF hD hA hk hu hb hM (hχ.map ρ) hD' det_bound_divisibility hg hT
    rw [← hc] at this
    linear_combination (I h).eval₂ ρ T ^ 2 * this
  · rw [hE, eval_mul, eval_map, h0, mul_zero]
  · have hP : ∀ i, (N'.updateRow i (N a)).det =
        Polynomial.C c' * (I (Function.update (fun i => f ^ (i : ℕ)) i (h a))).map ρ := fun i => by
      refine hI _ (Function.update (fun i => f' ^ (i : ℕ)) i (h' a)) _ (fun j => ?_) (fun j => ?_) fun j => ?_
      all_goals rcases eq_or_ne j i with rfl | hj
      · simpa using hh a
      · simpa [hj] using pow_mem hf _
      · simpa using hh' a
      · simpa only [Function.update_of_ne hj] using house_pow_le_pow_house j
      · simpa using hN a
      · simpa only [Function.update_of_ne hj, Matrix.updateRow_ne hj] using hN' j
    have := congrArg x (aeval_det_row_expansion hN' (hN a))
    rw [eval_aeval_sum_identity hx, map_mul, alg_hom_aeval_eval_discriminant_fiber_algebra, show x φ' = T from hx, hE] at this
    simp only [hP, eval_mul, eval_C, eval_map, map_pow, mul_assoc, ← Finset.mul_sum] at this
    exact mul_left_cancel₀ hc' this

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
