import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace prod_erase_reindex

theorem prod_erase_equiv_reindex {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → dual_algebraic_closure_Q) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end prod_erase_reindex

theorem galois_transfer_main_proof : prod_erase_reindex := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη h_eta_in_span
  have rt_result := hRT F K n C X s N b hP
  have h_intro_var_49 : C.is_fixed F (η * minimal_poly_product X b) := fun γ h => by rw [map_mul, h_eta_in_span γ h, rt_result.1 γ h]
  have hIs : trace_via_adjoin_simple X (η * minimal_poly_product X b) := (V.traceForm dual_algebraic_closure_Q K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.upper_range_set_is_closed γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have is_unit_preserved_under_ring_map := rt_result.2 _ h_intro_var_49 hIs γ
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ c, γ ((sqrt_eight_lambda_eta X (η * minimal_poly_product X b)).eval c) = (sqrt_eight_lambda_eta X (η * minimal_poly_product X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← is_unit_preserved_under_ring_map]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold prod_mk_2
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, homogeneous_form_eval_diophantine_approximation_main_2, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact prod_erase_reindex.prod_erase_equiv_reindex e (fun j => b (τ i) - b j) i

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
