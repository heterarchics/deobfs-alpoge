import Proofs.abelian_variety_heights_2
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.implication_chain_3 (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (height_bounded_symmetric_assembly : theta_abelian_variety_heights.height_bounded_symmetric) : theta_abelian_variety_heights.height_function_property := by
  intro K _ A m c s
  obtain ⟨H, ϑ, t1, -, t2, bound_on_bind_one_pow_height_bound_parameters, -⟩ := s.emb.coefficient_true_branch
  have q := (height_bounded_symmetric_assembly _ _ s.e s.Λ s.u s.emb.base (Fin m) H s.y ⟨ϑ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩).1
  have e : ∀ P, theta_abelian_variety_heights.ht (s.y (theta_abelian_variety_heights.up A P)) = c.conductor_sum P := ((main_result_3_2 K A m c).2.2 s.y s.emb.main_result_3_2).2.2.2.1
  have e1 : ∀ P, (fun n : ℕ => c.conductor_sum (n • P) / (n : ℝ) ^ 2) = fun n : ℕ => (theta_abelian_variety_heights.ht ∘ s.y) (n • theta_abelian_variety_heights.up A P) / (n : ℝ) ^ 2 := fun P => funext fun n =>
    congrArg (· / (n : ℝ) ^ 2) ((e _).symm.trans (congrArg (theta_abelian_variety_heights.ht ∘ s.y) (map_nsmul (theta_abelian_variety_heights.up A) n P)))
  have e2 : ∀ P, theta_abelian_variety_heights.quadratic_limit_function c.conductor_sum P = theta_abelian_variety_heights.quadratic_limit_function (theta_abelian_variety_heights.ht ∘ s.y) (theta_abelian_variety_heights.up A P) := fun P => congrArg (Filter.limUnder Filter.atTop) (e1 P)
  refine ⟨⟨fun a => ?_, fun a => (q.2.1 _).trans_eq (e2 a).symm, fun a b => ?_⟩, e2⟩
  · rw [e1, e2]
    exact q.1 _
  · rw [e2, e2, e2, e2, map_add, map_sub]
    exact q.2.2 _ _
