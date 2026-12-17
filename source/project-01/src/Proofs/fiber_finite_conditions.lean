import Proofs.span_submodule_heights
set_option autoImplicit false

open Module in
theorem theta_abelian_variety_heights.P.combined_construction_2.index_type_constructor (he : theta_abelian_variety_heights.height_logheight_formula) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (mod : theta_abelian_variety_heights.exists_reduction_family) (main_result_54 : theta_abelian_variety_heights.approximation_height_bound_theta_abelian_variety_heights) :
    induction_on_setup fun k _ _ x _ => {a | CompatibleResidueMapClass k (x a) ∧ quadratic_limit_function (ht ∘ x) a = 0}.Finite := by
  intro ι T D _ _ _ k R β x ξ τ M
  obtain ⟨L, G, eq, -, -⟩ := mod ι T D k R β x ξ τ M
  have u := (main_result_54 ι T D k R β x ξ τ M L G eq).2
  generalize (iterated_power_tower_bounded_height_finiteness 3 R : ℝ) * (ht (co L G) + 1) = U at u
  have := M.fd
  have : NumberField k := {}
  have d0 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f := Set.Finite.pi' fun _ : ι => NumberField.finite_setOfPred_logHeight₁_le k (U * finrank ℚ k)
  have ex : ∀ a, CompatibleResidueMapClass k (x a) ∧ quadratic_limit_function (ht ∘ x) a = 0 → ∃ y : ι → k, sieve_parameter_conditions (x a) (fun i => y i) ∧ ∀ i, Height.logHeight₁ (y i) ≤ U * finrank ℚ k := by
    rintro a ⟨⟨y, m, c, c0, hc⟩, q⟩
    obtain ⟨j, ring_int_embedding⟩ := Function.ne_iff.1 (eq.box_set.ne a)
    have residual_vector : y j ≠ 0 := fun z => ring_int_embedding (by rw [hc]; simp [z])
    have p : sieve_parameter_conditions (x a) fun i => y i / y j := ⟨c * y j, mul_ne_zero c0 residual_vector, funext fun i => by
      rw [hc]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
    refine ⟨fun i => ⟨_, div_mem (m i) (m j)⟩, p, fun i => ?_⟩
    rw [Height.logHeight₁_eq_logHeight, ← div_le_iff₀ d0, ← he _ k (algebraMap k Q)]
    refine ((hk ι (Fin 2) (fun i => y i / y j) _).2.2.2.2.2.1 fun l => .inr ?_).trans (((hk ι ι _ 0).2.1 _ p).ge.trans (by simpa [q] using u a))
    fin_cases l
    exacts [⟨i, 1, .one, by simp⟩, ⟨j, 1, .one, by simp [residual_vector]⟩]
  choose! y hy using ex
  refine Set.Finite.of_injOn (f := y) (t := {g | ∀ i, Height.logHeight₁ (g i) ≤ U * finrank ℚ k}) (fun a m => (hy a m).2)
    (fun a m b n q => M.inj a b ?_) f
  obtain ⟨c, c0, hc⟩ := (hy a m).1
  obtain ⟨c', c1, hc'⟩ := (hy b n).1
  exact ⟨c / c', div_ne_zero c0 c1, by rw [hc, hc', q, smul_smul, div_mul_cancel₀ _ c1]⟩
