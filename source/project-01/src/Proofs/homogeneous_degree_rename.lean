import Proofs.homogeneous_dependence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425
open reduction_valuation_roth (ratio_in_field)
variable {κ : Type} [Field κ]

theorem homogeneous_rename_degree {A : hermitian_complex_structure κ 2} {m : ℕ} (h : A.IsHomogeneous m) : weighted_homogeneous_approximation_germ_main (rename Sum.inl A) (m, 0) := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
theorem no_such_function_on_set {f : homogeneous_injective_system κ 2} {Y : Set (zero_counting_open_domain → κ)} (h : valuation_span_bounds f) (hd : eval_separating_set Y) (hf : linear_dependence_dichotomy f Y) : False := by
  obtain ⟨l, m, A, ψ, integral_operator_analytic, d2, hA, li, h⟩ := h
  have ev : ∀ (y : Fin 3 → κ) (s : Fin 2 → κ), isometry_structure {X (.inr 1) * rename Sum.inl (A 0) - X (.inr 0) * rename Sum.inl (A 1)} y s ↔
      s 1 * eval y (A 0) - s 0 * eval y (A 1) = 0 := fun y s => by
    simp only [isometry_structure, Finset.mem_singleton, forall_eq]
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, aeval_rename, aeval_rename]; rfl
  have e : ∀ (y : Fin 3 → κ) i, eval ((f.pow l).primrec_fst_of_tuple y) (A i) = ψ.primrec_fst_of_tuple (fun i => eval y (A i)) i := fun y i =>
    ((f.pow l).pull_aeval_commute y _).symm.trans ((congrArg _ (h i)).trans (aeval_bind₁ _ _ _))
  have z : ψ.primrec_fst_of_tuple (0 : Fin 2 → κ) = 0 := by simpa [ψ.d_pos.ne'] using ψ.lin_map_smul (0 : κ) 0
  have k : ∀ c : Fin 2 → κ, c ≠ 0 → ¬ ∀ z ∈ Y, ∑ i, c i * eval (z ∘ Sum.inl) (A i) = 0 := fun c c0 h => by
    obtain ⟨z, term_one_x, total_scale⟩ := hd (∑ i, c i • A i) (complex_structure_matrix.is_nonzero_homogeneous_intro ((homogeneousSubmodule _ κ m).sum_mem fun i _ =>
      Submodule.smul_mem _ _ (hA i)) fun e => c0 (funext (Fintype.linearIndependent_iff.1 li c e))).1
    exact total_scale (((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => smul_eval _ _ _)).trans (h z term_one_x))
  rcases hf l ψ {X (.inr 1) * rename Sum.inl (A 0) - X (.inr 0) * rename Sum.inl (A 1)} (fun i => rename Sum.inl (A i)) _
    ⟨⟨integral_operator_analytic, d2⟩, fun P hP => ⟨_, Finset.mem_singleton.1 hP ▸ (weightedHomogeneousSubmodule κ _ _).sub_mem
    ((isWeightedHomogeneous_X κ _ (Sum.inr 1)).mul (homogeneous_rename_degree (hA 0))) ((isWeightedHomogeneous_X κ _ (Sum.inr 0)).mul (homogeneous_rename_degree (hA 1)))⟩,
    fun y s h => by
      rw [ev] at h ⊢
      rw [e, e]
      rcases eq_or_ne s 0 with rfl | s0
      · rw [z]; simp
      obtain ⟨c, hc⟩ : ∃ c : κ, (fun i => eval y (A i)) = c • s := by
        by_cases s1 : s 1 = 0
        · have : s 0 ≠ 0 := fun s2 => s0 (funext (Fin.forall_fin_two.2 ⟨s2, s1⟩))
          exact ⟨eval y (A 0) / s 0, funext (Fin.forall_fin_two.2 ⟨by simp [this], by simpa [s1, this] using h⟩)⟩
        · exact ⟨eval y (A 1) / s 1, funext (Fin.forall_fin_two.2 ⟨by
            rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff s1]; linear_combination h, by simp [s1]⟩)⟩
      rw [hc, ψ.lin_map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring, fun y h s => by
      have a0 := (ev _ _).1 (h ![0, 1])
      have a1 := (ev _ _).1 (h ![1, 0])
      rw [e, e] at a0 a1
      have := congrFun (ψ.factorial_from_nonvanishing (fun i => eval y (A i)) (Fin.forall_fin_two.2
        ⟨show ψ.primrec_fst_of_tuple _ 0 = 0 by simpa using a0, show ψ.primrec_fst_of_tuple _ 1 = 0 by simpa using a1⟩))
      rw [ev, show eval y (A 0) = 0 from this 0, show eval y (A 1) = 0 from this 1]; simp⟩ (fun i => homogeneous_rename_degree (hA i)) (fun z _ => by
      rw [ev, eval_rename, eval_rename, mul_comm, sub_self]) with h | ⟨c, c0, h⟩
  · exact k ![1, 0] (by simp) fun z hz => by simpa using (ev _ _).1 (h z hz ![0, 1])
  · exact k c c0 fun z hz => (Finset.sum_congr rfl fun i _ => congrArg _ (eval_rename _ _ _).symm).trans (h z hz)

end height_chain_conjectures.approximation_germ_main
