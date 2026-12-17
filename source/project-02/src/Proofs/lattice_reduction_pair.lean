import Proofs.submodule_rank_pair_property
import Proofs.galois_descent_twist

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField bounded_height_framework.reduced_basis_valuation pair_galois_descent_twist
open scoped NNReal Classical

theorem pair_main_result_pair_lattice_reduction_properties_3 : pair_prop_core := by
  intro hL hA make_bound_element hG h_zero_locus_line bound_element_hyp hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j row_op_closed hj
  refine ⟨hat_norm_transfer C σ j, fun n hn r e hli hR hinv =>
    ⟨hat_norm_diagonalization C σ j hA make_bound_element hB hg row_op_closed hj hn e hli hR hinv, galois_descent_characterization C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU h_height_chain
  have algebraic_input := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have h_span_eq_6 : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have h_min_image_4 : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨h_span_eq_6 h.1, h_span_eq_6 (semilinear_map_symm_preserves_span σ j hj e h.2)⟩
  have h_one_le_t_pow := hat_norm_diagonalization C σ j hA make_bound_element hB hg row_op_closed hj le_rfl e hli hR hinv
  have h_sub_apply := algebraic_input.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_one_le_t_pow).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        lipschitz_volume_bound (pair_norm_function C.N σ j.toAddEquiv (C.hat m) (hat_norm_transfer C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f diophantine_approximation_height_bound_3 hs h_rho_fixed_2
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have h_mem_span_10 : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (both_mem_iff C σ j hj f hs p).mpr (h_min_image_4 p hp)
      have h_support_finite_7 := hat_norm_diagonalization C σ j hA make_bound_element hB hg row_op_closed hj le_rfl f diophantine_approximation_height_bound_3 h_mem_span_10 h_rho_fixed_2
      refine ⟨hUf, (h_zero_locus_line L Ω t hB (F × F') _ U h_sub_apply).2.1 _ a
        (algebraic_input.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f h_support_finite_7).1 hUf) (fun b v frame_derivative_formula => ?_) h_height_chain⟩
      have hv' : v ∈ Submodule.span Ω (pair_test_set C.N σ j.toAddEquiv (C.hat 2) (hat_norm_transfer C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_one_le_t_pow b).1]
        exact hU frame_derivative_formula
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (pair_set_basis_independence C σ j hB hj e f hR hinv diophantine_approximation_height_bound_3 hs h_rho_fixed_2 b) v hv'
    | succ n ih =>
      intro m hm s f'' h_eq_4 hs'' h_rho_fixed
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, diophantine_approximation_height_bound_3, h_rho_fixed_2, -, -⟩ := (make_bound_element L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f diophantine_approximation_height_bound_3 hs h_rho_fixed_2
      have h_mem_span_10 : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have f_in_range : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_support_finite_7 := hat_norm_diagonalization C σ j hA make_bound_element hB hg row_op_closed hj hm0 f diophantine_approximation_height_bound_3 h_mem_span_10 h_rho_fixed_2
      have h_val_indep := hat_norm_diagonalization C σ j hA make_bound_element hB hg row_op_closed hj (by omega) f'' h_eq_4 f_in_range h_rho_fixed
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, C0prime_lower_bound⟩ := (both_mem_iff C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨parameter_y_at_least_one, y2⟩ := h_min_image_4 p' hp'
        refine (both_mem_iff C σ j hj f'' hs'' _).mpr ⟨graded_component_mul hL C.X x1 parameter_y_at_least_one, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact graded_component_mul hL C.X C0prime_lower_bound y2
      refine ⟨hle, ?_⟩
      have h_admissible_norm_6 : admissible_norm (pair_norm_function C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (hat_norm_transfer C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact algebraic_input.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' h_val_indep).1 hle
      have h := algebraic_input.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (algebraic_input.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_support_finite_7).1 ih1) h_sub_apply h_admissible_norm_6
        (fun b v frame_derivative_formula v' hv' => ?_) ih2 h_height_chain
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have global_presentation_existence_conjecture_trivial : v ∈ Submodule.span Ω
            (pair_test_set C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (hat_norm_transfer C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_support_finite_7 b).1]
          exact ih1 frame_derivative_formula
        have v_in_span : v' ∈ Submodule.span Ω (pair_test_set C.N σ j.toAddEquiv (C.hat 2) (hat_norm_transfer C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_one_le_t_pow b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => pair_set_multiplicativity C σ j hL make_bound_element hB hg hj hm0 le_rfl f e f'' h_mem_span_10 hR h_rho_fixed_2 hinv
            h_eq_4 hs'' h_rho_fixed b hw hw') v global_presentation_existence_conjecture_trivial v' v_in_span
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, diophantine_approximation_height_bound_3, h_rho_fixed_2, -, -⟩ := (make_bound_element L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f diophantine_approximation_height_bound_3 hs h_rho_fixed_2
  exact ⟨s, f, diophantine_approximation_height_bound_3, hs, h_rho_fixed_2, h1, h2⟩

end bounded_height_framework.reduced_basis_valuation.Pair
