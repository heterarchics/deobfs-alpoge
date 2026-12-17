module
public import Proofs.schwarz_lemma_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem place_bound_componentwise (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ archimedean_height A b z :=
  le_trans (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove i)
    (le_ciSup (f := fun w => ⨆ i, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove w)

theorem exists_nonzero_in_lattice (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, Pi.single j c ∈ energy_vector A a := by
  classical
  set N : ℕ := ∏ u ∈ A.T, Ideal.absNorm u.maximalIdeal.asIdeal
  have valuation_bound_submodule_2 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    fun h => u.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have norm_times_unit : ∀ v ∈ A.T, v (N : K) < 1 := by
    intro v boolean_component_weight
    have hmem : (N : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.maximalIdeal.asIdeal ∣ N := Finset.dvd_prod_of_mem _ boolean_component_weight
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v.maximalIdeal) (N : 𝓞 K)).2 hmem
    rwa [FinitePlace.norm_embedding_eq, map_natCast] at h
  have hP : ∀ v : FinitePlace K, 0 < finite_place_abs_norm_height_and_lattice_definitions v := fun v => by
    unfold finite_place_abs_norm_height_and_lattice_definitions
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ e in atTop, ∀ v ∈ A.T, ∀ i j,
      v (A.fin v i j) * v (N : K) ^ e < finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ)) := by
    rw [eventually_all_finset]
    intro v boolean_component_weight
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun e : ℕ => v (A.fin v i j) * v (N : K) ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (norm_times_unit v boolean_component_weight)).const_mul
        (v (A.fin v i j))
    exact ht.eventually (gt_mem_nhds (zpow_pos (hP v) _))
  obtain ⟨e, he⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  refine ⟨((N ^ e : ℕ) : K), Nat.cast_ne_zero.mpr (pow_ne_zero _ valuation_bound_submodule_2), fun j => ⟨?_, ?_⟩⟩
  · intro i
    rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  · intro v boolean_component_weight i
    have h1 : (A.fin v *ᵥ Pi.single j ((N ^ e : ℕ) : K)) i = A.fin v i j * (N : K) ^ e := by
      simp [Matrix.mulVec, dotProduct_single]
    rw [h1, map_mul, map_pow]
    exact (he v boolean_component_weight i j).le

theorem lattice_not_contained_in_proper_submodule (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) : ∃ z ∈ energy_vector A a, z ∉ W := by
  classical
  obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := exists_nonzero_in_lattice A a
  have hj : ∃ j : Fin n, (Pi.single j (1 : K) : Fin n → K) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  obtain ⟨j, hj⟩ := hj
  refine ⟨Pi.single j c, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat j, fun h => hj ?_⟩
  have h' : c • (Pi.single j (1 : K) : Fin n → K) ∈ W := by
    rwa [← Pi.single_smul, smul_eq_mul, mul_one]
  exact (Submodule.smul_mem_iff W hc).mp h'

theorem bounded_lattice_points_finite (A : zeta_function_structure K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (B : ℝ) :
    {z | z ∈ energy_vector A a ∧ archimedean_height A b z ≤ B}.Finite := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  set c : InfinitePlace K → Fin n → ℝ := fun w j =>
    ∑ i, w ((A.inf w)⁻¹ j i) * (Real.exp (b w i) * B')
  have hc0 : ∀ w j, 0 ≤ c w j := fun w j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg w _) (mul_nonneg (Real.exp_pos _).le hB0)
  set D : ℝ := ∑ w, ∑ j, c w j
  have hypothesis_name : ∀ z, archimedean_height A b z ≤ B → ∀ w j, w (z j) ≤ c w j := by
    intro z hz w j
    have hM : IsUnit (A.inf w).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA w)
    have hz' : z = (A.inf w)⁻¹ *ᵥ (A.inf w *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hi : ∀ i, w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * B' := by
      intro i
      have h1 := place_bound_componentwise A b z w i
      have h2 : w ((A.inf w *ᵥ z) i) =
          Real.exp (b w i) * (Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h1.trans (hz.trans (le_max_left _ _))) (Real.exp_pos _).le
    have h_val_cj_eq_cprime : z j = ∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i := by
      conv_lhs => rw [hz']
      rfl
    calc w (z j) = ‖w.embedding (∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [InfinitePlace.norm_embedding_eq, ← h_val_cj_eq_cprime]
      _ ≤ ∑ i, ‖w.embedding ((A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [map_sum]
          exact norm_sum_le _ _
      _ = ∑ i, w ((A.inf w)⁻¹ j i) * w ((A.inf w *ᵥ z) i) := by
          simp only [map_mul, norm_mul, InfinitePlace.norm_embedding_eq]
      _ ≤ c w j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi i) (apply_nonneg w _)
  refine (Set.Finite.pi (t := fun _ : Fin n =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ D})
      fun _ => Embeddings.finite_of_norm_le K ℂ D).subset ?_
  rintro z ⟨h_eval_vanishes, h_indexed_eq⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro j
  refine ⟨h_eval_vanishes.1 j, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  calc (InfinitePlace.mk φ) (z j) ≤ c (InfinitePlace.mk φ) j := hypothesis_name z h_indexed_eq _ j
    _ ≤ ∑ j', c (InfinitePlace.mk φ) j' :=
        Finset.single_le_sum (fun j' _ => hc0 _ j') (Finset.mem_univ j)
    _ ≤ D := Finset.single_le_sum (f := fun w => ∑ j', c w j')
        (fun w _ => Finset.sum_nonneg fun j' _ => hc0 w j') (Finset.mem_univ _)

theorem minimal_height_outside_submodule (A : zeta_function_structure K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) :
    ∃ y ∈ energy_vector A a, y ∉ W ∧ ∀ z ∈ energy_vector A a, z ∉ W → archimedean_height A b y ≤ archimedean_height A b z := by
  obtain ⟨z₀, hz₀, h_not_in⟩ := lattice_not_contained_in_proper_submodule A a hW
  have hfin : {z | (z ∈ energy_vector A a ∧ z ∉ W) ∧ archimedean_height A b z ≤ archimedean_height A b z₀}.Finite :=
    (bounded_lattice_points_finite A hA a b (archimedean_height A b z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hy_witness⟩, h_inner_pair⟩, exists_orthogonal_nilpotent_element⟩ :=
    Set.exists_min_image _ (archimedean_height A b) hfin ⟨z₀, ⟨hz₀, h_not_in⟩, le_rfl⟩
  refine ⟨y, hy, hy_witness, fun z hz h_witness_81 => ?_⟩
  by_cases h : archimedean_height A b z ≤ archimedean_height A b z₀
  · exact exists_orthogonal_nilpotent_element z ⟨⟨hz, h_witness_81⟩, h⟩
  · exact h_inner_pair.trans (not_le.mp h).le

def ascending_submodule_chain (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => ascending_submodule_chain g k ⊔ K ∙ g (ascending_submodule_chain g k)

omit [NumberField K] in
theorem ascending_chain_full_rank (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (ascending_submodule_chain g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := ascending_chain_full_rank g hg k (by omega)
    have kernel_nonzero : ascending_submodule_chain g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ kernel_nonzero
    have hy0 : g (ascending_submodule_chain g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : ascending_submodule_chain g k ⊓ K ∙ g (ascending_submodule_chain g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (ascending_submodule_chain g k) (K ∙ g (ascending_submodule_chain g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem span_equals_ascending_chain (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, bool_injection (fun i : Fin n => g (ascending_submodule_chain g i.val)) k = ascending_submodule_chain g k
  | 0, _ => by simp [bool_injection, ascending_submodule_chain]
  | k + 1, hk => by
    have ih := span_equals_ascending_chain g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold bool_injection at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

theorem generalized_approximation_property_holds : generalized_approximation_property_height_and_lattice_definitions := by
  intro n R K _ _ L T h_infinite_place main_upper_bound_expression hF a b
  set A := zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression
  have hA : ∀ w, IsUnit (A.inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hex : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → ∃ y ∈ energy_vector A a, y ∉ U ∧
      ∀ z ∈ energy_vector A a, z ∉ U → archimedean_height A b y ≤ archimedean_height A b z :=
    fun U hU => minimal_height_outside_submodule A hA a b hU
  choose! g hgl hgU h_delta_bound_8 using hex
  set x : Fin n → Fin n → K := fun i => g (ascending_submodule_chain g i.val)
  have hrank := ascending_chain_full_rank g hgU
  have threshold_le_u := span_equals_ascending_chain g
  have kernel_nonzero : ∀ k < n, ascending_submodule_chain g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨x, fun k => archimedean_height A b (x k), ?_, fun k => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : ascending_submodule_chain g n = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank n le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin n | j.val < n} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← threshold_le_u n le_rfl]
      rfl
    · simp
  · have hk := kernel_nonzero k.val k.isLt
    refine ⟨hgl _ hk, rfl, fun z hz hzf => ?_⟩
    rw [threshold_le_u k.val k.isLt.le] at hzf
    exact h_delta_bound_8 _ hk z hz hzf

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
