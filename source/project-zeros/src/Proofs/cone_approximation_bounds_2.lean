module

public import Proofs.box_surjectivity_constructions
public import Proofs.energy_estimate_sieve
public import Proofs.admissible_parameters
public import Proofs.sieve_exponential_sum_identities
public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_relation_decomposition
public import Proofs.eval_transvection_distance
public import Proofs.entropy_interval_bounds
public import Proofs.shifted_convolution_lifts
public import Proofs.cone_line_nondegeneracy
public import Proofs.norm_transfer_embedding
public import Proofs.step_function_evaluation
public import Proofs.energy_bound_decay

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.cone_approximation_bounds_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

open Classical in
theorem interpolation_commutes_with_core_map {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.core_morphism_map (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    limit_of_frobenius_twists p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.core_morphism_map (fibonacci_map_zmod_p p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, onepoint_embedding_zmodp_to_k (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, onepoint_embedding_zmodp_to_k (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold fibonacci_map_zmod_p
  show _ = finite_strict_complete_distance.lift_filter_from_submodule c.φ (c.is_pow_of_succ Unit) _
  rw [← commorphism_preserves_weighted_sum (p := p) (φ := c.φ) (hφ := c.is_pow_of_succ Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (onepoint_embedding_zmodp_to_k (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply sum_congr_probabilistic_independence_bounds
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (onepoint_embedding_zmodp_to_k (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem cone_construction_distance_bound {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (existence_special_eigenvector : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (mollifier_function_construction S n a E) (mollifier_function_construction S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.cone_distance_squared_formula S ha hb hE
  have log_height_bound : ∀ i ∈ Finset.range n, entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with hasFDeriv_im_of_hasDerivAt
    · exact additive_combinatorics_sieve.galois_valuation_construction.p_mutual_info_bound hA hAB hδ (existence_special_eigenvector i) (fun μ kernel_nonzero_2 => (hsupp i μ kernel_nonzero_2).2)
    · have hab : a i = b i := by
        funext μ
        by_contra kernel_nonzero_2
        exact hasFDeriv_im_of_hasDerivAt (hsupp i μ kernel_nonzero_2).1
      rw [hab]
      unfold entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared
      simp
  have hbound : Cone.defect_log p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.defect_log
    refine (Finset.sum_le_sum log_height_bound).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) l_pos)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (mollifier_function_construction S n a E) (mollifier_function_construction S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem property_upward_closed {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop m a) (hmn : m ≤ n) : decreasing_truncated_sequence_prop n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem cone_splitting_preserves {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    decreasing_truncated_sequence_prop n (a - Cone.cone_correction_term k a c) ∧ decreasing_truncated_sequence_prop n (c + Cone.cone_correction_term k a c) ∧
      ∀ i μ, (c + Cone.cone_correction_term k a c) i μ ≤ (a - Cone.cone_correction_term k a c) i μ ∧
        (a - Cone.cone_correction_term k a c) (i + 1) μ ≤ (c + Cone.cone_correction_term k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.cone_correction_term k a c i μ + Cone.cone_correction_term k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.cone_correction_term
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have upper_bound_sieve_error_offset_bounds : ∀ i μ, c i μ + Cone.cone_correction_term k a c i μ ≤ a i μ - Cone.cone_correction_term k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.cone_correction_term k a c m) := by
    intro m
    unfold Cone.cone_correction_term
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨galois_orbit_integer_forms, h_sq_eq⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨galois_orbit_integer_forms, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨galois_orbit_integer_forms, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨upper_bound_sieve_error_offset_bounds i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (h_sq_eq m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (upper_bound_sieve_error_offset_bounds m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (upper_bound_sieve_error_offset_bounds m μ).trans (tsub_le_self.trans (h_sq_eq m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((upper_bound_sieve_error_offset_bounds (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.cone_correction_term k a c m μ = 0
    simp [Cone.cone_correction_term, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem omega_property_holds_for_large_primes (ω : prime_weight_structure) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.weight_exception_sum_bound ε Q := by
  classical
  unfold prime_weight_structure.weight_exception_sum_bound
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.prime_lower_bound_2 P hP))]
  simpa using hε

theorem holds_for_zero_good_regime_eventual_bounds {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} (Z : product_finite_type → Γ) :
    probabilistic_independence_bounds.stabilizer_of_coloring Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

end spectral_character_approximation.cone_approximation_bounds_2
