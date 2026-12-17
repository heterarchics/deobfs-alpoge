module

public import Proofs.height_additivity_limit
import Proofs.minkowski_depth_limits
import Proofs.translated_distance_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' u_sub : S.A.M.Sub Unit}

private theorem log_m_phi_r_factorization_sum (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ support_function_set m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_bij' (fun p hp => ⟨p, Nat.prime_of_mem_primeFactors hp⟩) (fun ℓ _ => ℓ.1)
    (fun _ hp => Finset.mem_subtype.2 hp) (fun _ hℓ => Finset.mem_subtype.1 hℓ)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

private theorem sum_log_weighted_monotone {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem factorization_weight_nonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem sum_term_nonneg : 0 ≤ S.truncated_log_weighted_sum m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem sum_term_upper_bound (hφ : 0 ≤ φ) : S.truncated_log_weighted_sum m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_m_phi_r_factorization_sum]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.bounded_by_phi_rel ℓ (factorization_weight_nonneg hφ ℓ) U U'

theorem s_triangle_inequality (hφ : 0 ≤ φ) :
    S.truncated_log_weighted_sum m φ U u_sub ≤ S.truncated_log_weighted_sum m φ U U' + S.truncated_log_weighted_sum m φ U' u_sub := by
  simp only [truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.triangle_inequality_translated_relation_scaled_measure ℓ (factorization_weight_nonneg hφ ℓ) U U' u_sub

theorem sum_term_sup_bound (hφ : 0 ≤ φ) (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') : S.truncated_log_weighted_sum m φ (U ⊔ U') u_sub ≤
    S.truncated_log_weighted_sum m φ U u_sub + S.truncated_log_weighted_sum m φ U' u_sub + ∑ ℓ ∈ support_function_set m, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  simp only [truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.sup_bound_translated_relation_scaled_measure ℓ S.d (factorization_weight_nonneg hφ ℓ) h h' u_sub

theorem sum_term_inf_bound (hφ : 0 ≤ φ) (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') : S.truncated_log_weighted_sum m φ u_sub (U ⊓ U') ≤
    S.truncated_log_weighted_sum m φ u_sub U + S.truncated_log_weighted_sum m φ u_sub U' + ∑ ℓ ∈ support_function_set m, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  simp only [truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.inf_bound ℓ S.d (factorization_weight_nonneg hφ ℓ) h h' u_sub

theorem s_upper_bound_by_prime_sum (hφ : 0 ≤ φ) (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') :
    Real.log m * φ * rel U U' - S.truncated_log_weighted_sum m φ U U' ≤
      ∑ ℓ ∈ support_function_set m, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  rw [log_m_phi_r_factorization_sum, truncated_log_weighted_sum, sub_le_iff_le_add, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact sum_log_weighted_monotone fun ℓ =>
    (translated_relation_scaled_measure.phi_rel_bounded_by_plus_interaction ℓ S.d (factorization_weight_nonneg hφ ℓ) h h').trans_eq (add_comm _ _)

theorem finite_prime_sum_le_tsum (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.prime_join_defect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ U U' :=
  (translated_relation_scaled_measure.prime_log_weighted_summable S.d h h').sum_le_tsum s fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem coprime_family_deficit_bound (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') {ι : Type} [Fintype ι]
    {m : ι → ℕ} {φ : ι → ℝ} (hφ : ∀ f, 0 ≤ φ f)
    (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.truncated_log_weighted_sum (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  classical
  have disjoint_spans_preserved : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => support_function_set (m f) :=
    fun f _ f' _ ne => Finset.disjoint_left.2 fun _ hf hf' => Finset.disjoint_left.1
      (hm ne).disjoint_primeFactors (Finset.mem_subtype.1 hf) (Finset.mem_subtype.1 hf')
  refine (Finset.sum_le_sum fun f _ => s_upper_bound_by_prime_sum (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjoint_spans_preserved]
  exact finite_prime_sum_le_tsum h h' _

end Index

private theorem lam_sq_times_j_positive : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lam_and_J_eventually_ge_one.mono fun _ h => by nlinarith [h.1, h.2]

private theorem g_times_lam_nonneg (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i :=
  mul_nonneg hg (Nat.cast_nonneg _)

private theorem tendsto_div_le_preserves_order {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' ((le.and (lam_sq_times_j_positive (S := S))).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le)

private theorem bound_tendsto_limit (hu : (transcendental_witness.fin u).base_change_data R) (g : ℝ) (T T' : S.neighborhood_structure) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i))
      (R.U : Filter ℕ) (𝓝 ((transcendental_witness.fin u).depth R * g * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T'))) := by
  refine ((hu.tendsto_log_u_div_J.mul_const g).mul (S.choose_sub_module_element.ultraproduct_rel_tendsto T T')).congr' ?_
  filter_upwards [lam_sq_times_j_positive (S := S)] with i hi
  have : (S.lam i : ℝ) ≠ 0 := fun e => by simp [e] at hi
  have : R.J i ≠ 0 := fun e => by simp [e] at hi
  simp only [transcendental_witness.u]
  field_simp

theorem s_normalized_tendsto (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (T T' : S.neighborhood_structure) : Tendsto
    (fun i => S.truncated_log_weighted_sum (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.level_bound u g T T')) := by
  set b := (transcendental_witness.fin u).depth R * g * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T')
  refine tendsto_to_supremum R.U (C := |b| + 1) ?_
  filter_upwards [lam_sq_times_j_positive (S := S), (bound_tendsto_limit hu g T T').eventually (gt_mem_nhds
    (show b < |b| + 1 by linarith [le_abs_self b]))] with i hi hb
  rw [abs_of_nonneg (div_nonneg sum_term_nonneg hi.le)]
  exact (div_le_div_of_nonneg_right (sum_term_upper_bound (g_times_lam_nonneg hg i)) hi.le).trans hb.le

theorem s_limit_upper_bound (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (T T' : S.neighborhood_structure) :
    S.level_bound u g T T' ≤ (transcendental_witness.fin u).depth R * g * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') :=
  tendsto_div_le_preserves_order (s_normalized_tendsto hu hg T T') (bound_tendsto_limit hu g T T')
    (.of_forall fun i => sum_term_upper_bound (g_times_lam_nonneg hg i))

theorem s_limit_triangle_inequality (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (T T' T'' : S.neighborhood_structure) :
    S.level_bound u g T T'' ≤ S.level_bound u g T T' + S.level_bound u g T' T'' :=
  tendsto_div_le_preserves_order (s_normalized_tendsto hu hg T T'') (by
    simpa only [add_div] using (s_normalized_tendsto hu hg T T').add (s_normalized_tendsto hu hg T' T''))
    (.of_forall fun i => s_triangle_inequality (g_times_lam_nonneg hg i))

theorem s_limit_well_defined (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) {V V' : S.neighborhood_structure} (e : S.zmod_char_group_homomorphism T = S.zmod_char_group_homomorphism V)
    (e' : S.zmod_char_group_homomorphism T' = S.zmod_char_group_homomorphism V') : S.level_bound u g T T' = S.level_bound u g V V' := by
  have zero : ∀ {W W'}, S.zmod_char_group_homomorphism W = S.zmod_char_group_homomorphism W' → S.level_bound u g W W' = 0 := fun e =>
    le_antisymm ((s_limit_upper_bound hu hg _ _).trans_eq (by simp [e, rel])) <| ge_of_tendsto
      (s_normalized_tendsto hu hg _ _) ((lam_sq_times_j_positive (S := S)).mono fun _ hi => div_nonneg sum_term_nonneg hi.le)
  have := s_limit_triangle_inequality hu hg T V T'; have := s_limit_triangle_inequality hu hg V V' T'
  have := s_limit_triangle_inequality hu hg V T V'; have := s_limit_triangle_inequality hu hg T T' V'
  linarith [zero e, zero e', zero e.symm, zero e'.symm]

theorem bounded_degree_condition_witness_weighted_valuation.s_limit_sup_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (V : S.neighborhood_structure) :
    S.level_bound u g (T ⊔ T') V ≤ S.level_bound u g T V + S.level_bound u g T' V + S.exists_isometry_embedding_qbar_to_C T T' :=
  tendsto_div_le_preserves_order (s_normalized_tendsto hu hg (T ⊔ T') V) (by simpa only [add_div] using
    ((s_normalized_tendsto hu hg T V).add (s_normalized_tendsto hu hg T' V)).add (h.tendsto_prime_log_sum_ratio h'))
    (.of_forall fun i => (sum_term_sup_bound (g_times_lam_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (finite_prime_sum_le_tsum (h.word i) (h'.word i) _)))

theorem bounded_degree_condition_witness_weighted_valuation.s_limit_inf_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (V : S.neighborhood_structure) :
    S.level_bound u g V (T ⊓ T') ≤ S.level_bound u g V T + S.level_bound u g V T' + S.exists_isometry_embedding_qbar_to_C T T' :=
  tendsto_div_le_preserves_order (s_normalized_tendsto hu hg V (T ⊓ T')) (by simpa only [add_div] using
    ((s_normalized_tendsto hu hg V T).add (s_normalized_tendsto hu hg V T')).add (h.tendsto_prime_log_sum_ratio h'))
    (.of_forall fun i => (sum_term_inf_bound (g_times_lam_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (finite_prime_sum_le_tsum (h.word i) (h'.word i) _)))

theorem bounded_degree_condition_witness_weighted_valuation.coprime_family_depth_deficit_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ}
    {g : ι → ℝ} (hu : ∀ f, (transcendental_witness.fin (u f)).base_change_data R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f'))) :
    ∑ f, ((transcendental_witness.fin (u f)).depth R * g f * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') - S.level_bound (u f) (g f) T T') ≤
      S.exists_isometry_embedding_qbar_to_C T T' := by
  have distance_bound_for_approximants_probabilistic_independence_bounds : ∀ᶠ i in (R.U : Filter ℕ), ∀ f f', f ≠ f' → Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => by
      by_cases e : f = f'
      · exact .of_forall fun _ ne => absurd e ne
      · exact (hd e : ∀ᶠ i in (R.U : Filter ℕ), _).mono fun _ hi _ => hi
  exact tendsto_div_le_preserves_order (S := S) (by
      simpa only [Finset.sum_div, sub_div] using tendsto_finsetSum _ fun f _ =>
        (bound_tendsto_limit (hu f).1 (g f) T T').sub (s_normalized_tendsto (hu f).1 (hu f).2 T T'))
    (h.tendsto_prime_log_sum_ratio h') (distance_bound_for_approximants_probabilistic_independence_bounds.mono fun i hi => coprime_family_deficit_bound (h.word i) (h'.word i)
      (fun f => g_times_lam_nonneg (hu f).2 i) fun _ _ ne => hi _ _ ne)

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
