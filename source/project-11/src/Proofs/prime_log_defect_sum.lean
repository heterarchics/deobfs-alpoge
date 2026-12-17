module

public import Proofs.height_density_additivity
import Proofs.ultrafilter_valuation_limits
import Proofs.translated_set_distance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' u_sub : S.A.M.Sub Unit}

private theorem log_factorization_decomposition_rational_projection_lattice_bounds_2 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ support_function_set m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem sum_log_weighted_monotone {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem factorization_weight_nonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem sum_term_nonneg : 0 ≤ S.finite_prime_log_defect_sum m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem sum_term_upper_bound (hφ : 0 ≤ φ) : S.finite_prime_log_defect_sum m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_factorization_decomposition_rational_projection_lattice_bounds_2]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.dist_le_phi_mul_rel ℓ (factorization_weight_nonneg hφ ℓ) U U'

theorem sum_term_triangle_inequality (hφ : 0 ≤ φ) : S.finite_prime_log_defect_sum m φ U u_sub ≤ S.finite_prime_log_defect_sum m φ U U' + S.finite_prime_log_defect_sum m φ U' u_sub := by
  simp only [finite_prime_log_defect_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.dist_triangle_inequality_translated_relation_scaled_measure ℓ (factorization_weight_nonneg hφ ℓ) U U' u_sub

theorem sum_term_sup_bound (hφ : 0 ≤ φ) (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') : S.finite_prime_log_defect_sum m φ (U ⊔ U') u_sub ≤
    S.finite_prime_log_defect_sum m φ U u_sub + S.finite_prime_log_defect_sum m φ U' u_sub + ∑ ℓ ∈ support_function_set m, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  simp only [finite_prime_log_defect_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.dist_sup_bound ℓ S.d (factorization_weight_nonneg hφ ℓ) h h' u_sub

theorem sum_term_inf_bound (hφ : 0 ≤ φ) (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') : S.finite_prime_log_defect_sum m φ u_sub (U ⊓ U') ≤
    S.finite_prime_log_defect_sum m φ u_sub U + S.finite_prime_log_defect_sum m φ u_sub U' + ∑ ℓ ∈ support_function_set m, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  simp only [finite_prime_log_defect_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.dist_inf_bound_translated_relation_scaled_measure ℓ S.d (factorization_weight_nonneg hφ ℓ) h h' u_sub

theorem log_rel_minus_sum_le_prime_sum (hφ : 0 ≤ φ) (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') :
    Real.log m * φ * rel U U' - S.finite_prime_log_defect_sum m φ U U' ≤ ∑ ℓ ∈ support_function_set m, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  rw [sub_le_iff_le_add', log_factorization_decomposition_rational_projection_lattice_bounds_2]
  simp only [finite_prime_log_defect_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.rel_le_dist_plus_overlap ℓ S.d (factorization_weight_nonneg hφ ℓ) h h'

private theorem log_prime_weight_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.prime_join_defect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem finite_sum_le_tsum (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.prime_join_defect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ U U' :=
  (translated_relation_scaled_measure.prime_log_weighted_summable S.d h h').sum_le_tsum s fun ℓ _ => log_prime_weight_nonneg ℓ

private theorem coprime_family_sum_bound (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.finite_prime_log_defect_sum (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ U U' := by
  classical
  have disjoint_spans_preserved : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => support_function_set (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ h_mem_prime_factors => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_mem_prime_factors)
  refine (Finset.sum_le_sum fun f _ => log_rel_minus_sum_le_prime_sum (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjoint_spans_preserved]
  exact finite_sum_le_tsum h h' _

end Index

private theorem eventually_pos_lambda_times_J : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lam_and_J_eventually_ge_one.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem nonneg_g_times_lambda (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem limit_preserves_inequality_witness_weighted_valuation {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.eventually_pos_lambda_times_J] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem bound_tendsto_continuity (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (g : ℝ) (T T' : S.degree_bound_structure) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((place_type_measure_minkowski_constructions.fin u).depth R * g * rel (S.mk_word T) (S.mk_word T'))) := by
  refine ((hu.log_u_over_J_tends_to_depth_measure_minkowski_constructions_2.mul_const g).mul (S.lattice_hom_data.tendsto_rel_of_tendsto_submodule_emetric_space_2 T T')).congr' ?_
  filter_upwards [S.lam_and_J_eventually_ge_one] with i ⟨h₁, h₂⟩
  simp only [place_type_measure_minkowski_constructions.u]
  field_simp

theorem distance_function_converges (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (T T' : S.degree_bound_structure) : Tendsto
    (fun i => S.finite_prime_log_defect_sum (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.edge_length u g T T')) := by
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := (place_type_measure_minkowski_constructions.fin u).depth R * g * rel (S.mk_word T) (S.mk_word T') + 1) ?_
  filter_upwards [(bound_tendsto_continuity hu g T T').eventually_le_const (lt_add_one _), S.eventually_pos_lambda_times_J] with i hi pos
  rw [abs_of_nonneg (div_nonneg sum_term_nonneg pos.le)]
  exact (div_le_div_of_nonneg_right (sum_term_upper_bound (nonneg_g_times_lambda hg i)) pos.le).trans hi

theorem valuation_bound_by_height (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (T T' : S.degree_bound_structure) :
    S.edge_length u g T T' ≤ (place_type_measure_minkowski_constructions.fin u).depth R * g * rel (S.mk_word T) (S.mk_word T') :=
  limit_preserves_inequality_witness_weighted_valuation (distance_function_converges hu hg T T') (bound_tendsto_continuity hu g T T') (.of_forall fun i => sum_term_upper_bound (nonneg_g_times_lambda hg i))

theorem distance_triangle_inequality_witness_weighted_valuation_2 (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (T T' T'' : S.degree_bound_structure) :
    S.edge_length u g T T'' ≤ S.edge_length u g T T' + S.edge_length u g T' T'' :=
  limit_preserves_inequality_witness_weighted_valuation (distance_function_converges hu hg T T'')
    (((distance_function_converges hu hg T T').add (distance_function_converges hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => sum_term_triangle_inequality (nonneg_g_times_lambda hg i))

theorem submodule_distance_congr (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) {V V' : S.degree_bound_structure} (e : S.mk_word T = S.mk_word V) (e' : S.mk_word T' = S.mk_word V') :
    S.edge_length u g T T' = S.edge_length u g V V' := by
  have key : ∀ {T T' V V' : S.degree_bound_structure}, S.mk_word T = S.mk_word V → S.mk_word T' = S.mk_word V' → S.edge_length u g T T' ≤ S.edge_length u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := valuation_bound_by_height hu hg T V
      have h₂ := valuation_bound_by_height hu hg V' T'
      rw [rel_eq_zero_of_le_modular_lattice_metric e.le, mul_zero] at h₁
      rw [rel_eq_zero_of_le_modular_lattice_metric e'.ge, mul_zero] at h₂
      linarith [distance_triangle_inequality_witness_weighted_valuation_2 hu hg T V T', distance_triangle_inequality_witness_weighted_valuation_2 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem bounded_degree_condition_witness_weighted_valuation.distance_sup_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (V : S.degree_bound_structure) :
    S.edge_length u g (T ⊔ T') V ≤ S.edge_length u g T V + S.edge_length u g T' V + S.ultrafilter_weighted_prime_log_sum T T' :=
  limit_preserves_inequality_witness_weighted_valuation (distance_function_converges hu hg (T ⊔ T') V)
    ((((distance_function_converges hu hg T V).add (distance_function_converges hu hg T' V)).add (h.prime_sum_limit_formula h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (sum_term_sup_bound (nonneg_g_times_lambda hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (finite_sum_le_tsum (h.word i) (h'.word i) _)))

theorem bounded_degree_condition_witness_weighted_valuation.distance_inf_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (V : S.degree_bound_structure) :
    S.edge_length u g V (T ⊓ T') ≤ S.edge_length u g V T + S.edge_length u g V T' + S.ultrafilter_weighted_prime_log_sum T T' :=
  limit_preserves_inequality_witness_weighted_valuation (distance_function_converges hu hg V (T ⊓ T'))
    ((((distance_function_converges hu hg V T).add (distance_function_converges hu hg V T')).add (h.prime_sum_limit_formula h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (sum_term_inf_bound (nonneg_g_times_lambda hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (finite_sum_le_tsum (h.word i) (h'.word i) _)))

theorem bounded_degree_condition_witness_weighted_valuation.sum_depth_gap_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (place_type_measure_minkowski_constructions.fin (u f)).valid_encoding_structure_conditional_midpoint_protocol R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (place_type_measure_minkowski_constructions.fin (u f)).places_are_coprime R (.fin (u f'))) :
    ∑ f, ((place_type_measure_minkowski_constructions.fin (u f)).depth R * g f * rel (S.mk_word T) (S.mk_word T') - S.edge_length (u f) (g f) T T') ≤ S.ultrafilter_weighted_prime_log_sum T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (bound_tendsto_continuity (hu f).1 (g f) T T').sub (distance_function_converges (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact limit_preserves_inequality_witness_weighted_valuation lim (h.prime_sum_limit_formula h') (coprime.mono fun i hi =>
    coprime_family_sum_bound (h.word i) (h'.word i) (fun f => nonneg_g_times_lambda (hu f).2 i) hi)

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
