module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.step_infimum_distance_metric
public import Proofs.step_function_subunit
public import Proofs.padic_log_valuation_bounds
public import Proofs.coprime_matrix_submodule
public import Proofs.additive_combinatorics_sieve_13
public import Proofs.padic_val_submodule_additivity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights.step_infimum_submodule_multiset

theorem arithmetic_background_existence {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.total_rank_sum) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.make_bound_element e).rank_in_subset - (E.make_bound_element e).local_energy_density (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.prime_local_relation_measure ℓ (row_vector_from_pair p e) (E.step_infimum_submodule e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.delta_i (row_vector_from_pair p e) (E.step_infimum_submodule e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.tomatrix_step_function_data_structure with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => finite_strict_complete_distance.is_pow_of_succ (F (pre v + rep v)) - finite_strict_complete_distance.is_pow_of_succ (F (pre v)) with hc
  have h_len_eq : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have pre_succ_eq : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [h_len_eq v, Finset.sum_insert (hnot v), add_comm]
  have cubic_diophantine_bound_for_helper_fn : pre k = additive_combinatorics_sieve.doubled_univ_multiset D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ additive_combinatorics_sieve.doubled_univ_multiset D := by
    intro v
    rw [← pre_succ_eq v, ← cubic_diophantine_bound_for_helper_fn]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have ideal_restriction_norm_bound : ∀ v, (E.R v : ℝ) * (E.make_bound_element (d' + 1)).rank_in_subset - (E.make_bound_element (d' + 1)).local_energy_density (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => matroid_local_energy_density_bound E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.step_infimum_submodule (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ (F (pre n))).map (row_vector_from_pair p (d' + 1)))
          ((A.stab_preserved_under ℓ (E.step_infimum_submodule (d' + 1))).map (row_vector_from_pair p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.step_infimum_submodule (d' + 1) := by
        rw [h0]
        exact additive_combinatorics_sieve.submodule_empty_multiset D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with boolean_component_weight
        have v_none_eq_x : (v : ℕ) = n := rfl
        have hps := pre_succ_eq v
        rw [v_none_eq_x] at hps
        have bilinear_form_sub_left := h_len_eq v
        rw [v_none_eq_x] at bilinear_form_sub_left
        obtain ⟨h_reindex, h_padic_bound⟩ := padic_val_ennreal_bound_step_infimum_submodule_multiset E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans h_reindex
        · rw [bilinear_form_sub_left, Finset.sum_insert (by rw [← v_none_eq_x]; exact hnot v), hps]
          rw [rel_map_left_inverse ℓ (row_vector_from_pair p (d' + 1)) hle h_reindex]
          have h_s_c_ne_zero : c v = finite_strict_complete_distance.is_pow_of_succ (F (pre n + rep v)) - finite_strict_complete_distance.is_pow_of_succ (F (pre n)) := by
            simp only [hc, v_none_eq_x]
          rw [h_s_c_ne_zero]
          refine ENNReal.ofReal_add_le.trans (add_le_add h_padic_bound hrel)
      · have bilinear_form_sub_left : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [bilinear_form_sub_left]
        rw [bilinear_form_sub_left, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨h_reindex, -⟩ := padic_val_ennreal_bound_step_infimum_submodule_multiset E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := finite_strict_complete_distance.rank_monotone_in_naturals h_reindex
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.prime_local_relation_measure ℓ (row_vector_from_pair p (d' + 1)) (E.step_infimum_submodule (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), cubic_diophantine_bound_for_helper_fn] at hrel
    have hF' : F (additive_combinatorics_sieve.doubled_univ_multiset D) = E.full_convolution_bound (d' + 1) (d' + 1) :=
      additive_combinatorics_sieve.submodule_doubled_univ D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold matroid_structure_entropy_decomposition_determinant_3.prime_local_relation_measure
    apply distance_structure_entropy_decomposition_determinant.rel_monotone_left (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant
    calc (A.stab_preserved_under ℓ (E.full_convolution_bound (d' + 1) (d' + 1))).map (row_vector_from_pair p (d' + 1))
        ≤ A.stab_preserved_under ℓ ((E.full_convolution_bound (d' + 1) (d' + 1)).map (matrix_map_int_to_ring ℚ (row_vector_from_pair p (d' + 1)))) := A.homomorphism_commutes_with_map ℓ _ _
      _ = A.stab_preserved_under ℓ ((E.step_infimum_submodule (d' + 1)).map (matrix_map_int_to_ring ℚ (row_vector_from_pair p (d' + 1)))) := by
        rw [euclidean_step_telescoping_bounds.int_to_field_companion_map, ← E.div_pow_map_eq_map (d' + 1) hoff.1, E.eq_map_step_submodule_rank_defects (d' + 1) hoff]
  refine ⟨c, ideal_restriction_norm_bound, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (euclidean_step_telescoping_bounds.primes_dividing_int_finite (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hoff v)).toFinset with hs
  have hw : A.sub_module_closure_inductive (E.step_infimum_submodule (d' + 1)) := matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.prime_local_relation_measure ℓ (row_vector_from_pair p (d' + 1)) (E.step_infimum_submodule (d' + 1)) ≠ ⊤ :=
    fun ℓ => matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.local_relative_measure ℓ (row_vector_from_pair p (d' + 1)) (E.step_infimum_submodule (d' + 1)) := fun ℓ => by
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := summable_log_primes_times (A := A) (t := row_vector_from_pair p (d' + 1)) (S := E.step_infimum_submodule (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.local_relative_measure ℓ (row_vector_from_pair p (d' + 1)) (E.step_infimum_submodule (d' + 1)) := fun ℓ =>
    mul_nonneg (nonvanishing_log_representation ℓ) (by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (row_vector_from_pair p (d' + 1)) (E.step_infimum_submodule (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (nonvanishing_log_representation ℓ)
    _ ≤ A.delta_i (row_vector_from_pair p (d' + 1)) (E.step_infimum_submodule (d' + 1)) := by
        unfold matroid_structure_entropy_decomposition_determinant_3.delta_i
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end spectral_character_approximation.arithmetic_geometry_heights
