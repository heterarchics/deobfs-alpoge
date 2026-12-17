module
public import Proofs.sieve_equidistribution_estimate
public import Proofs.cone_eval_mod_p
public import Proofs.cone_module_symmetry_averaging
public import Proofs.sieve_property_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem zero_function_satisfies_property {r n : ℕ} : all_satisfy_predicate n (0 : mono_data r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem smooth_element_existence {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → mono_data r) (ha : ∀ φ, all_satisfy_predicate n (a φ)) (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable E) (v : option_int_type) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    norm_from_origin ((w.core P).core_morphism_map (sieve_equidistribution.conditional_main_term (w := w) P n a E v)) ^ 2 = ∑ φ, cone_pairing_sum (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with z_def_4
  have h_special_derivation : uniform_random_variable fun o φ => Z φ o := by
    have := independent_family_measure.indep_equiv_map hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨h_mem_z, h_char_eval⟩ := indep_pi_iff.1 h_special_derivation
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : mono_data r, all_satisfy_predicate n b ∧ y = cone_family_by_option_int S n b (Z φ) v}
  have h0 : ∀ φ, cone_family_by_option_int S n (0 : mono_data r) (Z φ) v = 0 := by
    intro φ
    have h := linear_in_first_arg S (zero_function_satisfies_property (r := r) (n := n)) (0 : ℝ≥0) (h_mem_z φ) v
    have h' : ((0 : ℝ≥0) • (0 : mono_data r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, convex_cone_with_addition (K φ) := by
    intro φ
    refine ⟨⟨0, zero_function_satisfies_property, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => additive_combinatorics_sieve.galois_sieve_regularity.cone_scalar_mul_invariant (hb i) c, (linear_in_first_arg S hb c (h_mem_z φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => additive_combinatorics_sieve.sieve_property_bounds.cone_property_additive (hb i) (hb' i), (cone_eval_additive S hb hb' (h_mem_z φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, is_nonpositive_on_special_set y ∧ stabilizer_of_coloring (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨cone_eval_is_integral S hb (h_mem_z φ) v, cone_eval_is_nonneg S hb (h_mem_z φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := modular_update_probability.indep_trivial (Loc.iInf_mem_x h_char_eval.1)
  have h_frobenius_zero : stabilizer_of_coloring (fun _ : product_finite_type => ()) (0 : (w.core P).W'.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  obtain ⟨-, hd, -, -⟩ := full_fold_box_metric_identities (W := (w.core P).W') h_char_eval hind hK hN
    (x := fun φ => cone_family_by_option_int S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) h_frobenius_zero h_frobenius_zero
  have corollary_Q : (span_of_finset_pairwise Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold span_of_finset_pairwise
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, op_zero_right]
  simp only [op_zero_right, corollary_Q, dist_self] at hd
  have hT : sieve_equidistribution.conditional_main_term (w := w) P n a E v = span_of_finset_pairwise Finset.univ fun φ => cone_family_by_option_int S n (a φ) (Z φ) v := by
    unfold sieve_equidistribution.conditional_main_term
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← norm_sq_eq_sq_norm, ((w.core P).embedding_preserves_gram_and_norm _ _).1, norm_sq_eq_sq_norm, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change norm_from_origin _ ^ 2 = _
  rw [← norm_sq_eq_sq_norm]
  exact cross_eval_same_residue S (ha φ) (ha φ) (h_mem_z φ) v

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates
