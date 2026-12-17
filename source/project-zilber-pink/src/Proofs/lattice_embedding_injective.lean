module
public import Proofs.convolution_sieve_hypotheses
public import Proofs.norm_bound_sqrt_two_log
public import Proofs.zmod_encoding_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {Y N' H' k : ℕ} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G]

def default_injective_embedding (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def ensure_injective_map (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1) then x else default_injective_embedding hk

namespace galois_house_bounds

theorem sqrt_log_bound_with_plus_two (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem hash_value_at_least_one (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' y := by
  unfold indexing_map_density_and_fiber_bounds.negated_fin_embedding; split_ifs <;> omega

theorem hash_value_at_most_y_plus_h (Y H' : ℕ) (y : Bool × Fin H') : indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold indexing_map_density_and_fiber_bounds.negated_fin_embedding; split_ifs <;> omega

omit [Fintype G] in
theorem ensure_injective_map_is_injective (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1) := by
  unfold ensure_injective_map
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [default_injective_embedding, indexing_map_density_and_fiber_bounds.negated_fin_embedding, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem moved_element_has_bounded_norm (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : equiv_relabeling_as_monodromy_matrix) :
    (((path_x.transcendence_degree ⊤ (three_element_test_set Y N')).scaling θ).move g.1).exact_normal_structure :=
  is_entropy_decomposition_determinant_3.move (is_entropy_decomposition_determinant_3.scale (top_level_finset_satisfies_property _) (by exact_mod_cast hθ)) g.2

end galois_house_bounds

open galois_house_bounds in
def construct_lattice_instance_additive_combinatorics_sieve (A : matroid_structure_entropy_decomposition_determinant_3) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_apply_11 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    matrix_data_structure_field_galois_approximation A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  parameterized_level_map j := !![1, -indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  reduced_matrix_construction i j hij := by
    intro h
    apply hij
    apply ensure_injective_map_is_injective Y H' hk x
    simp at h
    show indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x i).1 = indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := hash_value_at_least_one Y H' (ensure_injective_map Y H' hk x j).1
    have h2 := galois_house_bounds.hash_value_at_most_y_plus_h Y H' (ensure_injective_map Y H' hk x j).1
    have h3 : ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1).natAbs : ℤ) = indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  k_t_eq_lam := rfl
  ring_component_def j := path_x.F (Setoid.ker (combined_modular_function_with_weight Y N' (indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1)))
  path_index j := ((path_x.transcendence_degree ⊤ (three_element_test_set Y N')).scaling θ).move ((ensure_injective_map Y H' hk x j).2 : equiv_relabeling_as_monodromy_matrix).1
  plus j := ⟨kernel_quotient_valid (is_loc_additive_combinatorics_sieve _ _ _), moved_element_has_bounded_norm Y N' hθ _⟩
  ball_bounds j := by
    have hR := norm_bound_sqrt_two_log_YN A.toadmissible_structure_entropy_decomposition_determinant hY hN
    refine ⟨sqrt_log_bound_with_plus_two Y N' (hR.2.1 _), ?_⟩
    have hs : ((path_x.transcendence_degree ⊤ (three_element_test_set Y N')).scaling θ).exact_normal_structure :=
      is_entropy_decomposition_determinant_3.scale (top_level_finset_satisfies_property _) (by exact_mod_cast hθ)
    have g2 := ((ensure_injective_map Y H' hk x j).2 : equiv_relabeling_as_monodromy_matrix).2
    show p_adic_norm_formula (A.F (((path_x.transcendence_degree ⊤ (three_element_test_set Y N')).scaling θ).move ((ensure_injective_map Y H' hk x j).2 : equiv_relabeling_as_monodromy_matrix).1)) ≤ _
    rw [(admissible_structure_entropy_decomposition_determinant.F_d_vanishes _ (moved_element_has_bounded_norm Y N' hθ _)).2, hs.norm_perm_invariant_admissible_path_inner_product_3 g2,
      (top_level_finset_satisfies_property _).norm_smul_admissible_path_inner_product_3 (by exact_mod_cast hθ), ← (admissible_structure_entropy_decomposition_determinant.F_d_vanishes A.toadmissible_structure_entropy_decomposition_determinant (top_level_finset_satisfies_property _)).2]
    have h0 : 0 ≤ p_adic_norm_formula (A.F (path_x.transcendence_degree ⊤ (three_element_test_set Y N'))) := dist_nonneg
    refine sqrt_log_bound_with_plus_two Y N' ?_
    calc (θ : ℝ) * p_adic_norm_formula (A.F (path_x.transcendence_degree ⊤ (three_element_test_set Y N')))
        ≤ 1 * p_adic_norm_formula (A.F (path_x.transcendence_degree ⊤ (three_element_test_set Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = p_adic_norm_formula (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant (three_element_test_set Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := hash_value_at_least_one Y H' (ensure_injective_map Y H' hk x j).1
    simp
    omega

private theorem lattice_entry_mod_p_equals_hash (A : matroid_structure_entropy_decomposition_determinant_3) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_apply_11 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (construct_lattice_instance_additive_combinatorics_sieve A Y N' H' t θ hY hN h_apply_11 hk ht hθ hθ₁ x).negated_fin_embedding P j =
      ((algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P) ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
  rw [map_intCast]
  simp [construct_lattice_instance_additive_combinatorics_sieve, matrix_data_structure_field_galois_approximation.negated_fin_embedding]

private theorem collision_iff_injective_mod_p_nonzero {P : Nat.Primes} (evals_vanish : Y ≤ (P : ℕ)) (h_diag : (P : ℕ) ≤ Y + H')
    (h_reindex : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    injective_classification_in_set (character_evaluation_onepoint (P : ℕ) Y H' G) (complement_set_one_point (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (positive_valuation_set (P : ℕ)) c : positive_valuation_set (P : ℕ)) : OnePoint (positive_valuation_set (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (positive_valuation_set (P : ℕ))).injective
  unfold injective_classification_in_set
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, character_evaluation_onepoint, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, indexing_map_density_and_fiber_bounds.index_avoids_interval_residues evals_vanish h_diag h_reindex _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem lattice_short_vector_iff_collision (A : matroid_structure_entropy_decomposition_determinant_3) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_apply_11 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (evals_vanish : Y ≤ (P : ℕ)) (h_diag : (P : ℕ) ≤ Y + H')
    (h_reindex : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (construct_lattice_instance_additive_combinatorics_sieve A Y N' H' t θ hY hN h_apply_11 hk ht hθ hθ₁ x).good_function_structure_probabilistic_independence_bounds P ↔
      injective_classification_in_set (character_evaluation_onepoint (P : ℕ) Y H' G) (complement_set_one_point (P : ℕ) H' k) (ensure_injective_map Y H' hk x) := by
  rw [collision_iff_injective_mod_p_nonzero evals_vanish h_diag h_reindex]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P) c : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective
  have hf : (construct_lattice_instance_additive_combinatorics_sieve A Y N' H' t θ hY hN h_apply_11 hk ht hθ hθ₁ x).negated_fin_embedding P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P) c : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
        ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (ensure_injective_map Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => lattice_entry_mod_p_equals_hash A hY hN h_apply_11 hk ht hθ hθ₁ x P j
  unfold matrix_data_structure_field_galois_approximation.good_function_structure_probabilistic_independence_bounds
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P) c : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem injective_on_valid_configurations {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : injective_classification_in_set (character_evaluation_onepoint (P : ℕ) Y H' G) (complement_set_one_point (P : ℕ) H' k) x) : ensure_injective_map Y H' hk x = x := by
  unfold ensure_injective_map
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, character_evaluation_onepoint, hij]

open Classical in
theorem filter_avoidance_bound [NeZero H'] {P : Nat.Primes} (h_apply_11 : H' ≤ Y) (hk : k ≤ H') (evals_vanish : Y ≤ (P : ℕ))
    (h_diag : (P : ℕ) ≤ Y + H') (h_reindex : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ injective_classification_in_set (character_evaluation_onepoint (P : ℕ) Y H' G) (complement_set_one_point (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set diophantine_triple_conditions : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with volume_zero
  have h_len_eq : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ injective_classification_in_set (character_evaluation_onepoint (P : ℕ) Y H' G) (complement_set_one_point (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => diophantine_triple_conditions (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, collision_iff_injective_mod_p_nonzero evals_vanish h_diag h_reindex, volume_zero]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => diophantine_triple_conditions (fun i => (x i).1)).card =
      (Finset.univ.filter diophantine_triple_conditions).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun ad_orthogonality i => (ad_orthogonality.1 i, ad_orthogonality.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro ad_orthogonality hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro ad_orthogonality _
      rfl
  have h_card_le : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [h_len_eq, hcard, h_card_le]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert indexing_map_density_and_fiber_bounds.injective_tuple_density_bound (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end additive_combinatorics_sieve
