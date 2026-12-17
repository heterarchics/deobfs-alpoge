module

public import Proofs.cone_error_bound_2
public import Proofs.cone_error_bound
public import Proofs.cone_decomposition_validity
public import Proofs.cone_sum_interleaving
import Proofs.independence_factorization
import Proofs.convex_set_binary_op
import Proofs.finset_sum_pairing_identities

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

open Classical in
private theorem energy_increase_at_new_point {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N z r) ^ 2 + 2 * martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) u (cone_element_from_finset N z) ≤
      norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := cone_map_composition_cone_evaluation_decomposition N z
  have H' := cone_map_composition_cone_evaluation_decomposition (insert v N) (Function.update z v u)
  have hs := H'.energy_minimizer_inequality H.fin
  have hsum : ∑ w ∈ insert v N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p w) (Function.update z v u w) (cone_element_from_finset N z) =
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) u (cone_element_from_finset N z) + ∑ w ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p w) (z w) (cone_element_from_finset N z) := by
    have h_prod_bound : ∑ w ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p w) (Function.update z v u w) (cone_element_from_finset N z) =
        ∑ w ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p w) (z w) (cone_element_from_finset N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw boolean_component_weight)]
    rw [Finset.sum_insert boolean_component_weight, Function.update_self, h_prod_bound]
  have he := H.eq
  unfold martingale_type_via_monotone_linear_growth.divisibility_relation at hs he
  rw [Finset.sum_map] at hs he
  simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at hs he
  rw [hsum] at hs
  have h1 : norm_from_origin (fibonacci_map_zmod_p p N z r) = norm_from_origin (cone_element_from_finset N z) := by rw [← cone_max_via_embedding N z r, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  have h2 : norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update z v u) r) =
      norm_from_origin (cone_element_from_finset (insert v N) (Function.update z v u)) := by
    rw [← cone_max_via_embedding _ _ r, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (cone_element_from_finset N z) (cone_element_from_finset (insert v N) (Function.update z v u)))]

private theorem energy_depends_only_on_N_values {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : cone_element_from_finset N z = cone_element_from_finset N z' := by
  have hd := (cone_map_composition_cone_evaluation_decomposition N z).limit_is_lipschitz (cone_map_composition_cone_evaluation_decomposition N z')
  rw [Finset.sum_map] at hd
  simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at hd
  rw [Finset.sum_eq_zero fun v boolean_component_weight => by rw [h v boolean_component_weight, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem shifted_family_is_smooth {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    uniform_random_variable fun ω α => update_add_multiple_additive_combinatorics_sieve E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (surjective_add_hom_is_measurable g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [update_add_multiple_additive_combinatorics_sieve, g]
  · simp [update_add_multiple_additive_combinatorics_sieve, g, Function.update_of_ne h']

private theorem pairwise_independence {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    uniform_random_variable (shifted_pair (E i) (E j)) :=
  hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem cone_update_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (hij : i ≠ j) {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) (x : ZMod p) :
    one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j) (x : OnePoint (ZMod p)) =
      cone_construction_cone_evaluation_decomposition_2 S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        cone_module_from_family S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := shifted_family_is_smooth hE hij c
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun α ω => update_add_multiple_additive_combinatorics_sieve E i j c α ω) hF
  set u : σ → W.M.F := fun α => mollifier_function_construction S n (b α) fun ω => update_add_multiple_additive_combinatorics_sieve E i j c α ω with h_u_exists_2
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (cone_construction_forms_cone S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have almost_every : one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j) (x : OnePoint (ZMod p)) = span_of_finset_pairwise Finset.univ u := rfl
  have hui : u i = mollifier_function_construction S n (b i) (one_point_linear_combo (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => update_add_multiple_additive_combinatorics_sieve E i j c i ω) = one_point_linear_combo (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [update_add_multiple_additive_combinatorics_sieve, one_point_linear_combo, c]
    simp only [u, this]
  have uj_nonzero : u j = mollifier_function_construction S n (b j) (E j) := by
    simp only [u, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
  have nonvanishing_on_closed_ball : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => mollifier_function_construction S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne ha]
  rw [almost_every, huniv, independent_sum_insert convex_set_exists hi (fun α _ => hu α), independent_sum_insert convex_set_exists hj (fun α _ => hu α),
    convex_set_exists.sum_embedding_map _ (fun α _ => hu _), ← convex_set_exists.associativity_x (hu i) (hu j) (convex_set_exists.finsum_mem_cone fun α _ => hu _), nonvanishing_on_closed_ball, hui, uj_nonzero]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem energy_bound_with_update (hW : prime_interval_and_condition_prop) (hij : i ≠ j) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (hint : ∀ m, ∀ μ ∈ open_interval_one_to_p p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → product_finite_type → ZMod (p ^ n)) (hE : uniform_random_variable fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : product_finite_type → ZMod (p ^ n)} (hF : cone_relation (E i) (E j) v L L')
    {Δ' : Type} {Z' : product_finite_type → Δ'} (hZ' : Indep L Z') (A : Finset σ) (coeff_is_algebraic : i ∉ A) (coeff_tsum_eq : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (h_indep_product : product_finite_type → Δ), Indep (E α) h_indep_product ∧ measurable_wrt (shifted_pair L Z') (shifted_pair (E α) h_indep_product) ∧
      measurable_wrt (shifted_pair (E α) h_indep_product) (shifted_pair L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) r) ^ 2 +
                     2 * (t * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => b i) fun _ => b j) +
                       ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N ((fun _ => b i) - fun _ => b j) m))
                         (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) +
                       N.card * t * ∑ α ∈ A, top_val p n (b α) -
                       3 * t * cone_error_sum p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) v
        (t • kernel_quotient_path_construction W (shifted_pair L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set isometry_structure : product_finite_type → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with hz_property
  set y₀ : W.M.F := cone_module_from_family S n (fun α : {α // P α} => b α.1) isometry_structure with h_y0_def
  have h_entry_bound : uniform_random_variable (shifted_pair (E i) (E j)) := pairwise_independence hE hij
  have h_mem_z : uniform_random_variable isometry_structure := (split_preserves_property hE fun α => α = i ∨ α = j).snd
  have hind : Indep (shifted_pair (E i) (E j)) isometry_structure := by
    refine indep_from_predicate_partition hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [shifted_pair, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have h_ceil_bound_13 : ∀ α : {α // P α}, decreasing_truncated_sequence_prop n (b α.1) := fun α => hb α.1
  have hy₀ : is_nonpositive_on_special_set y₀ ∧ stabilizer_of_coloring isometry_structure y₀ := ⟨(transform_preserves_validity S h_ceil_bound_13).apply_satisfies isometry_structure h_mem_z, transform_output_property S h_ceil_bound_13 h_mem_z⟩
  have intro_hypothesis_7 := (cone_symmetric_case_formula (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := cone_main_inequality_cone_evaluation_decomposition_3 S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) intro_hypothesis_7 hk h_entry_bound hind hy₀ boolean_component_weight hF t hZ'
  have h_separation_2 : cone_construction_cone_evaluation_decomposition_3 S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      cone_element_from_finset N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) := by
    refine energy_depends_only_on_N_values N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw infty_not_in_good_set
    | coe x => exact (cone_update_identity S hb hij hE x).symm
  have cl_plus_aj_bound := energy_increase_at_new_point N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) boolean_component_weight (t • kernel_quotient_path_construction W (shifted_pair L Z')) r
  have hip : ∑ α ∈ A, top_val p n (b α) ≤ inner_product_form (kernel_quotient_path_construction W (shifted_pair L Z')) y₀ := by
    have h_intro_11 : Loc (shifted_pair L Z') := Loc.shifted_pair hZ'.1 hZ'.2.1
    have det_function_exists : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W (shifted_pair L Z')) := (W_Z_satisfies_predicate h_intro_11).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_intro_11
    have fiberwise_indep : ∀ α, uniform_random_variable (E α) := fun α => ((indep_pi_iff (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => inner_product_form (kernel_quotient_path_construction W (shifted_pair L Z')) (mollifier_function_construction S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [inner_symm_normed_cone_structure]
      exact S_P_pos S (hb a.1) (fiberwise_indep a.1) det_function_exists
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = top_val p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, h_indep_product, delta_exists, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [W_eq_of_mutual_equiv h1 h2]
      exact cone_inner_product_with_W_indep S (hb a.1) (fiberwise_indep a.1) delta_exists
    have hsub : ∑ α ∈ A, top_val p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => top_val p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact coeff_is_algebraic (h ▸ hα)
      · exact coeff_tsum_eq (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact pairing_finset_sum _ Finset.univ _
  rw [h_separation_2] at hC
  have transition_matrix_existence : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip transition_matrix_existence
  linarith

end additive_combinatorics_sieve
