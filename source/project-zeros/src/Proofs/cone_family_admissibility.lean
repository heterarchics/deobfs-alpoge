module

public import Proofs.weighted_smul_module
public import Proofs.entropy_distance_bounds_2
public import Proofs.entropy_mutual_info_bounds
public import Proofs.binomial_triangular_matrix
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.group_action_independence
public import Proofs.equidistribution_relabeling
public import Proofs.uniform_random_var_equiv
public import Proofs.convex_projection_geometry_2
public import Proofs.convex_sum_pairing_bounds
public import Proofs.zmod_outer_measure
public import Proofs.backward_recurrence
public import Proofs.additive_combinatorics_sieve_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.admissible_system_maps

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction
open entropy_decomposition_determinant.module_map_teichmuller Matrix katet_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section Gen
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type}

theorem finite_sum_in_submonoid (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : span_of_finset_pairwise s u ∈ S := by
  unfold span_of_finset_pairwise
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem scalar_mul_distributes_over_finite_sum (g : equiv_relabeling_as_monodromy_matrix) (s : Finset ι) (u : ι → W.M.F) : g • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => g • u i := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp [smul_zero_eq_zero_indexed_family_kernel_3]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_add_distributive, ih]

theorem product_metric_triangle (s : Finset ι) (u u' : ι → W.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold span_of_finset_pairwise
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem elementary_map_preserves_property {Z : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (u : ℤ) :
    uniform_random_variable fun o => binomial_power_matrix (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (binomial_lower_triangular_matrix r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨binomial_lower_triangular_matrix r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show binomial_lower_triangular_matrix r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (binomial_lower_triangular_matrix r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

theorem equivalence_of_system_maps {a : mono_data r} (ha : all_satisfy_predicate n a) (v : option_int_type) :
    Eqv fun Z : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => cone_family_by_option_int (w.sys P h7) n a Z v := by
  intro g Z one_point_weighted_sum_probabilistic_independence_bounds
  cases v with
  | none => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z one_point_weighted_sum_probabilistic_independence_bounds
  | some u => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity (w.sys P h7) ha).eqv g _ (elementary_map_preserves_property P n one_point_weighted_sum_probabilistic_independence_bounds u)

theorem system_map_lipschitz_bound {a : mono_data r} (ha : all_satisfy_predicate n a) {ϱ : ℝ≥0} (h_kernel_cond : ∀ i, ∀ μ ∈ open_interval_one_to_p (P : ℕ), a i 0 μ ≤ ϱ)
    (v : option_int_type) {Z₁ Z₂ : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : uniform_random_variable Z₁) (h₂ : uniform_random_variable Z₂) :
    dist (cone_family_by_option_int (w.sys P h7) n a Z₁ v) (cone_family_by_option_int (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact additive_combinatorics_sieve.Cone.cone_lipschitz_in_F (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => h_kernel_cond (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (additive_combinatorics_sieve.Cone.cone_lipschitz_in_F (w.sys P h7) ha h_kernel_cond (elementary_map_preserves_property P n h₁ u) (elementary_map_preserves_property P n h₂ u)).trans ?_
    gcongr
    refine entropy_deterministic_map ((h₁.1.shifted_pair h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [binomial_power_matrix, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section data_structure_indexed_norm_entropy_fiber
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem slice_preserves_admissibility {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) (φ : Φ) :
    uniform_random_variable fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (surjective_add_hom_is_measurable (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem group_action_commutes_with_aggregate (h7 : 7 ≤ (P : ℕ)) (a : Φ → mono_data r) (ha : ∀ φ, all_satisfy_predicate n (a φ)) (v : option_int_type)
    {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) (g : equiv_relabeling_as_monodromy_matrix) :
    g • conditional_system_evaluation (w := w) P n a E v = conditional_system_evaluation (w := w) P n a (loc_action g E) v := by
  unfold conditional_system_evaluation
  simp only [h7, ↓reduceDIte]
  rw [scalar_mul_distributes_over_finite_sum]
  refine finset_sum_congr_modular_pair_constructions fun φ _ => ?_
  exact equivalence_of_system_maps P h7 n (ha φ) v g _ (slice_preserves_admissibility P n hE φ)

theorem aggregate_map_lipschitz_bound (h7 : 7 ≤ (P : ℕ)) (a : Φ → mono_data r) (ha : ∀ φ, all_satisfy_predicate n (a φ)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ φ i, ∀ μ ∈ open_interval_one_to_p (P : ℕ), a φ i 0 μ ≤ ϱ) (v : option_int_type)
    {E₁ E₂ : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : uniform_random_variable E₁) (h₂ : uniform_random_variable E₂) :
    dist (conditional_system_evaluation (w := w) P n a E₁ v) (conditional_system_evaluation (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold conditional_system_evaluation
  simp only [h7, ↓reduceDIte]
  refine (product_metric_triangle _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (system_map_lipschitz_bound P h7 n (ha φ) (h_kernel_cond φ) v (slice_preserves_admissibility P n h₁ φ) (slice_preserves_admissibility P n h₂ φ)).trans ?_
  gcongr
  refine entropy_deterministic_map ((h₁.1.shifted_pair h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end data_structure_indexed_norm_entropy_fiber

section corner_distance_structure
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem orbit_point_near_fixed_point {Γ : Type} (Z : product_finite_type → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, stabilizer_of_coloring Z q ∧ dist q u ≤ η := by
  let G : Subgroup equiv_relabeling_as_monodromy_matrix := stab_u_alpha (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : equiv_relabeling_as_monodromy_matrix)⟩
  have hK : closed_convex_nonempty (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, q_le_u⟩ := fixed_point_projection_bound_convex_geometry_busemann (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (action_fix_iff_stabilizer.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, action_fix_iff_stabilizer.1 hc⟩, q_le_u⟩

end corner_distance_structure


section section_scope_3

theorem independent_implies {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : product_finite_type → ∀ α, ZMod (q α)} (hA : uniform_random_variable A) : mutually_independent fun α o => A o α := by
  have hU : uniform_random_variable fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (independent_projection_additive_combinatorics_sieve hU α).1, fun c => ?_⟩
  have h1 : probability_x (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, probability_x (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(independent_projection_additive_combinatorics_sieve hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem component_extraction_preserves_admissibility {A : product_finite_type → ∀ α, ZMod (Q α)} (hA : uniform_random_variable A) (i : ℕ) :
    uniform_random_variable fun o => restrict_zmod_family i (A o) := by
  classical
  refine hA.comp (surjective_add_hom_is_measurable (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem existence_of_approximate_fixed_point (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : product_finite_type → ∀ α, ZMod (Q α)} (hA : uniform_random_variable A) :
    is_nonpositive_on_special_set (weighted_sum_module_element (w := w) P ρ₀ A) ∧ stabilizer_of_coloring A (weighted_sum_module_element (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_normed_set_containing_family (W := W) (independent_implies hA) (x := fun α => kernel_quotient_path_construction W fun o => A o α)
    fun α => ⟨loc_implies_of_construction (hL α), W_Z_satisfies_predicate (hL α)⟩
  have height_bound_bilinear : ∀ i, kernel_quotient_path_construction W (fun o => restrict_zmod_family i (A o)) ∈ 𝒦 := fun i => by
    have hU := component_extraction_preserves_admissibility hA i
    have h_one_le_pow_13 : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => restrict_zmod_family i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := additive_combinatorics_sieve.scale_one_gives_second W (independent_implies hU) h_one_le_pow_13
    rw [show (kernel_quotient_path_construction W fun o => restrict_zmod_family i (A o)) = kernel_quotient_path_construction W (fun ω j => restrict_zmod_family i (A ω) j) from rfl, ← hm]
    exact finite_sum_in_submonoid 𝒦 cone_indep_bounds.zero cone_indep_bounds.box _ _ fun p _ => cone_indep_bounds.smul _ _ (hmem (p.1, p.2.1))
  have cubic_diophantine_bound_for_helper_fn : kernel_quotient_path_construction W A ∈ 𝒦 := by
    have hm := additive_combinatorics_sieve.scale_one_gives_second W (independent_implies hA) hL
    rw [show kernel_quotient_path_construction W A = kernel_quotient_path_construction W (fun ω j => A ω j) from rfl, ← hm]
    exact finite_sum_in_submonoid 𝒦 cone_indep_bounds.zero cone_indep_bounds.box _ _ fun p _ => cone_indep_bounds.smul _ _ (hmem p)
  have aeval_in_k0 : weighted_sum_module_element (w := w) P ρ₀ A ∈ 𝒦 :=
    cone_indep_bounds.box _ (finite_sum_in_submonoid 𝒦 cone_indep_bounds.zero cone_indep_bounds.box _ _ fun i _ => height_bound_bilinear i) _ (cone_indep_bounds.smul _ _ cubic_diophantine_bound_for_helper_fn)
  refine ⟨hN _ aeval_in_k0, ?_⟩
  have hS0 : stabilizer_of_coloring A (0 : W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have h_exists_bound_2 : ∀ x : W.M.F, stabilizer_of_coloring A x → ∀ y : W.M.F, stabilizer_of_coloring A y → stabilizer_of_coloring A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [smul_add_distributive, hx g hg, hy g hg]
  have h_s_exists : ∀ (c : ℝ≥0) (x : W.M.F), stabilizer_of_coloring A x → stabilizer_of_coloring A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine h_exists_bound_2 _ (finite_sum_in_submonoid {y | stabilizer_of_coloring A y} hS0 h_exists_bound_2 _ _ fun i _ => ?_) _ (h_s_exists _ _ (W_Z_satisfies_predicate hA.1))
  exact (W_Z_satisfies_predicate (hA.1.comp fun x => restrict_zmod_family i x)).mono fun o o' h => by simp only [Function.comp, h]

end section_scope_3


section entropy_threshold_condition
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem approximation_error_bound_admissible_system_maps {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (P : Nat.Primes) (h_weighted_homog_sum : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : uniform_random_variable E)
    (h_eval_ne_prob : ∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : equiv_relabeling_as_monodromy_matrix) (hg : loc_action g X = X) :
    √(H fun o => E o - loc_action g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have h_witness_6 : loc_action g R = R := by
    show (fun o α => (((loc_action g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have factorization_eq : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := probability_x fun o => E o ≠ R o with hπ₁
  have pi_one_bound : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ probability_x (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          additive_combinatorics_sieve.uniform_zmod_outer_measure.outer_measure_monotone_uniform_zmod_outer_measure fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), probability_x (fun o => E o α ≠ R o α) :=
          additive_combinatorics_sieve.outer_measure_subadditivity_finite_independence_outer_measure _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => h_eval_ne_prob α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : probability_x (fun o => loc_action g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.shifted_pair factorization_eq).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← prob_action_invariant g hloc]
    congr 1
    funext o
    show (loc_action g E o ≠ R o) = (loc_action g E o ≠ loc_action g R o)
    rw [h_witness_6]
  set D := fun o => E o - loc_action g E o with hD
  have log_ratio_nonneg_2 : Loc D := (hLE.shifted_pair (hE.loc_action g).1).comp fun x => x.1 - x.2
  set π := probability_x fun o => D o ≠ 0 with hπ
  have h_val_div_bound : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ probability_x (fun o => E o ≠ R o ∨ loc_action g E o ≠ R o) :=
          additive_combinatorics_sieve.uniform_zmod_outer_measure.outer_measure_monotone_uniform_zmod_outer_measure fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + probability_x (fun o => loc_action g E o ≠ R o) := additive_combinatorics_sieve.uniform_zmod_outer_measure.outer_measure_union_le_add _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := entropy_bound_by_cardinality log_ratio_nonneg_2 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have g_nonzero_tau := sc.tau_positive_2
  have hu := spectral_character_approximation.zmod_equidistribution_main.auxiliary_scalar_inequalities.T_pow_one_thousandth_le_T eval2_homogeneous_scaling_compatible_embedding_lifting
  have hc3 := spectral_character_approximation.zmod_equidistribution_main.auxiliary_scalar_inequalities.tau_T_cubed_le_e_fourth (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with h_u_exists_2
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have log_witness_bound : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_log_bound_7 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_diag
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ u := eval2_homogeneous_scaling_compatible_embedding_lifting.2.1
  have h_remaining_assumption : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left h_log_bound_7 (Nat.cast_nonneg _)) h_sep
  have h_comap_eq : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have l_pos : 0 ≤ L := by rw [h_comap_eq]; positivity
  have h_lo : L ≤ u * u := by
    rw [h_comap_eq]
    exact mul_le_mul hnm h_remaining_assumption (by positivity) hu0
  have pi_ne_zero_2 : 0 ≤ π := independent_family_measure.nonneg_modular_update_probability _
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_not_unit : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := h_val_div_bound.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have h_component_weight_3 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have reindexed_eq_t : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right g_nonzero_tau.le (one_le_pow₀ (by linarith))
    linarith
  have hu_basis : u ≤ sc.T := by linarith
  have h_level_bound : π ≤ sc.τ := by
    refine h_not_unit.trans ?_
    rw [div_le_iff₀ h_t_pos_2]
    nlinarith
  have proj_complement_in_span : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul h_not_unit h_lo l_pos (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h_t_pos_2]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul hu_basis hu_basis hu0 (by linarith)
        exact mul_le_mul this hu_basis hu0 (by positivity)
      have iterated_tower_bounds_2 : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos h_t_pos_2 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 g_nonzero_tau.le]
    linarith
  have approximation_bound_transfer := spectral_character_approximation.zmod_equidistribution_main.auxiliary_scalar_inequalities.bin_entropy_pi_plus_pi_L_bound (sc := sc) pi_ne_zero_2 (h_level_bound.trans reindexed_eq_t) proj_complement_in_span
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans approximation_bound_transfer
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.chain_edge_lengths_positive])

end entropy_threshold_condition


end spectral_character_approximation.admissible_system_maps
