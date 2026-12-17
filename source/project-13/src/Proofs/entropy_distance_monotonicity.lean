import Proofs.finite_field_poly_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [size_parameter_class]

namespace over_norm_bound

section lists

theorem list_sum_factor_constant {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem filter_sum_as_conditional {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem finset_filter_sum_eq_finset_sum {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filter_sum_as_conditional, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section lift_poly_with_tau_coefficients
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → witt_vector_over_Zp p}

theorem distance_nonneg_entropy_distance_monotonicity (h1 : axiom_distance_properties) (x x' : boolean_formula (move_type ι V)) : 0 ≤ normalized_eval_ratio p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem entropy_zero_when_domination_fails (h1 : axiom_distance_properties) {x x' : boolean_formula (move_type ι V)}
    (h : term_to_submodule p dep N y x' ≤ term_to_submodule p dep N y x) :
    normalized_eval_ratio p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem distance_triangle_inequality_entropy_distance_monotonicity (h1 : axiom_distance_properties) (x x' x'' : boolean_formula (move_type ι V)) :
    normalized_eval_ratio p dep N y x x'' ≤ normalized_eval_ratio p dep N y x x' + normalized_eval_ratio p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem distance_infimum_inequality (h1 : axiom_distance_properties) (x x' x'' : boolean_formula (move_type ι V)) :
    normalized_eval_ratio p dep N y x (x' ⊓ x'') ≤ normalized_eval_ratio p dep N y x x' + normalized_eval_ratio p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem atom_entropy_monotone_in_index_set (hloc : axiom_distance_monotone) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    term_to_submodule p dep N y (.atom (.t v T θ)) ≤ term_to_submodule p dep N y (.atom (.t w T' θ)) := by
  show (comap_submodule_graded_ideal_witt_constructions dep _ (y v) (indicator_function_graded_ideal_witt_constructions T) (θ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype ≤
    (comap_submodule_graded_ideal_witt_constructions dep _ (y w) (indicator_function_graded_ideal_witt_constructions T') (θ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem fold_le_list_element {x₀ b : boolean_formula (move_type ι V)} {l : List (boolean_formula (move_type ι V))} (hb : b ∈ l) :
    term_to_submodule p dep N y (boolean_formula.supList x₀ l) ≤ term_to_submodule p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change term_to_submodule p dep N y a ⊓ term_to_submodule p dep N y (boolean_formula.supList x₀ t) ≤ term_to_submodule p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end lift_poly_with_tau_coefficients

theorem weighted_length_bound_simplification {ι V : Type} {len : boolean_formula (move_type ι V) → boolean_formula (move_type ι V) → ℝ} {r : rule_2 ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    list_sum_factor_constant r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem bound_on_degree_function (hn : 0 < n) (l : diagram_energy_bounds ι κ φ s) : node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := by
  rcases l with m | c | twisted_determinant | valuation_ratio_of_bases | u <;> simp [node_weight_hilbert_nullstellensatz_core]; omega

theorem mem_finset_construction (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : diagram_energy_bounds ι κ φ s) ∈ (prefix_filter_set κ i : Finset (diagram_energy_bounds ι κ φ s)) := by
  simp [prefix_filter_set]

theorem finset_subset_of_le {i j : Fin s} (h : j ≤ i) : (prefix_filter_set κ j : Finset (diagram_energy_bounds ι κ φ s)) ⊆ prefix_filter_set κ i := by
  intro l hl
  rcases l with m | c | twisted_determinant | ⟨j', m⟩ | u <;> simp [prefix_filter_set] at hl ⊢
  exact hl.trans h

theorem subset_of_support_in_finset (i : Fin s) : (special_nodes_set κ : Finset (diagram_energy_bounds ι κ φ s)) ⊆ prefix_filter_set κ i := by
  intro l hl
  rcases l with m | c | twisted_determinant | ⟨j', m⟩ | u <;> simp [prefix_filter_set, special_nodes_set] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem eval_congruence_preserves_result {z : ι → witt_vector_over_Zp p} {ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)} {pl : ℕ → ι}
    {v w : message_type ι s (block_count_from_fintype ι n s k)} {l : diagram_energy_bounds ι κ Unit s}
    (h : truncated_witt_component (s := s) (k := k) n z ρ pl v l = truncated_witt_component (s := s) (k := k) n z ρ pl w l) :
    dual_truncated_witt_component (s := s) (k := k) n z ρ pl v l = dual_truncated_witt_component (s := s) (k := k) n z ρ pl w l := by
  simp only [dual_truncated_witt_component, tree_lift_data.iterated_frobenius, h]

theorem eval_eq_for_inl_inl_when_j_le_i (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : diagram_energy_bounds ι κ Unit s) (hl : l ∈ (prefix_filter_set κ j : Finset (diagram_energy_bounds ι κ Unit s))) :
    truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [prefix_filter_set] at hl; simp [truncated_witt_component, hl, hl.trans h])

theorem eval_eq_for_inl_and_inr_inl (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : diagram_energy_bounds ι κ Unit s) (hl : l ∈ (special_nodes_set κ : Finset (diagram_energy_bounds ι κ Unit s))) :
    truncated_witt_component (s := s) (k := k) n z ρ pl (.inl ()) l =
        truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [special_nodes_set] at hl <;> rfl

def eval_aux_polynomial_entropy_distance_monotonicity {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i : Fin s) :
    diagram_energy_bounds ι κ Unit s → MvPolynomial (Fin d) (witt_vector_over_Zp p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem eval_substitution_matches {d : ℕ} (e : ι ≃ Fin d) (z : ι → witt_vector_over_Zp p)
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (l : diagram_energy_bounds ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : witt_vector_over_Zp p)) (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i l) =
      truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [eval_aux_polynomial_entropy_distance_monotonicity, truncated_witt_component] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem eval_at_z_matches {d : ℕ} (e : ι ≃ Fin d) {z : ι → witt_vector_over_Zp p}
    {ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : diagram_energy_bounds ι κ Unit s) :
    eval (fun a => z (e.symm a)) (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i l) =
      truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [eval_aux_polynomial_entropy_distance_monotonicity, truncated_witt_component] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem entropy_bound_by_max_index (hloc : axiom_distance_monotone) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (base_atom_hilbert_nullstellensatz_core (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
          (atom_construction_hilbert_nullstellensatz_core_3 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  atom_entropy_monotone_in_index_set hloc (subset_of_support_in_finset i) (fun l hl => eval_congruence_preserves_result (eval_eq_for_inl_and_inr_inl z ρ pl i l hl))

theorem entropy_monotone_in_index (hloc : axiom_distance_monotone) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (atom_construction_hilbert_nullstellensatz_core_3 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
          (atom_construction_hilbert_nullstellensatz_core_3 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  atom_entropy_monotone_in_index_set hloc (finset_subset_of_le h) (fun l hl => eval_congruence_preserves_result (eval_eq_for_inl_inl_when_j_le_i z ρ pl h l hl))

theorem entropy_bound_via_sz_k (h_deformation : axiom_distance_evaluation_bound size_parameter_class.clamped_quantized_step) (hL : good_state_structure ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → witt_vector_over_Zp p} {ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : size_parameter_class.sz k < p) {N : ℝ}
    (hN : (size_parameter_class.sz k : ℝ) ≤ N)
    (i : Fin s) :
    term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (atom_collection (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
          (atom_construction_hilbert_nullstellensatz_core_3 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < size_parameter_class.sz k := by exact_mod_cast
                                                        (show 0 < size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)
  have h_pos_n : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_intro_var_19 : size_parameter_class.clamped_quantized_step (Fintype.card ι) n (ceil_ratio_k k s) < p := lt_trans hL.clamped_quantized_step hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((ceil_ratio_k k s : ℕ) : ℝ) * (base_scale_factor k s * N) := by
    have h0 : (k : ℝ) / base_scale_factor k s ≤ ceil_ratio_k k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have total_coeff_degree : ∀ l, (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [eval_aux_polynomial_entropy_distance_monotonicity, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [eval_aux_polynomial_entropy_distance_monotonicity, totalDegree_X]; exact hk
    · simp only [eval_aux_polynomial_entropy_distance_monotonicity]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [eval_aux_polynomial_entropy_distance_monotonicity]
  intro q hq
  change (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i))) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (base_scale_factor k s * N)
  have hQ : (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ size_parameter_class.clamped_quantized_step (Fintype.card ι) n (ceil_ratio_k k s)) →
      (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (tree_lift_data.iterated_frobenius (fun l => n - node_weight_hilbert_nullstellensatz_core ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : witt_vector_over_Zp p)) (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i l))
        (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (base_scale_factor k s * N + base_scale_factor k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (cycle_depth_indicator ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (block_count_from_fintype ι n s k + 1) := cast_fin_index g₀
    have hg : ∀ a, ((ω a : ℤ) : witt_vector_over_Zp p) = ((g (e.symm a) : ℕ) : witt_vector_over_Zp p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun l => eval (fun a => ((ω a : ℤ) : witt_vector_over_Zp p)) (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i l)) =
        truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact eval_substitution_matches e z ρ pl i g l
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    unfold atom_collection at hq
    have hmem := fold_le_list_element (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (N := N)
      (y := dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i))
          (2 * base_scale_factor k s * N) at hmem
    rwa [show 2 * base_scale_factor k s * N = base_scale_factor k s * N + base_scale_factor k s * N by ring] at hmem
  have key := h_deformation (Fintype.card ι) n (ceil_ratio_k k s) p h_intro_var_19 (diagram_energy_bounds ι κ Unit s) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)
    (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i) k (prefix_filter_set κ i) N (base_scale_factor k s * N) (base_scale_factor k s * N) q (bound_on_degree_function hn) total_coeff_degree
    (mul_pos hθ h_pos_n) hM hQ hgr (fun a => z (e.symm a))
  have h_eval_eq_2 : (fun l => eval (fun a => z (e.symm a)) (eval_aux_polynomial_entropy_distance_monotonicity e ρ pl i l)) =
      truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (eval_at_z_matches e pl i fun c => (hρ c).2)
  rw [h_eval_eq_2] at key
  exact key

end main

section sz_lower_bound_and_log_inequality

def quadratic_over_linear_bound (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k)

def inverse_sz_product_bound (k s : ℕ) : ℝ := 1 / ((size_parameter_class.sz k : ℝ) * (geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k))

theorem inverse_twelve_k_sq_positive {k : ℕ} (hk : 1 ≤ k) : 0 < inverse_twelve_k_sq k := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  unfold inverse_twelve_k_sq
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos transition_matrix_existence 2))

theorem over_k_sq_le_one {k : ℕ} (hk : 1 ≤ k) : inverse_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ from_membership
  rw [div_le_one (by linarith)]
  unfold inverse_twelve_k_sq
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem succ_pos_submodule_weight_bounds {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < geometric_decay_term_power_sum_bounds k s j := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  unfold geometric_decay_term_power_sum_bounds
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold k_sq_plus_k_hilbert_nullstellensatz_core
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) transition_matrix_existence))
  · exact pow_pos (div_pos (inverse_twelve_k_sq_positive hk) (pow_pos transition_matrix_existence 2)) _

theorem g_k_s_monotone_in_j {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : geometric_decay_term_power_sum_bounds k s 1 ≤ geometric_decay_term_power_sum_bounds k s j := by
  unfold geometric_decay_term_power_sum_bounds
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold k_sq_plus_k_hilbert_nullstellensatz_core; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (inverse_twelve_k_sq_positive hk).le (sq_nonneg _)) (over_k_sq_le_one hk) (by omega)

end sz_lower_bound_and_log_inequality

end over_norm_bound

open over_norm_bound in
theorem over_instance_main : over_norm_bound := by
  intro h1 hloc h_deformation ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN h_scaled_bound_5 factorial_smul_divided_power sieve_nonzero_cond hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := inverse_twelve_k_sq_positive hk
  have hc1 : 0 < geometric_decay_term_power_sum_bounds k s 1 := succ_pos_submodule_weight_bounds hk one_ne_zero
  have r_nonneg : (0 : ℝ) < size_parameter_class.sz k := by exact_mod_cast
                                                              (show 0 < size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)
  have hA : 0 ≤ quadratic_over_linear_bound k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ inverse_sz_product_bound k s := (one_div_pos.2 (mul_pos r_nonneg (mul_pos hc1 he))).le
  set Y := dual_truncated_witt_component (s := s) (k := k) n z ρ pl
  have h_dp_eq_dq : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact factorial_smul_divided_power i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n ⟨j, h⟩) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact distance_nonneg_entropy_distance_monotonicity h1 _ _
    · exact le_rfl
  have quadratic_form_decomp : ∀ i : Fin s, normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (base_atom_hilbert_nullstellensatz_core κ n) = 0 :=
    fun i => entropy_zero_when_domination_fails h1 (entropy_bound_by_max_index hloc z ρ pl N i)
  have main_implication_2 : ∀ i j : Fin s, j ≤ i → normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (atom_construction_hilbert_nullstellensatz_core_3 κ n j) = 0 :=
    fun i j h => entropy_zero_when_domination_fails h1 (entropy_monotone_in_index hloc z ρ pl N h)
  have h_s_upper_bound : ∀ i : Fin s, normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (atom_collection κ n i) = 0 :=
    fun i => entropy_zero_when_domination_fails h1 (entropy_bound_via_sz_k h_deformation hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (recursive_intersection κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (quadratic_form_decomp i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [recursive_intersection]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (distance_infimum_inequality h1 _ _ _).trans ?_
      have h2' := distance_triangle_inequality_entropy_distance_monotonicity (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (N := N) (y := Y) h1
          (atom_construction_hilbert_nullstellensatz_core_3 κ n i)
        (atom_construction_hilbert_nullstellensatz_core_3 κ n ⟨j, hjs⟩) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, hjs⟩)
      rw [main_implication_2 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have reduce_polynomial_identity_to_S : ∀ i : Fin s, r i ≤ quadratic_over_linear_bound k * ∑ j ∈ Finset.range i, r j + inverse_sz_product_bound k s := by
    intro i
    rw [hrj i]
    have hD : normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (distance_infimum_inequality h1 _ _ _).trans ?_
      rw [quadratic_form_decomp i, add_zero]
      refine (distance_infimum_inequality h1 _ _ _).trans ?_
      rw [h_s_upper_bound i, add_zero]
      exact hpre i i le_rfl
    have hD0 := distance_nonneg_entropy_distance_monotonicity (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (N := N) (y := Y) h1 (atom_construction_hilbert_nullstellensatz_core_3 κ n i)
      (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)
    have h_log_height_nonneg_3 := distance_nonneg_entropy_distance_monotonicity (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (N := N) (y := Y) h1 (atom_construction_hilbert_nullstellensatz_core_3 κ n i)
        (rule_kernel_hilbert_nullstellensatz_core κ n x i)
    have hmem : construct_indexed_element_from_configuration κ n x i (recursive_intersection κ n x i) ∈ (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((construct_indexed_element_from_configuration κ n x i (recursive_intersection κ n x i)).pl.map fun f =>
        dp (construct_indexed_element_from_configuration κ n x i (recursive_intersection κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) := by
      simp only [construct_indexed_element_from_configuration, List.map_map, Function.comp_def, h_dp_eq_dq]
      exact finset_filter_sum_eq_finset_sum _ _
    have h_sum_filter : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) - affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)) *
          normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) *
          normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n) + 1 /
              (size_parameter_class.sz k : ℝ) := by
      have h := weighted_length_bound_simplification (len := normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y)
          (o := (.inl () : message_type ι s (block_count_from_fintype ι n s k)))
        (dp := dp) (e := 1 / (size_parameter_class.sz k : ℝ))
        (D := normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨pair_zero_eq_encode_decode_state, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pair_zero_eq_encode_decode_state, -, rfl⟩ := List.mem_map.1 hf
          exact entropy_zero_when_domination_fails h1 (atom_entropy_monotone_in_index_set hloc
              (Finset.singleton_subset_iff.2 (mem_finset_construction i i pair_zero_eq_encode_decode_state))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have component_at_i := sieve_nonzero_cond.2.2 i
    have hc : geometric_decay_term_power_sum_bounds k s 1 ≤ geometric_decay_term_power_sum_bounds k s (i + 1) := g_k_s_monotone_in_j hk (by omega)
    have hcpos : 0 < geometric_decay_term_power_sum_bounds k s (i + 1) := succ_pos_submodule_weight_bounds hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)
    set X := normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
    set D := normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N Y (atom_construction_hilbert_nullstellensatz_core_3 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)
    set cost_structure := ∑ j ∈ Finset.range i, r j
    set c := geometric_decay_term_power_sum_bounds k s (i + 1)
    have h3 : c * inverse_twelve_k_sq k * X ≤ c * (k : ℝ) ^ 2 / 3 * cost_structure + 1 / (size_parameter_class.sz k : ℝ) := by
      have h4 : c * inverse_twelve_k_sq k * X ≤ (S0 - affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [sieve_nonzero_cond.2.1 i]) h_log_height_nonneg_3
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * cost_structure :=
          mul_le_mul component_at_i hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * inverse_twelve_k_sq k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * inverse_twelve_k_sq k * (quadratic_over_linear_bound k * cost_structure + inverse_sz_product_bound k s) =
        c * (k : ℝ) ^ 2 / 3 * cost_structure + c / ((size_parameter_class.sz k : ℝ) * geometric_decay_term_power_sum_bounds k s 1) := by
      have coroot_commutes_with_other_e : inverse_twelve_k_sq k ≠ 0 := he.ne'
      have h_geom_decay_ne_zero : geometric_decay_term_power_sum_bounds k s 1 ≠ 0 := hc1.ne'
      have hR' : (size_parameter_class.sz k : ℝ) ≠ 0 := r_nonneg.ne'
      unfold quadratic_over_linear_bound inverse_sz_product_bound
      field_simp
    have e2 : 1 / (size_parameter_class.sz k : ℝ) ≤ c / ((size_parameter_class.sz k : ℝ) * geometric_decay_term_power_sum_bounds k s 1) := by
      rw [div_le_div_iff₀ r_nonneg (mul_pos r_nonneg hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_sum_bound_13 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + inverse_sz_product_bound k s ≤
      (quadratic_over_linear_bound k + 2) ^ j * inverse_sz_product_bound k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ quadratic_over_linear_bound k * ∑ j' ∈ Finset.range j, r j' + inverse_sz_product_bound k s := reduce_polynomial_identity_to_S ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ quadratic_over_linear_bound k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := reduce_polynomial_identity_to_S i
  have reduction_coordinate_height_dichotomy := h_sum_bound_13 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by linarith : (0 : ℝ) ≤ quadratic_over_linear_bound k + 2)
  have h_ih_result : growth_factor_expr k s i / (size_parameter_class.sz k : ℝ) = (quadratic_over_linear_bound k + 2) ^ ((i : ℕ) + 1) * inverse_sz_product_bound k s := by
    unfold growth_factor_expr quadratic_over_linear_bound inverse_sz_product_bound
    rw [mul_one_div, div_div]
    ring
  rw [h_ih_result, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
