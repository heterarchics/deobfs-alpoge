import Proofs.parametrization_transfer
import Proofs.graded_ideal_witt_constructions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [size_bound_class]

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

section formally_smooth_fraction_ring_case
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem distance_nonneg_hilbert_nullstellensatz_core (h1 : spectrum_map_composition) (x x' : boolean_formula (move_type ι V)) : 0 ≤ height_data_distance p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem distance_eq_zero_of_le (h1 : spectrum_map_composition) {x x' : boolean_formula (move_type ι V)} (h : submodule_from_lattice p dep N y x' ≤ submodule_from_lattice p dep N y x) :
    height_data_distance p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem distance_triangle_inequality_hilbert_nullstellensatz_core (h1 : spectrum_map_composition) (x x' x'' : boolean_formula (move_type ι V)) :
    height_data_distance p dep N y x x'' ≤ height_data_distance p dep N y x x' + height_data_distance p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem distance_inf_inequality (h1 : spectrum_map_composition) (x x' x'' : boolean_formula (move_type ι V)) :
    height_data_distance p dep N y x (x' ⊓ x'') ≤ height_data_distance p dep N y x x' + height_data_distance p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem atom_measure_monotone_subset (h1f : congruence_monotonicity_bound) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    submodule_from_lattice p dep N y (.atom (.t v T θ)) ≤ submodule_from_lattice p dep N y (.atom (.t w T' θ)) := by
  show (comap_submodule_graded_ideal_witt_constructions dep _ (int_to_witt_vector p _ (y v)) (indicator_function_graded_ideal_witt_constructions T) (θ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype ≤
    (comap_submodule_graded_ideal_witt_constructions dep _ (int_to_witt_vector p _ (y w)) (indicator_function_graded_ideal_witt_constructions T') (θ * N)).comap (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem min_measure_le_each {x₀ b : boolean_formula (move_type ι V)} {l : List (boolean_formula (move_type ι V))} (hb : b ∈ l) :
    submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) ≤ submodule_from_lattice p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submodule_from_lattice p dep N y a ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ t) ≤ submodule_from_lattice p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem weighted_sum_bound_hilbert_nullstellensatz_core {r : rule_2 ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * height_data_distance p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (height_data_distance p dep N y r.S f.P + height_data_distance p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, height_data_distance p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, height_data_distance p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * height_data_distance p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (height_data_distance p dep N y r.S f.P + height_data_distance p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    list_sum_factor_constant r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => height_data_distance p dep N y r.S f.P + height_data_distance p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end formally_smooth_fraction_ring_case

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem index_bound_by_n (hn : 0 < n) (l : diagram_energy_bounds ι κ φ s) : node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := by
  rcases l with m | c | twisted_determinant | valuation_ratio_of_bases | u <;> simp [node_weight_hilbert_nullstellensatz_core] <;> omega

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

def rename_to_finite_vars {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    diagram_energy_bounds ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def eval_generator (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    diagram_energy_bounds ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_rename_commutes_hilbert_nullstellensatz_core {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : diagram_energy_bounds ι κ φ s) :
    eval (fun a => w (e.symm a)) (rename_to_finite_vars e ρ u i l) = eval_generator ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [rename_to_finite_vars, eval_generator] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem eval_via_fin_embedding (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (l : diagram_energy_bounds ι κ φ s) :
    evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = eval_generator ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [evaluate_y_over_D, eval_generator]; split_ifs <;> rfl)

theorem congruence_mod_pn (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : diagram_energy_bounds ι κ φ s) :
    eval_generator ρ u i z l ≡ evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [eval_generator, evaluate_y_over_D]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem equal_for_le_indices (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : diagram_energy_bounds ι κ φ s) (hl : l ∈ (prefix_filter_set κ j : Finset (diagram_energy_bounds ι κ φ s))) :
    evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl j)) l = evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [prefix_filter_set] at hl; simp [evaluate_y_over_D, hl, hl.trans h])

theorem equal_base_case (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : diagram_energy_bounds ι κ φ s) (hl : l ∈ (special_nodes_set κ : Finset (diagram_energy_bounds ι κ φ s))) :
    evaluate_y_over_D (s := s) (k := k) n z ρ u (.inl ()) l = evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [special_nodes_set] at hl <;> rfl

theorem congruence_from_equal (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ} (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u))
    {v w : message_type ι s (block_count_from_fintype ι n s k)} {l : diagram_energy_bounds ι κ φ s}
    (h : evaluate_y_over_D (s := s) (k := k) n z ρ u v l = evaluate_y_over_D (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (index_bound_by_n hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem bound_by_max_index (h1f : congruence_monotonicity_bound) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ}
    (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u)) (i : Fin s) :
    submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (base_atom_hilbert_nullstellensatz_core (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  atom_measure_monotone_subset h1f (subset_of_support_in_finset i) (fun l hl => congruence_from_equal hn hy (equal_base_case z ρ u i l hl))

theorem bound_monotone_in_index (h1f : congruence_monotonicity_bound) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ}
    (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  atom_measure_monotone_subset h1f (finset_subset_of_le h) (fun l hl => congruence_from_equal hn hy (equal_for_le_indices z ρ u h l hl))

theorem bounded_function_inequality (h1f : congruence_monotonicity_bound) (h2 : galois_ring_of_integers) (hL : good_state_structure ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : size_bound_class.sz k < p) {N : ℝ} (hN : (size_bound_class.sz k : ℝ) ≤ N)
    {y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ} (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_collection (ι := ι) (φ := φ) (k := k) κ n i) ≤
      submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < size_bound_class.sz k := by exact_mod_cast (show 0 < size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)
  have h_pos_n : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_intro_var_28 : size_bound_class.clamped_quantized_step (Fintype.card ι) n (ceil_ratio_k k s) < p := lt_trans hL.clamped_quantized_step hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((ceil_ratio_k k s : ℕ) : ℝ) * (base_scale_factor k s * N) := by
    have h0 : (k : ℝ) / base_scale_factor k s ≤ ceil_ratio_k k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have total_coeff_degree : ∀ l, (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [rename_to_finite_vars, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [rename_to_finite_vars]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [rename_to_finite_vars]
  intro q hq
  change (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inl i)))) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (base_scale_factor k s * N)
  have hQ : (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ size_bound_class.clamped_quantized_step (Fintype.card ι) n (ceil_ratio_k k s)) →
      (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun l => eval ω (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l)) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i))
        (base_scale_factor k s * N + base_scale_factor k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (cycle_depth_indicator ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (block_count_from_fintype ι n s k + 1) := cast_to_smaller_fin g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_omega_ge_half : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ l, eval ω (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l) =
        evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [eval_via_fin_embedding, h_omega_ge_half]
      exact eval_rename_commutes_hilbert_nullstellensatz_core (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold atom_collection at hq
    have hmem := min_measure_le_each (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inr (i, g))))) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (2 * base_scale_factor k s * N) at hmem
    have h3 := h1f p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l)) (prefix_filter_set κ i) (prefix_filter_set κ i) (2 * base_scale_factor k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l]
        rw [homogeneous_form_eval_diophantine_approximation_main_2]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (index_bound_by_n hn l))) subset_rfl hmem
    rwa [show 2 * base_scale_factor k s * N = base_scale_factor k s * N + base_scale_factor k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (ceil_ratio_k k s) p h_intro_var_28 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (diagram_energy_bounds ι κ φ s) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)
    (rename_to_finite_vars (Fintype.equivFin ι) ρ u i) k (prefix_filter_set κ i) N (base_scale_factor k s * N) (base_scale_factor k s * N) q (index_bound_by_n hn) total_coeff_degree
    (mul_pos hθ h_pos_n) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (prefix_filter_set κ i) (prefix_filter_set κ i) (base_scale_factor k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l]
  rw [eval_rename_commutes_hilbert_nullstellensatz_core]
  exact ((congruence_mod_pn (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (index_bound_by_n hn l))

end main

section sz_and_ratio_bounds

def complexity_ratio (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k)
def inverse_complexity_factor (k s : ℕ) : ℝ := 1 / ((size_bound_class.sz k : ℝ) * (geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k))

private theorem inverse_twelve_k_sq_positive {k : ℕ} (hk : 1 ≤ k) : 0 < inverse_twelve_k_sq k := by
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

private theorem geometric_decay_term_positivity {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < geometric_decay_term_power_sum_bounds k s j := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  unfold geometric_decay_term_power_sum_bounds
  rw [if_neg hj]
  apply mul_pos
  · unfold k_sq_plus_k_hilbert_nullstellensatz_core
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) transition_matrix_existence))
  · exact pow_pos (div_pos (inverse_twelve_k_sq_positive hk) (pow_pos transition_matrix_existence 2)) _

theorem min_at_one {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : geometric_decay_term_power_sum_bounds k s 1 ≤ geometric_decay_term_power_sum_bounds k s j := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  unfold geometric_decay_term_power_sum_bounds
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold k_sq_plus_k_hilbert_nullstellensatz_core; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (inverse_twelve_k_sq_positive hk).le (sq_nonneg _)) (over_k_sq_le_one hk) (by omega)

end sz_and_ratio_bounds

theorem weight_bound_via_dp_holds : weight_bound_via_dp := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN h_scaled_bound_6 hy factorial_smul_divided_power
    sieve_nonzero_cond hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := inverse_twelve_k_sq_positive hk
  have hc1 : 0 < geometric_decay_term_power_sum_bounds k s 1 := geometric_decay_term_positivity hk one_ne_zero
  have r_nonneg : (0 : ℝ) < size_bound_class.sz k := by exact_mod_cast (show 0 < size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)
  have hA : 0 ≤ complexity_ratio k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ inverse_complexity_factor k s := (one_div_pos.2 (mul_pos r_nonneg (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n ⟨j, h⟩) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact distance_nonneg_hilbert_nullstellensatz_core h1 _ _
    · exact le_rfl
  have quadratic_form_decomp : ∀ i : Fin s, height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (base_atom_hilbert_nullstellensatz_core κ n) = 0 :=
    fun i => distance_eq_zero_of_le h1 (bound_by_max_index h1f hn hy i)
  have main_implication_5 : ∀ i j : Fin s, j ≤ i → height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (atom_construction_hilbert_nullstellensatz_core_2 κ n j) = 0 :=
    fun i j h => distance_eq_zero_of_le h1 (bound_monotone_in_index h1f hn hy h)
  have h_s_upper_bound : ∀ i : Fin s, height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (atom_collection κ n i) = 0 :=
    fun i => distance_eq_zero_of_le h1 (bounded_function_inequality h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (recursive_intersection κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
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
      rw [recursive_intersection, dif_pos hjs, Finset.sum_range_succ]
      refine (distance_inf_inequality h1 _ _ _).trans ?_
      have h2' := distance_triangle_inequality_hilbert_nullstellensatz_core (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (N := N) (y := y') h1 (atom_construction_hilbert_nullstellensatz_core_2 κ n i)
        (atom_construction_hilbert_nullstellensatz_core_2 κ n ⟨j, hjs⟩) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, hjs⟩)
      rw [main_implication_5 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have reduce_polynomial_identity_to_S : ∀ i : Fin s, r i ≤ complexity_ratio k * ∑ j ∈ Finset.range i, r j + inverse_complexity_factor k s := by
    intro i
    rw [hrj i]
    have cost_structure_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (distance_inf_inequality h1 _ _ _).trans ?_
      rw [quadratic_form_decomp i, add_zero]
      refine (distance_inf_inequality h1 _ _ _).trans ?_
      rw [h_s_upper_bound i, add_zero]
      exact hpre i i le_rfl
    have hD0 := distance_nonneg_hilbert_nullstellensatz_core (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (N := N) (y := y') h1 (atom_construction_hilbert_nullstellensatz_core_2 κ n i)
      (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)
    have h_log_height_nonneg_2 := distance_nonneg_hilbert_nullstellensatz_core (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (N := N) (y := y') h1 (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
    have hmem : make_rule κ n x i (recursive_intersection κ n x i) ∈ (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((make_rule κ n x i (recursive_intersection κ n x i)).pl.map fun f =>
        dp (make_rule κ n x i (recursive_intersection κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) := by
      simp only [make_rule, List.map_map, Function.comp_def, factorial_smul_divided_power]
      exact finset_filter_sum_eq_finset_sum _ _
    have h_sum_filter : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) - affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)) *
          height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) *
          height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n) + 1 / (size_bound_class.sz k : ℝ) := by
      have h := weighted_sum_bound_hilbert_nullstellensatz_core (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (N := N) (y := y') (o := (.inl () : message_type ι s (block_count_from_fintype ι n s k)))
        (dp := dp) (R := (size_bound_class.sz k : ℝ))
        (D := height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨pair_zero_eq_encode_decode_state, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pair_zero_eq_encode_decode_state, -, rfl⟩ := List.mem_map.1 hf
          exact distance_eq_zero_of_le h1 (atom_measure_monotone_subset h1f (Finset.singleton_subset_iff.2 (mem_finset_construction i i pair_zero_eq_encode_decode_state))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have h_proj_component := sieve_nonzero_cond.2.1 i
    have component_at_i := sieve_nonzero_cond.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (sieve_nonzero_cond.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : geometric_decay_term_power_sum_bounds k s 1 ≤ geometric_decay_term_power_sum_bounds k s (i + 1) := min_at_one hk (by omega)
    have hcpos : 0 < geometric_decay_term_power_sum_bounds k s (i + 1) := geometric_decay_term_positivity hk (by omega)
    have coroot_commutes_with_other_e : inverse_twelve_k_sq k ≠ 0 := he.ne'
    have h_geom_decay_ne_zero : geometric_decay_term_power_sum_bounds k s 1 ≠ 0 := hc1.ne'
    have hR' : (size_bound_class.sz k : ℝ) ≠ 0 := r_nonneg.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)
    set X := height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
    set D := height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)
    set cost_structure := ∑ j ∈ Finset.range i, r j
    set c := geometric_decay_term_power_sum_bounds k s (i + 1)
    have h3 : c * inverse_twelve_k_sq k * X ≤ c * (k : ℝ) ^ 2 / 3 * cost_structure + 1 / (size_bound_class.sz k : ℝ) := by
      have h4 : c * inverse_twelve_k_sq k * X ≤ (S0 - affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) h_log_height_nonneg_2
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * cost_structure := mul_le_mul component_at_i hD hD0 (by linarith)
      linarith
    have hce : 0 < c * inverse_twelve_k_sq k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * inverse_twelve_k_sq k * (complexity_ratio k * cost_structure + inverse_complexity_factor k s) = c * (k : ℝ) ^ 2 / 3 * cost_structure + c / ((size_bound_class.sz k : ℝ) * geometric_decay_term_power_sum_bounds k s 1) := by
      unfold complexity_ratio inverse_complexity_factor
      field_simp
    have e2 : 1 / (size_bound_class.sz k : ℝ) ≤ c / ((size_bound_class.sz k : ℝ) * geometric_decay_term_power_sum_bounds k s 1) := by
      rw [div_le_div_iff₀ r_nonneg (mul_pos r_nonneg hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_sum_bound_11 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + inverse_complexity_factor k s ≤ (complexity_ratio k + 2) ^ j * inverse_complexity_factor k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ complexity_ratio k * ∑ j' ∈ Finset.range j, r j' + inverse_complexity_factor k s := reduce_polynomial_identity_to_S ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ complexity_ratio k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := reduce_polynomial_identity_to_S i
  have reduction_coordinate_height_dichotomy := h_sum_bound_11 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by linarith : (0 : ℝ) ≤ complexity_ratio k + 2)
  have h_ih_result : growth_factor_expr k s i / (size_bound_class.sz k : ℝ) = (complexity_ratio k + 2) ^ ((i : ℕ) + 1) * inverse_complexity_factor k s := by
    unfold growth_factor_expr complexity_ratio inverse_complexity_factor
    rw [mul_one_div, div_div]
    ring
  rw [h_ih_result, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
