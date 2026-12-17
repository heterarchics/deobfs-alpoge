import Proofs.power_of_two_error_bounds
import Proofs.bounded_covering_transcendence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial power_of_two_bounds_2
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem weighted_sum_le_bound {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem recursive_sum_exponential_bound {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section valuation_linear_combination_transcendence
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem congruent_eval_vanishes {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep} (hx : 0 ≤ x)
    (poly_congruent_mod_uniformizer_implies_divisibility : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) (hF : F ∈ comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) (indicator_function_graded_ideal_witt_constructions T) x) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y') F = 0 := by
  have h := ideal_membership_iff_vanishing_derivatives.1 (congruence_monotonicity_bound_holds p dep y y' T T x poly_congruent_mod_uniformizer_implies_divisibility subset_rfl hF) 0 (by simpa [dual_vector_sum_formula] using hx)
  rwa [diameter_zero, Module.End.one_apply] at h

theorem atom_distance_bound {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : boolean_formula (move_type ι V) → boolean_formula (move_type ι V) → ℝ}
    (f_is_additive : distance_structure_power_of_two_bounds p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ} (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (poly_congruent_mod_uniformizer_implies_divisibility : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  f_is_additive.upper z w [] T T' a c hT sub fun _ _ h =>
    congruent_eval_vanishes (mul_nonneg (by linarith) hN) poly_congruent_mod_uniformizer_implies_divisibility (h w List.mem_cons_self)
end valuation_linear_combination_transcendence

def weight_function_def_transcendence_size_parameter {ι : Type} {s B : ℕ} (e : ℝ) : message_type ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem weight_function_bounds {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ weight_function_def_transcendence_size_parameter e (.inr (.inl i) : message_type ι s B) ∧ weight_function_def_transcendence_size_parameter e (.inr (.inl i) : message_type ι s B) ≤ (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [size_bound_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ} {len : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) → boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) → ℝ}

theorem atom_length_bound_by_sz (span : galois_ring_of_integers) (hL : good_state_structure ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : size_bound_class.sz k < p) (hN : 0 < N) (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (f_is_additive : distance_structure_power_of_two_bounds p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N e (size_bound_class.sz k) y' len) (i : Fin s) {a : ℝ} (ha : a + 5 * e ≤ base_scale_factor k s) :
    len (.atom (.t (.inr (.inl i)) (prefix_filter_set κ i) a)) (atom_collection κ n i) ≤ 1 / (size_bound_class.sz k : ℕ) := by
  have hθ := hL.pos
  have h_theta_le_bound := lattice_node_weight_bounds.base_scale_factor_le_one (s := s) hk
  have dep : ∀ l, node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := fun l => by unfold node_weight_hilbert_nullstellensatz_core; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (atom_collection κ n i : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)))) =
      update_at_point (.inr (.inr (i, fun _ => 0))) ws (prefix_filter_set κ i) (2 * base_scale_factor k s) ∧ ∀ g, .inr (.inr (i, cast_to_smaller_fin g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (cycle_depth_indicator ι n s k + 1))).toList.map fun g => .inr (.inr (i, cast_to_smaller_fin g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold atom_collection update_at_point
    rw [List.map_map]
    rfl
  rw [hws]
  refine f_is_additive.upper _ _ ws _ _ a _ ⟨_, lattice_node_weight_bounds.deep_inr_belongs_to_prefix_filter_set i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * base_scale_factor k s ≤ 2 * base_scale_factor k s - a - 2 * e := by nlinarith
  generalize 2 * base_scale_factor k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((ceil_ratio_k k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / base_scale_factor k s ≤ ceil_ratio_k k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ ceil_ratio_k k s * base_scale_factor k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = ceil_ratio_k k s * ((1 + 3 * e) * base_scale_factor k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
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
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ size_bound_class.clamped_quantized_step (Fintype.card ι) n (ceil_ratio_k k s)) →
      q ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun l => eval ω (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l))
        (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (0 + x * N) := by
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
    rw [zero_add]
    refine congruence_monotonicity_bound_holds p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (prefix_filter_set κ i) (prefix_filter_set κ i) (x * N) (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l]
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (ceil_ratio_k k s) p (lt_trans hL.clamped_quantized_step hp) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (diagram_energy_bounds ι κ φ s) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)
    (rename_to_finite_vars (Fintype.equivFin ι) ρ u i) k (prefix_filter_set κ i) ((1 + 3 * e) * N) (x * N) 0 q dep total_coeff_degree (mul_pos hx0 hN) hM
    (mem_closed_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine congruent_eval_vanishes le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (rename_to_finite_vars (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l]
  rw [eval_rename_commutes_hilbert_nullstellensatz_core]
  exact ((congruence_mod_pn (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd (pow_dvd_pow _ (dep l))

theorem atom_length_strictly_less_than_one (span : galois_ring_of_integers) (hL : good_state_structure ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : size_bound_class.sz k < p) (hN : 0 < N) (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (distance_p1X_2L : (2 * s + 8) * e ≤ base_scale_factor k s) (pair_to_triple : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_scale_factor k s) ≤ size_bound_class.sz k)
    (f_is_additive : distance_structure_power_of_two_bounds p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N e (size_bound_class.sz k) y' len) {x : configuration_type_transcendence_size_parameter_2 ι φ s k}
    {dp : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (factorial_smul_divided_power : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (sieve_nonzero_cond : exp_dominance_condition x dq)
    (hR : rule_satisfaction_bound (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) len dp (2 * e) (1 / (size_bound_class.sz k : ℕ))) (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (prefix_filter_set κ i) (weight_function_def_transcendence_size_parameter e (.inr (.inl i) : message_type ι s (block_count_from_fintype ι n s k))))) (rule_kernel_hilbert_nullstellensatz_core κ n x i) < 1 := by
  have hθ := hL.pos
  have ceiling_quotient_formula : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have r_nonneg : (0 : ℝ) < size_bound_class.sz k := by exact_mod_cast (show 0 < size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (size_bound_class.sz k : ℕ) := ⟨_, rfl⟩
  have eta_pos : 0 < η := hη ▸ one_div_pos.2 r_nonneg
  let S : Fin s → boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (prefix_filter_set κ i) (weight_function_def_transcendence_size_parameter e (.inr (.inl i) : message_type ι s (block_count_from_fintype ι n s k))))
  have top : ∀ i : Fin s, weight_function_def_transcendence_size_parameter e (.inr (.inl i) : message_type ι s (block_count_from_fintype ι n s k)) + 5 * e ≤ base_scale_factor k s := fun i => by
    linarith [(weight_function_bounds (ι := ι) (B := block_count_from_fintype ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (f_is_additive.nonneg _ _) eta_pos.le
    · exact le_rfl
  have quadratic_form_decomp : ∀ i : Fin s, len (S i) (base_atom_hilbert_nullstellensatz_core κ n) ≤ η := fun i => hη ▸
    atom_distance_bound f_is_additive hN.le ⟨_, lattice_node_weight_bounds.deep_inr_belongs_to_special_nodes_set⟩ (subset_of_support_in_finset i) (by linarith [top i])
      fun l hl => congruence_from_equal hn hy (equal_base_case z ρ u i l hl)
  have main_implication_5 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine atom_distance_bound f_is_additive hN.le ⟨_, lattice_node_weight_bounds.deep_inr_belongs_to_prefix_filter_set j⟩ (finset_subset_of_le h.le) ?_
      fun l hl => congruence_from_equal hn hy (equal_for_le_indices z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have h_s_upper_bound : ∀ i : Fin s, len (S i) (atom_collection κ n i) ≤ η := fun i => hη ▸
    atom_length_bound_by_sz span hL hk hn hρ hu hp hN hy he f_is_additive i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (recursive_intersection κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact quadratic_form_decomp i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [recursive_intersection, dif_pos hjs, Finset.sum_range_succ]
      refine (f_is_additive.inf_le _ _ _).trans ?_
      have h₁ := f_is_additive.triangle (S i) (S ⟨j, hjs⟩) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, hjs⟩)
      have h₂ := main_implication_5 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have reduce_polynomial_identity_to_S : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i, r j + (32 * k ^ 4 + 1 + 1 / base_scale_factor k s) * η := by
    intro i
    rw [hrj i]
    have cost_structure_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (recursive_intersection κ n x i ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n) ≤ ∑ j ∈ Finset.range i, r j + 3 * η := by
      linarith [f_is_additive.inf_le (S i) (recursive_intersection κ n x i ⊓ atom_collection κ n i) (base_atom_hilbert_nullstellensatz_core κ n), f_is_additive.inf_le (S i) (recursive_intersection κ n x i) (atom_collection κ n i),
        quadratic_form_decomp i, h_s_upper_bound i, hpre i i le_rfl]
    have h_log_height_nonneg_2 := f_is_additive.nonneg (S i) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
    have hsum : ((make_rule κ n x i (recursive_intersection κ n x i)).pl.map fun f =>
        dp (make_rule κ n x i (recursive_intersection κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) := by
      simp only [make_rule, List.map_map, Function.comp_def, factorial_smul_divided_power]
      exact finset_filter_sum_eq_finset_sum _ _
    have h_sum_filter := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (weighted_sum_le_bound _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((sieve_nonzero_cond.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (factorial_smul_divided_power i f₀).symm) (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact atom_distance_bound f_is_additive hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (mem_finset_construction i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at h_sum_filter
    change (_ - affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) - 2 * e) * len (S i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ _ at h_sum_filter
    have h_proj_component := sieve_nonzero_cond.2.1 i
    have component_at_i := sieve_nonzero_cond.2.2 i
    have hc1 : geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k = 20 * (k : ℝ) ^ 2 * base_scale_factor k s := by unfold base_scale_factor; field_simp
    have hc : 20 * base_scale_factor k s ≤ geometric_decay_term_power_sum_bounds k s (i + 1) * inverse_twelve_k_sq k :=
      calc 20 * base_scale_factor k s ≤ 20 * (k : ℝ) ^ 2 * base_scale_factor k s := mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (min_at_one hk (by omega)) (nonneg_transcendence_size_parameter_3 k)
    have tk_plus_one_le : geometric_decay_term_power_sum_bounds k s (i + 1) * (k : ℝ) ^ 2 / 3 = geometric_decay_term_power_sum_bounds k s (i + 1) * inverse_twelve_k_sq k / 2 * (8 * k ^ 4) := by
      unfold inverse_twelve_k_sq; field_simp; ring
    rw [tk_plus_one_le] at component_at_i
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) = S₀
      at h_sum_filter h_proj_component component_at_i
    generalize len (S i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) = X at h_sum_filter h_log_height_nonneg_2
    generalize ∑ j ∈ Finset.range i, r j = cost_structure at h_sum_filter cost_structure_2
    generalize geometric_decay_term_power_sum_bounds k s (i + 1) * inverse_twelve_k_sq k = c at hc h_proj_component component_at_i
    have h₁ : c / 2 * X ≤ (S₀ - affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_log_height_nonneg_2
    have h₂ : S₀ * (cost_structure + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (cost_structure + 3 * η + η) :=
      mul_le_mul_of_nonneg_right component_at_i (by linarith)
    have h₃ : η ≤ c / 2 * (1 / base_scale_factor k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left eta_pos.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (cost_structure + 3 * η + η) + 1 / base_scale_factor k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / base_scale_factor k s) * η := by positivity
  have is_isometric_embedding_convex_comb := recursive_sum_exponential_bound hr0 (by positivity) hB.le (fun j hj => reduce_polynomial_identity_to_S ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / base_scale_factor k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one r_nonneg]
    exact pair_to_triple
  have := hrj i
  change len (S i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) < 1
  linarith

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
