module

public import Proofs.opaque_shift_composition
public import Proofs.zmod_lattice_rank
public import Proofs.lattice_approx_bounds_2
public import Proofs.witt_vector_unitary
public import Proofs.teichmuller_lift_equiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open unitary_approximation_setup

private theorem forall_image_of_forall {α β : Type} {q : β → Prop} {f : α → β} {x : boolean_formula α}
    (h : x.holds_free_lattice_evaluation fun a => q (f a)) :
    (x.map f).holds_free_lattice_evaluation q :=
  boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem map_preserves_module_map_teichmuller_3 {V V' : Type} (f : V → V') {a : move_type V} (h : a.base_change_data) : (a.map f).base_change_data := by
  cases a <;> exact h
private theorem cubic_growth_bound {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have uniform_ball : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
  {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {σ : ℝ}
  {E : seminorm_structure n → probabilistic_independence_bounds.saturation_set → ZMod (p ^ n)}
  (d : quaternion_structure ζ (σ ^ 2) (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (reindex_family_via_equiv_unitary_approximation_setup E)) {P : valid_params_probabilistic_independence_bounds}

private theorem diagram_data_existence (ok : P.base_change_data (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (σ ^ 2))
    (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : cell_lifting_data d.to_transfer_data P D),
      Nonempty (p_adic_hodge_data p (dep := module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_nonempty_solution_for_odd_prime hp
  obtain ⟨D, hD, hw⟩ := ((eventually_nonempty_extension_unitary_approximation_setup_3 d.to_transfer_data ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.tower_one_lower_bound]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.equiv_preserves_discriminant]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, nonempty_truncated_object m.a.rep (fun I β hI => m.predicate_monotone_in_radius_v2 h_k_g_snd I β hI) (by linarith [ok.h_five_n_le_r])⟩
variable (ok : P.base_change_data (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (σ ^ 2)) (h_k_g_snd : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : cell_lifting_data d.to_transfer_data P D}
  (h : p_adic_hodge_data p (dep := module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) m.a.T D P.N)
abbrev unitary_approximation_setup.constructor_2 : full_setup_structure (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) :=
  ⟨p, W.M, σ ^ 2, d.to_transfer_data, P, ok, D, m, h_k_g_snd, h⟩

private theorem pair_height_add (hn : 0 < n) {s : sieve_parameter_context} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : move_type (triplet_structure (ZMod (p ^ n)))) (ha : a.base_change_data) :
    (constructor_2 d ok h_k_g_snd h).Pair ((s.S n a).eval (step_construction ζ E σ)) (zmod_to_submodule p (probabilistic_independence_bounds.positive_valuation_set p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, image_of_nonempty_finset_is_nonempty_unitary_approximation_setup_3 hn hT,
      eval_S_t_equals_inf_sup d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := subset_sum_approximation hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, val_of_algebra_map d hA hN hΔ ω γ, rfl⟩
end Prime

theorem from_a : equidistribution_property opaque_function_via_compatible_shift_sequences normalized_relative_rank := by
  intro n V 𝒲 η hn h_theta_param hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := main_approximation_bound_unitary_approximation_setup (graded_ideal_witt_constructions.special_index_seq n)
  obtain ⟨K, hK, h_kw_nonneg⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (expression_node_count q.1 : ℝ) + expression_node_count q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => expression_node_count q.1 + expression_node_count q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (graded_ideal_witt_constructions.special_index_seq n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, embed_extended_into_augmented⟩ := exists_z_pair_eq_sig (alg_hom_rename (graded_ideal_witt_constructions.special_index_seq n)) hε hε₁
  obtain ⟨σ₁, h_growth_3⟩ := cubic_growth_bound (ρ := ρ) (a := ε * (ε / A))
  let s : sieve_parameter_context := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, shift_span_pair_third, hPN, hPR, hPε, ok, boolean_component_weight⟩ := embed_extended_into_augmented σ ((le_max_left _ _).trans hσ)
  have hl := h_growth_3 σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.equiv_preserves_discriminant, hPε]
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.equiv_preserves_discriminant, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : global_zeta_properties ζ (σ ^ 2) := hX
  have d : quaternion_structure ζ (σ ^ 2) (alg_hom_rename (graded_ideal_witt_constructions.special_index_seq n)) (reindex_family_via_equiv_unitary_approximation_setup E) :=
    ⟨hX', index_component_bounded_by_n hn, summability_invariant_under_teichmuller_reindex hU, (hX'.blocks _ _ (index_component_bounded_by_n hn) (summability_invariant_under_teichmuller_reindex hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := diagram_data_existence d ok h_k_g_snd hp2
  let S := constructor_2 d ok h_k_g_snd hd
  have h_last_bound_4 : valued_lattice.rel ((s.M n).eval (step_construction ζ E σ)) ((s.main_hypotheses_bundle_automorphic_transfer_framework_2 n).eval (step_construction ζ E σ)) = S.X.p_adic_prime_nonzero S.P := by
    rw [eval_M_equals_dM_P (s := s) d shift_span_pair_third, eval_equals_P d shift_span_pair_third hN hΔ] <;> rfl
  have cons_le_sum_pairs : v₀ / 2 ≤ S.X.p_adic_prime_nonzero S.P := by
    have h := (abs_le.1 S.x_approximates_r_times_volume).1
    have hv' : v₀ ≤ S.P.r * volume.real (simplex_x _ S.P.N) := boolean_component_weight
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : boolean_formula (move_type V), x.holds_free_lattice_evaluation move_type.base_change_data → (x.map (move_type.map y)).holds_free_lattice_evaluation fun a =>
      S.Pair ((s.S n a).eval (step_construction ζ E σ)) (zmod_to_submodule p (probabilistic_independence_bounds.positive_valuation_set p) n P.N a) :=
    fun x hx => forall_image_of_forall (hx.mono fun a ha =>
      pair_height_add (s := s) d ok h_k_g_snd hd hn shift_span_pair_third hN hΔ _ (map_preserves_module_map_teichmuller_3 y ha))
  dsimp only
  rw [h_last_bound_4, ← hN]
  refine ⟨cons_le_sum_pairs, fun q hq => ?_⟩
  have hw := h_kw_nonneg q hq
  rw [← map_preserves_size (move_type.map y) q.1, ← map_preserves_size (move_type.map y) q.2] at hw
  rw [boolean_formula.eval_bind_eval, boolean_formula.eval_bind_eval]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (h_theta_param q hq).1)
    (hW _ (h_theta_param q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end entropy_decomposition_determinant.module_map_teichmuller
