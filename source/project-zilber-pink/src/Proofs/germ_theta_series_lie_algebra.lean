import Proofs.empty_module_16

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev index_type_sum_decomposition (𝒥 : local_chart_data_theta_series_lie_algebra g r M) := grid_pair (g + r) ⊕ coefficient_sum_type g r M ⊕ Fin 𝒥.n
abbrev natural_params_struct (G ω : ℕ) := Bool × Option (Fin ω) × grid_pair G
abbrev growth_param_conditions (𝒥 : local_chart_data_theta_series_lie_algebra g r M) (n ω : ℕ) := (index_type_sum_decomposition 𝒥 ⊕ natural_params_struct (g + r) ω) ⊕ (Fin n × index_type_sum_decomposition 𝒥) ⊕ Fin ω ⊕ (Fin n × coefficient_sum_type g r M)
def linear_combination_of_evaluations {𝒥 : local_chart_data_theta_series_lie_algebra g r M} {n ω : ℕ} (x : growth_param_conditions 𝒥 n ω → ℂ) (ε : Bool) : triplet_structure (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (𝔮 : Lie (g + r)) (p : triplet_structure (g + r)) (K : Subfield ℂ) (𝒥 : local_chart_data_theta_series_lie_algebra g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → neighborhood_structure r ℚ) (T : triplet_structure (g + r)) (x : growth_param_conditions 𝒥 (z + u) ω → ℂ) : Prop where
  adm : good_sequence_properties 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * linear_combination_of_evaluations x true = linear_combination_of_evaluations x false
  det : (linear_combination_of_evaluations x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  lattice_eigenvalue_bound : ∀ j, ∃ Δ : triplet_structure (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = one_point_from_gamma 𝒥.η T Δ k
  matrix_block_embedding : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((option_elim_nat (S i) k - option_elim_nat (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (triplet_structure (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, compatible_tau_lie 𝔩 T ∧ X = shifted_set 𝔩 T) →
    (∀ T' ∈ extended_siegel_domain g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, is_bounded_degree_poly_eval K f → f (F.proportional_entries_from (co M) 𝒥.c₀ T) = 0 → f (F.proportional_entries_from (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, compatible_tau_lie 𝔩 T → X ⊆ shifted_set 𝔩 T → ω ≤ product_height (𝔩 ⊓ combined_lie_algebra 𝔲 T) T

theorem analytic_eta_and_derivative (bound_iterated : germ_valuation_axioms) (𝒥 : local_chart_data_theta_series_lie_algebra g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → complex_matrix_GxG (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : index_type_sum_decomposition 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (one_point_from_gamma 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, double_poly_map, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : complex_matrix_GxG (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : triplet_structure (g + r) in 𝓝[extended_siegel_domain g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : complex_matrix_GxG (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, f_composition_analytic bound_iterated m1 double_poly_map k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[extended_siegel_domain g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have analytic := (p1.comp hB).congr e.symm
  refine ⟨analytic, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (tendsto_symmetric_perturbation m1 (fderiv_preserves_symmetry hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [one_point_from_gamma, e2.deriv_eq, (has_deriv_at_composition_with_line p1.differentiableAt _).deriv]
  have := has_deriv_at_composition_with_line analytic.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem orbit_image_containment (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ)
    {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : (∃ 𝔩 T', compatible_tau_lie 𝔩 T' ∧ multiplicative_action_instance γ.1 '' shifted_set (combined_lie_algebra 𝔲 T) T = shifted_set 𝔩 T') ∧
    (T ∈ multiplicative_action_instance γ.1 '' shifted_set (combined_lie_algebra 𝔲 T) T → multiplicative_action_instance γ.1 '' shifted_set (combined_lie_algebra 𝔲 T) T ⊆ shifted_set (combined_lie_algebra 𝔲 T) T) := by
  have A := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := (approx_trace_zero G l hγ (subalgebra_action_compatibility G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.top_divides_y0 l), sum_bounded_by_next_growth⟩, fun h => ?_⟩
  rw [sum_bounded_by_next_growth] at h ⊢
  have A' := (t2 A).kernel_membership_iff_stability.1 h
  rw [← (t2 A).equivalence_of_members A']
  refine ((l.orbit_topology g r _ T (A'.top_divides_y0 l)).2.2.2.1 _ (A.top_divides_y0 l)).2.2.2.1.2 ?_
  rw [(t2 A).rank_formula_two_times_dim l A', opaque_implication_3]
  exact lie_ideal_monotone (le_inf (sup_le (A'.point_stabilizer_le_submodule l) le_sup_right) le_rfl) T

def germ_existence_statement : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}, good_function_structure_probabilistic_independence_bounds g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, pair_well_formed g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (local_chart_data_theta_series_lie_algebra g r M)},
    (∀ T ∈ extended_siegel_domain g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → neighborhood_structure r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • real_cast_bound_at_level (map_to_real_x (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : triplet_structure (g + r)}, good_sequence_properties 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (product_height 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.height_of_evaluation p) ω S T x
end theta_series_lie_algebra
