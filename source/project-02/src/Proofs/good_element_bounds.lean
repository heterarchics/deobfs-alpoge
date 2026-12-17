import Proofs.schmidt_frame_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem weight_ge_two (n₀ n₁ : ℕ) : 2 ∈ weight_set n₀ n₁ ∧ n₀ ∈ weight_set n₀ n₁ ∧ n₁ ∈ weight_set n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ weight_set n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ weight_set n₀ n₁ := by simp [weight_set]

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.swap {S : hyperbolic_graph_data} (D : geometric_setup_linear_recurrence_and_polynomial_bounds k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ weight_set S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.frame_data_conditions) :
    geometric_setup_linear_recurrence_and_polynomial_bounds.frame_data_conditions { D with G := G } ∧ geometric_setup_linear_recurrence_and_polynomial_bounds.color_count { D with G := G } = D.color_count := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := weight_ge_two S.n₀ S.n₁
  have hc : geometric_setup_linear_recurrence_and_polynomial_bounds.stab_sup_pi { D with G := G } = D.stab_sup_pi := by
    funext ν
    simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.stab_sup_pi, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.genus_2, hD.branch, hD.clamped_quantized_step, hD.submodule_family_from_aux, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.color_count, hc]

theorem solution_data_main_conjecture_and_valuation_frame.limit_preserves_integrality {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : hyperbolic_graph_data} (z : solution_data_main_conjecture_and_valuation_frame k S) (hz : ∀ᶠ i in U, (z.map (φ i)).weight_predicate (E i)) :
    z.weight_predicate (h.ultraproduct_subfield E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem frame_branch_basis_condition.top (h : frame_branch_basis_condition g n₀ n₁ N L z X b e) : frame_branch_basis_condition g n₀ n₁ N N z X b e :=
  ⟨h.low, h.genus_2, h.x, h.branch, h.ne, ⟨h.submodule_family_from_aux.1.trans h.submodule_family_from_aux.2, le_rfl⟩, h.basis⟩

theorem frame_branch_basis_condition.mono (h : frame_branch_basis_condition g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : frame_branch_basis_condition g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.genus_2, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.submodule_family_from_aux.1, h.submodule_family_from_aux.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem frame_branch_basis_condition.card (h : frame_branch_basis_condition g n₀ n₁ N L z X b e) : degree_2 X + s ≤ N := by
  have := h.submodule_family_from_aux.1.trans h.submodule_family_from_aux.2
  omega

theorem existence_bound_main_conjecture_and_valuation_frame (h : degree_2 X + s ≤ N) (m : ℕ) : approximation_conditions_one_point_action_gl_transform X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, approximation_conditions_one_point_action_gl_transform X s 1 L := by
  have h1 : s * m * degree_2 X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * degree_2 X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold approximation_conditions_one_point_action_gl_transform; omega, fun L hL => ?_⟩
  unfold approximation_conditions_one_point_action_gl_transform
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem box_surjective {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem height_coefficient_bound_main_conjecture_and_valuation_frame (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ}
    (C : integral_data F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem height_one_height_bound_algebraic_independence (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {κ : Type} [Finite κ] (a : κ → dual_algebraic_closure_Q) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem ht_nonneg_height_degree_bounds_3 (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {κ : Type} [Finite κ] (a : κ → dual_algebraic_closure_Q) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem hyperfilter_nat_eventually_ge (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem structure_good_function.bounded_hull {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : structure_good_function U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.map_finset_sum_mul Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
