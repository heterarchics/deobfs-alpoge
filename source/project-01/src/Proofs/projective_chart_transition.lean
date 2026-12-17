import Proofs.fisher_metric_correction
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology Metric Matrix
open scoped ComplexOrder
open derivation_frame_existence

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace zeta_theta_valuation_subring
variable {n N d : ℕ} {J : Type} {G : J → hermitian_complex_structure N}

theorem scale_gl_by_unit {P : hermitian_complex_structure N} (h : P.IsHomogeneous d) (a : ℂ) (y : E N) : eval (a • y) P = a ^ d * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem projection_scalar_invariance {a : ℂ} (h : a ≠ 0) (x : E N) : proj_comp_distrib (a • x) = proj_comp_distrib x := by
  ext i j
  have : inner_product_def (a • x) (a • x) = a * star a * inner_product_def x x := by
    simp only [inner_product_def, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [proj_comp_distrib, proj_comp_distrib, of_apply, of_apply, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', mul_mul_mul_comm, mul_div_mul_left _ _ (mul_ne_zero h (star_ne_zero.2 h))]
theorem compact_set_of_matrices (h : ∀ j, (G j).IsHomogeneous d) : IsCompact (proj_comp_distrib '' span_set G) := by
  have nz : ∀ x ∈ sphere (0 : E N) 1, x ≠ 0 := fun x m => ne_of_mem_sphere m one_ne_zero
  have e : proj_comp_distrib '' span_set G = proj_comp_distrib '' (sphere 0 1 ∩ ⋂ j, {x | eval x (G j) = 0}) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun x m => ⟨nz x m.1, fun j => Set.mem_iInter.1 m.2 j⟩)
    rintro _ ⟨x, m, rfl⟩
    have a : ((‖x‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 m.1))
    exact ⟨_, ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℂ) m.1), Set.mem_iInter.2 fun j => (scale_gl_by_unit (h j) _ x).trans (mul_eq_zero_of_right _ (m.2 j))⟩, projection_scalar_invariance a x⟩
  rw [e]
  refine ((isCompact_sphere 0 1).inter_right (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)).image_of_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ContinuousOn.div (f := fun x : E N => x i * star (x j)) (g := fun x => inner_product_def x x) (by fun_prop)
      (continuous_id.star.dotProduct continuous_id).continuousOn fun x m z => nz x m.1 (dotProduct_star_self_eq_zero.1 z))

variable {M : Type} [TopologicalSpace M] {ε : M → sq_matrix N}
theorem of_target {c c₀ : refined_local_solution_data n M} {x : M} (m : x ∈ c.source ∩ c₀.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c₀.source :=
  (c.open_target.eventually_mem (c.map_source m.1)).and ((c.tendsto_symm m.1).eventually (c₀.open_source.mem_nhds m.2))
theorem trivial_parameters (and_of_pred : meromorphic_implies_analytic_spectral_sl2_analytic_2) {c c₀ : refined_local_solution_data n M} {p : E n → E N} (hp : ∀ x ∈ c₀.source, sieve_parameter_conditions G ε c₀ p x)
    (h : ∀ x ∈ c.source ∩ c₀.source, DifferentiableAt ℂ (c₀ ∘ c.symm) (c x) ∧ DifferentiableAt ℂ (c ∘ c₀.symm) (c₀ x)) {x : M} (m : x ∈ c.source ∩ c₀.source) :
    projection_condition_spectral_sl2_analytic ε c (p ∘ c₀ ∘ c.symm) x := by
  refine ⟨m.1, (of_target m).mono fun y ⟨t, s⟩ => ?_⟩
  have galois_topology_filter := of_target (c := c) ⟨c.map_target t, s⟩
  rw [c.right_inv t] at galois_topology_filter
  have a : AnalyticAt ℂ (c₀ ∘ c.symm) y := and_of_pred n _ _ y (galois_topology_filter.mono fun z ⟨t, s⟩ => c.right_inv t ▸ (h _ ⟨c.map_target t, s⟩).1)
  obtain ⟨⟨i₁, i₂⟩, -, e, -⟩ := (hp _ s).2.self_of_nhds
  refine ⟨⟨AnalyticAt.comp (f := c₀ ∘ c.symm) i₁ a, fun b w z => ?_⟩, e.trans (congrArg ε (c₀.left_inv s))⟩
  rw [fderiv_comp y (f := c₀ ∘ c.symm) i₁.differentiableAt a.differentiableAt] at z
  refine (i₂ b (fderiv ℂ (c₀ ∘ c.symm) y w) z).imp_right fun z => ?_
  have : (c ∘ c₀.symm) ∘ c₀ ∘ c.symm =ᶠ[𝓝 y] id := galois_topology_filter.mono fun z ⟨t, s⟩ => (congrArg c (c₀.left_inv s)).trans (c.right_inv t)
  have := DFunLike.congr_fun ((fderiv_comp y (f := c₀ ∘ c.symm) (h _ ⟨c.map_target t, s⟩).2 a.differentiableAt).symm.trans (this.fderiv_eq.trans fderiv_id)) w
  rw [ContinuousLinearMap.comp_apply, z, map_zero] at this
  exact this.symm

variable [ChartedSpace (E n) M] (pt : chart_transition_homogeneous) {p : M → E n → E N} (hp : ∀ x₀, ∀ x ∈ (chartAt (E n) x₀).source, sieve_parameter_conditions G ε (chartAt (E n) x₀) (p x₀) x)
include pt hp
theorem c_prime_is_valid (and_of_pred : meromorphic_implies_analytic_spectral_sl2_analytic_2) (h : ∀ j, (G j).IsHomogeneous d) (c : refined_local_solution_data n M) : complex_differentiable_chart c ↔ ∀ x ∈ c.source, ∃ q, sieve_parameter_conditions G ε c q x := by
  have z {c : refined_local_solution_data n M} {q : E n → E N} {x : M} (h : sieve_parameter_conditions G ε c q x) : projection_condition_spectral_sl2_analytic ε c q x := ((pt n N d J M G ε c c q q x).1 h).1
  refine ⟨fun H x m => ?_, fun H x₀ x m => ?_⟩
  · have s := hp x x (mem_chart_source _ x)
    exact ⟨_, ((pt n N d J M G ε c _ _ _ x).2 (trivial_parameters and_of_pred (hp x) (H x) ⟨m, s.1⟩) (z s)).1 h s⟩
  · obtain ⟨q, hq⟩ := H x m.1
    exact ⟨((pt n N d J M G ε _ _ _ _ x).2 (z hq) (z (hp x₀ x m.2))).2.1.differentiableAt, ((pt n N d J M G ε _ _ _ _ x).2 (z (hp x₀ x m.2)) (z hq)).2.1.differentiableAt⟩
theorem lattice_admits_trivialization (fl : local_frame_properties) {c : refined_local_solution_data n M} {q : E n → E N} {x : M} (h : sieve_parameter_conditions G ε c q x) : pull_map (fun x => to_finsupp_monomial_lemmas (p x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] to_finsupp_monomial_lemmas q := by
  filter_upwards [((pt n N 0 J M G ε c c q q x).1 h).2, h.2, c.open_target.mem_nhds (c.map_source h.1)] with y a b t
  have s := hp _ _ (mem_chart_source _ (c.symm y))
  obtain ⟨-, τ, r, ar, e⟩ := (pt n N 0 J M G ε _ _ _ _ _).2 ((pt n N 0 J M G ε c c q q _).1 a).1 ((pt n N 0 J M G ε _ c _ q _).1 s).1
  rw [c.right_inv t] at τ ar e
  exact ((fl n N q q y b.1).2.2.2.2.2.2.2 (p (c.symm y)) q (chartAt (E n) (c.symm y) ∘ c.symm) r 0 s.2.self_of_nhds.1 τ ar (e.mono fun _ => And.right)).1.symm
end zeta_theta_valuation_subring

open zeta_theta_valuation_subring in
theorem main_implication_chain_2 : meromorphic_implies_analytic_spectral_sl2_analytic_2 → local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → fibered_manifold_structure := by
  intro and_of_pred fl pt ge gc n N k d a b J _ U G F s hs
  have ln : embedding_onto_variety (G s) (Subtype.val : proj_comp_distrib '' span_set (G s) → sq_matrix N) := ⟨IsEmbedding.subtypeVal, Subtype.range_coe⟩
  have ex (x : proj_comp_distrib '' span_set (G s)) : ∃ (c : refined_local_solution_data n (proj_comp_distrib '' span_set (G s))) (p : E n → E N), x ∈ c.source ∧ ∀ x' ∈ c.source, sieve_parameter_conditions (G s) Subtype.val c p x' := by
    obtain ⟨z, m, e⟩ := x.2
    obtain ⟨Ω, D, O, l, L, P, subring_of_pairs, h_cover_eq, over_spec_of, -, binomial_gap_polynomial⟩ := ge n N k d a b J U G F s hs z m
    obtain ⟨g_function_construction, transcendence_degree_inequalities⟩ := subring_of_pairs.mvpoly_eq_sum_monomials_from_support s over_spec_of z ⟨m, h_cover_eq⟩ binomial_gap_polynomial
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G Ω D O l L P subring_of_pairs ⟨_, g_function_construction⟩
    obtain ⟨c, t, -, h⟩ := h s over_spec_of (F.form s hs) _ _ ln
    have t' : L z ∈ c.target := t.ge g_function_construction
    have : c.symm (L z) = x := Subtype.ext ((h _ (c.map_target t')).2.1.trans (by rw [c.right_inv t', transcendence_degree_inequalities, e]))
    exact ⟨c, _, this ▸ c.map_target t', fun x' m' => (h x' m').2.2⟩
  choose c p hc hp using ex
  let _ : ChartedSpace (E n) (proj_comp_distrib '' span_set (G s)) := ⟨Set.range c, c, hc, Set.mem_range_self⟩
  have := isCompact_iff_compactSpace.1 (compact_set_of_matrices (F.form s hs))
  have H := c_prime_is_valid pt (p := p) hp and_of_pred (F.form s hs)
  have H₀ (x : proj_comp_distrib '' span_set (G s)) : complex_differentiable_chart (chartAt (E n) x) := (H _).2 fun x' m => ⟨_, hp x x' m⟩
  have L (x : proj_comp_distrib '' span_set (G s)) := fl n N (p x) (p x) _ (hp x x (hc x)).2.self_of_nhds.1
  exact ⟨⟨proj_comp_distrib '' span_set (G s), H₀, fun x => to_finsupp_monomial_lemmas (p x) (chartAt (E n) x x), fun x => (L x).2.1, fun x => ⟨c x, energy_functional (p x), H₀ x, hc x, by
    filter_upwards [(L x).2.2.1, lattice_admits_trivialization pt (p := p) hp fl (hp x x (hc x))] with y u v
    rw [v]
    exact u⟩⟩, Subtype.val, F.form s hs, ln, H, fun _ _ _ _ h => lattice_admits_trivialization pt (p := p) hp fl h⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
