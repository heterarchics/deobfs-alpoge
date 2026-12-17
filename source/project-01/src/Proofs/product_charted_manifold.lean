import Proofs.block_decompose_clm
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.product_manifold_block_decomposition
variable {n r : ℕ}

theorem fderiv_comp_T_n {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (index_var z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => block_map θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (index_var z i) (Pi.single k a) else 0 := by
  have e : (fun z => block_map θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ block_projection_clm ℝ i :=
    funext fun z => congrFun (block_decompose_left_inverse (fun i => θ i (index_var z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (block_projection_clm ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (block_projection_clm ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (index_var z i) (index_var (Pi.single _ a) i) = _
  rw [block_extract_single]
  by_cases t : i = i' <;> simp [t]

@[reducible] def cons_bit (r : ℕ) (X : compact_riemannian_manifold_data n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (mk_pi_is_pi _ _).mem_2.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem energy_functional (X : compact_riemannian_manifold_data n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (pair_chartAt : ∀ y, is_pi_partial_homeomorph π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, complex_differentiable_chart c ∧ y ∈ c.source ∧ local_smooth_frame_condition (pull_map (fun y => mollified_bound fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.energy_functional (π y i)
  have h := mk_pi_is_pi π c
  refine ⟨mk π c, block_map θ, c_prime_is_valid pair_chartAt h hc, h.mem_2.2 hm, (h.ev (h.mem_2.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : pull_map (fun y => mollified_bound fun i => X.g (π y i)) (mk π c) (mk π c x) = mollified_bound fun i => pull_map X.g (c i) (c i (π x i)) := by
    unfold pull_map
    rw [(c_prime_projection_decomposition pair_chartAt h hc hx).1, (mk π c).left_inv hx, block_diag_pull_commutes]
    exact congrArg mollified_bound (funext fun i => by rw [(c i).left_inv (h.mem_2.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨block_map_cont_diff fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [power_basis_from_adjoin, primrec_list_int_get, fderiv_comp_T_n fun i => (q i).1, block_diag_matrix_entry]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem pair_chartAt (r : ℕ) (X : compact_riemannian_manifold_data n) (y : Fin r → X.M) :
    is_pi_partial_homeomorph (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (cons_bit r X) y) :=
  mk_pi_is_pi (.refl _) fun i => chartAt (E n) (y i)

def power_sum_product_bound (r : ℕ) (X : compact_riemannian_manifold_data n) : compact_riemannian_manifold_data (r * n) :=
  letI := cons_bit r X
  { M := Fin r → X.M
    ch := cons_bit r X
    c_prime_is_valid := fun y => c_prime_is_valid (π := .refl _) (pair_chartAt r X) (pair_chartAt r X y) fun i => X.c_prime_is_valid (y i)
    g := fun y => mollified_bound fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => block_diag_pos_def_product_manifold_block_decomposition fun _ => X.pos _
    energy_functional := energy_functional X (π := .refl _) (pair_chartAt r X) }
end ideal_saturation_main_theorems.spectral_sl2_analytic.product_manifold_block_decomposition

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem main_implication_spectral_sl2_analytic_7 : extended_hypotheses_spectral_sl2_analytic_3 → exists_product_cover := fun _ _ r X =>
  ⟨product_manifold_block_decomposition.power_sum_product_bound r X, .refl (Fin r → X.M), fun y => ⟨(product_manifold_block_decomposition.pair_chartAt r X y).1, (product_manifold_block_decomposition.pair_chartAt r X y).2⟩, fun y w => product_manifold_block_decomposition.block_diag_quadratic_form_decomp (fun i => X.g (y i)) w⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
