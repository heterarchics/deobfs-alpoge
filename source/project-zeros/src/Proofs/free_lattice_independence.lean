module

public import Proofs.shear_matrix_equidistribution
public import Proofs.pairing_operation_laws
public import Proofs.lebesgue_action_bound
public import Proofs.bijective_action_independence
public import Proofs.uniform_random_action
public import Proofs.product_bounded_by_sqrt_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem indep_of_pair_fst.indep_fst {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable A :=
  uniform_random_variable.comp h (prod_fst_is_valid (Γ := Γ) (Φ := Δ))

theorem indep_of_pair_fst.pair_independent_snd {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable X :=
  uniform_random_variable.comp h (prod_snd_is_valid (Φ := Γ) (Γ := Δ))

theorem indep_of_pair_fst.indep_group_action {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : product_finite_type → Γ}
    {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact uniform_random_variable.comp h (equiv_is_valid (Equiv.ofBijective _ hg))


theorem le_monotone_in_delta {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X h_mul_le_16 => (h.2 A X h_mul_le_16).trans hδ⟩

theorem le_approximate_triangle {act : Γ → Δ → Γ} {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : corner_distance_structure ξ index_map_x e) : Le act index_map_x y (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have hA := indep_of_pair_fst.indep_fst h_mul_le_16
  have hA' := indep_of_pair_fst.indep_fst (indep_of_pair_fst.indep_group_action h.1 h_mul_le_16)
  have h1 := op_lipschitz (index_map_x.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := op_lipschitz (ξ.Y fun o => act (A o) (X o)) (y.Y X) (index_map_x.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X h_mul_le_16
  calc _ ≤ dist (index_map_x.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (index_map_x.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (index_map_x.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (index_map_x.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem le_approximate_triangle_y {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : corner_distance_structure y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have hX := indep_of_pair_fst.pair_independent_snd h_mul_le_16
  have e1 := hn X hX
  have h1 := op_lipschitz (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := op_lipschitz (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X h_mul_le_16
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem le_map_index {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : uniform_fiber_cardinality f) : Le (fun a d => act a (f d)) ξ (preimage_2 f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_mul_le_16 => ?_⟩
  obtain ⟨hA, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16
  have hX' : uniform_random_variable fun o => f (X o) := uniform_random_variable.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : uniform_random_variable fun o => (A o, f (X o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem le_equiv_reindex {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (preimage_2 e (equiv_is_valid e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X h_mul_le_16 => ?_⟩
  have hU : uniform_random_variable fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact uniform_random_variable.comp h_mul_le_16 (equiv_is_valid (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem le_additivity {act : Γ → Δ → Γ} {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act index_map_x y' δ') : Le act (add ξ index_map_x) (add y y') (δ + δ') := by
  exact binary_operation_le.le_additivity h h'

theorem le_monotone_under_add_right {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : approximation_data_field_sieve_construction w Δ) : Le act ξ (add y p) δ := by
  exact binary_operation_le.le_monotone_under_add_right h p

theorem smul_le_mono {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← smul_dist_add, ← smul_dist_add, normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left (h.2 A X h_mul_le_16) c.2

theorem le_entropy_transfer {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → tiling_type)
    (b : tiling_type → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ)) (perturbed_element_construction ρ ψ (zero_2 : approximation_data_field_sieve_construction w Δ)) 0 := by
  exact lebesgue_bound_via_bijective_action.le_entropy_transfer hact ρ φ ψ b hb hφ

theorem le_compose {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X h_mul_le_16 => ?_⟩
  have h1 := h.2 A X h_mul_le_16
  have h2 := h'.2 (fun o => act (A o) (X o)) X (indep_of_pair_fst.indep_group_action h.1 h_mul_le_16)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem le_inverse_action {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X h_mul_le_16 => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (indep_of_pair_fst.indep_group_action hb' h_mul_le_16)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem le_truncation {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (scale_tower θ ξ) (scale_tower θ y) δ := by
  exact bijective_action_independence_scaling.le_truncation h θ

theorem le_fst_projection {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {fst_projection_fn : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d) (hfst : ∀ p d, (act p d).1 = fst_projection_fn p.1 d)
    {ξ : approximation_data_field_sieve_construction w (Γ × Φ)} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le fst_projection_fn (push ξ) y δ := by
  exact uniform_random_variable_action_projections.le_fst_projection h₀ hfst h

theorem le_snd_projection {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {fst_projection_fn : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = fst_projection_fn a p.1) {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le fst_projection_fn ξ (push y) δ := by
  exact uniform_random_variable_action_projections.le_snd_projection hsnd h

theorem le_product_projection {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {fst_projection_fn : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d)
    (hfst : ∀ p r, (act p r).1 = fst_projection_fn p.1 r.1) {ξ : approximation_data_field_sieve_construction w (Γ × Φ)} {y : approximation_data_field_sieve_construction w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le fst_projection_fn (push ξ) (push y) δ := by
  exact uniform_random_variable_action_projections.le_product_projection h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem le_pi_root_sum_square {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {G : ∀ α, approximation_data_field_sieve_construction w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (approximation_data_field_sieve_construction.iInf_mem_x F) (approximation_data_field_sieve_construction.iInf_mem_x G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact product_leq_sqrt_sum_sq.le_pi_root_sum_square h

end Pi

end matrix_word_data

end spectral_character_approximation
