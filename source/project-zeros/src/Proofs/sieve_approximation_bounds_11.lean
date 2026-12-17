module
public import Proofs.action_distance_zmod_shift
public import Proofs.cone_tendsto_product_dist
public import Proofs.cone_sequence_extension
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem neighborhood_transfer {Θ Λ : Type} {Y : product_finite_type → Θ} {Z : product_finite_type → Λ} (h : measurable_wrt Y Z) {u : w.A.M.F}
    (hu : stabilizer_of_coloring Y u) : stabilizer_of_coloring Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem action_leq_bound (act : Γ → Δ → Γ) (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin κ => ξ)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have drop_first_var_aeval : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have corollary_Q := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        corollary_Q.1 (funext fun _ => hab)
      exact congrFun e drop_first_var_aeval
    · intro c
      obtain ⟨a, ha⟩ := corollary_Q.2 (fun _ => c)
      exact ⟨a drop_first_var_aeval, congrFun ha drop_first_var_aeval⟩
  refine ⟨hb, fun A X h_mul_le_16 => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with h_act_def
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [h_act_def, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [h_act_def, ha]⟩
  have h_u_exists_4 : uniform_fiber_cardinality act' := equiv_is_valid (Equiv.ofBijective act' hb')
  obtain ⟨orthogonal_pair_l⟩ : Nonempty product_finite_type := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A orthogonal_pair_l, X orthogonal_pair_l)⟩
  obtain ⟨true_side_finset, -, h_trans_3⟩ := additive_combinatorics_sieve.Cone.cone_truncation_and_extension.cone_sequence_extension h_mul_le_16
  have hU : uniform_random_variable fun ω (k : Fin κ) => true_side_finset k ω := h_trans_3 (Fin κ) Fin.valEmbedding
  obtain ⟨h_upper_bound_7, h_ae_linear⟩ := (indep_pi_iff (E := fun k : Fin κ => true_side_finset k)).1 hU
  set f₁ : (product_finite_type → Γ × Δ) → w.A.M.F := fun E => (approximation_data_field_sieve_construction.box ξ y).Y E
  set f₂ : (product_finite_type → Γ × Δ) → w.A.M.F := fun E => (approximation_data_field_sieve_construction.box ξ y).Y (act' ∘ E)
  have eqv_instance : Eqv f₁ := (approximation_data_field_sieve_construction.box ξ y).eqv
  have h_equiv_comp : Eqv f₂ := Eqv.comp (approximation_data_field_sieve_construction.box ξ y).eqv h_u_exists_4
  have hconst : ∀ E : product_finite_type → Γ × Δ, uniform_random_variable E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm,
      Eqv.invariant_x eqv_instance eqv_instance h_mul_le_16 hE, Eqv.invariant_x h_equiv_comp h_equiv_comp h_mul_le_16 hE, Eqv.invariant_x eqv_instance h_equiv_comp h_mul_le_16 hE]
  have hfst : ∀ k : Fin κ, stabilizer_of_coloring (true_side_finset k) (ξ.Y fun o => (true_side_finset k o).1) := fun k =>
    neighborhood_transfer (fun ω ω' e => by rw [e]) (ξ.fix _ (uniform_random_variable.fst_2 (h_upper_bound_7 k)))
  have hsnd : ∀ k : Fin κ, stabilizer_of_coloring (true_side_finset k) (y.Y fun o => (true_side_finset k o).2) := fun k =>
    neighborhood_transfer (fun ω ω' e => by rw [e]) (y.fix _ (uniform_random_variable.snd (h_upper_bound_7 k)))
  have hact : ∀ k : Fin κ, stabilizer_of_coloring (true_side_finset k) (ξ.Y fun o => act (true_side_finset k o).1 (true_side_finset k o).2) := by
    intro k
    have hu : uniform_random_variable (act' ∘ true_side_finset k) := (h_upper_bound_7 k).comp h_u_exists_4
    refine neighborhood_transfer (Y := fun o => act (true_side_finset k o).1 (true_side_finset k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (uniform_random_variable.fst_2 hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (true_side_finset k o).1) ∈ zero_valued_set w.A (true_side_finset k) := fun k =>
    ⟨hfst k, ξ.mean _ (uniform_random_variable.fst_2 (h_upper_bound_7 k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (true_side_finset k o).2) ∈ zero_valued_set w.A (true_side_finset k) := fun k =>
    ⟨hsnd k, y.mean _ (uniform_random_variable.snd (h_upper_bound_7 k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (true_side_finset k o).1 (true_side_finset k o).2) ∈ zero_valued_set w.A (true_side_finset k) := fun k =>
    ⟨hact k, ξ.mean _ (uniform_random_variable.fst_2 ((h_upper_bound_7 k).comp h_u_exists_4))⟩
  have hu : ∀ k : Fin κ, f₁ (true_side_finset k) ∈ zero_valued_set w.A (true_side_finset k) := fun k =>
    ⟨(approximation_data_field_sieve_construction.box ξ y).fix _ (h_upper_bound_7 k), (approximation_data_field_sieve_construction.box ξ y).mean _ (h_upper_bound_7 k)⟩
  have boolean_component_weight : ∀ k : Fin κ, f₂ (true_side_finset k) ∈ zero_valued_set w.A (true_side_finset k) := fun k =>
    ⟨neighborhood_transfer (Y := act' ∘ true_side_finset k) (fun ω ω' e => by simp only [Function.comp, e])
      ((approximation_data_field_sieve_construction.box ξ y).fix _ ((h_upper_bound_7 k).comp h_u_exists_4)), (approximation_data_field_sieve_construction.box ξ y).mean _ ((h_upper_bound_7 k).comp h_u_exists_4)⟩
  obtain ⟨-, hr1⟩ := additive_combinatorics_sieve.product_dist_and_shift w.A h_ae_linear hx hx'
  obtain ⟨-, norm_inv_two_real_le_one⟩ := additive_combinatorics_sieve.product_dist_and_shift w.A h_ae_linear hx'' hx'
  obtain ⟨hd, -⟩ := additive_combinatorics_sieve.product_dist_and_shift w.A h_ae_linear hu boolean_component_weight
  have b_in_k0 : uniform_random_variable fun o => ((fun k : Fin κ => (true_side_finset k o).1), (fun k : Fin κ => (true_side_finset k o).2)) :=
    hU.comp (equiv_is_valid (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ b_in_k0
  have hP' : dist (span_of_finset_pairwise Finset.univ fun k : Fin κ => f₁ (true_side_finset k))
      (span_of_finset_pairwise Finset.univ fun k : Fin κ => f₂ (true_side_finset k)) ≤ δ := by
    have e1 : span_of_finset_pairwise Finset.univ (fun k : Fin κ => f₁ (true_side_finset k)) =
        span_of_finset_pairwise Finset.univ (fun k : Fin κ => ξ.Y fun o => (true_side_finset k o).1) ⊞₂
          span_of_finset_pairwise Finset.univ (fun k : Fin κ => y.Y fun o => (true_side_finset k o).2) := hr1.symm
    have e2 : span_of_finset_pairwise Finset.univ (fun k : Fin κ => f₂ (true_side_finset k)) =
        span_of_finset_pairwise Finset.univ (fun k : Fin κ => ξ.Y fun o => act (true_side_finset k o).1 (true_side_finset k o).2) ⊞₂
          span_of_finset_pairwise Finset.univ (fun k : Fin κ => y.Y fun o => (true_side_finset k o).2) := norm_inv_two_real_le_one.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (span_of_finset_pairwise Finset.univ fun k : Fin κ => f₁ (true_side_finset k))
      (span_of_finset_pairwise Finset.univ fun k : Fin κ => f₂ (true_side_finset k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (true_side_finset k) (h_upper_bound_7 k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_delta_nonneg_3 : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have h_nonneg_expression : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 h_nonneg_expression
  have hD0 : 0 ≤ D := dist_nonneg
  have log_bound_8 : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) h_delta_nonneg_3 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt h_nonneg_expression.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact log_bound_8

end spectral_character_approximation.normalization_structure
