import Proofs.spectral_operator_sl2

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open operator_data_spectral_sl2_analytic
namespace gl_valuation_lift
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem completion_of_continuous_linear_map_applied (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem composition_completes (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (conjugate_operator e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [conjugate_operator]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : structure_good_function X u a) :
    structure_good_function X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => completion_of_continuous_linear_map_applied _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (completion_of_continuous_linear_map_applied _ _).trans (congrArg _ (h _))⟩
theorem push_eigenvalue_bound_zero {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : structure_good_function X u 0) :
    structure_good_function X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem via_tendsto {X X' : Module.End ℂ S} (ad : auxiliary_data_transcendence_bounded_freeness X X') {u : Completion S} (l : structure_good_function X u 0) : is_orthogonal_family X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : structural_identities_prop) (st : domain_invariance_prop) (group_span_via_action : orthogonal_complement_solvability_prop) (term_mul : basis_characterization_prop) {P : operator_data_spectral_sl2_analytic S} {P₀ : operator_data_spectral_sl2_analytic S₀} (p : P.main_hypothesis_hodge_spectral_operators_and_structures) (p₀ : P₀.main_hypothesis_hodge_spectral_operators_and_structures)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.matrix_submodule_retraction b) (f₀ : P₀.matrix_submodule_retraction b₀)
include st p in
theorem adjoint_kernel_orthogonality {u : Completion S} (m : u ∈ P.joint_orthogonal_complement) : structure_good_function P.d_minus u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st group_span_via_action term_mul p p₀ f f₀
theorem mk_word {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.d_minus s) = P₀.d_minus (y' s)) {u : Completion S} (l : structure_good_function P.d_minus u 0) : co b₀ (y.completion u) = matrix_representation_spectral_sl2_analytic_2 b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.joint_orthogonal_complement := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := group_span_via_action S P p (u - ∑ i, co b u i • b i) (((term_mul S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.d_minus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) (by simp) fun t => by
    rw [inner_sub_right, via_tendsto ad l t, via_tendsto ad (adjoint_kernel_orthogonality st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((term_mul S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.d_minus (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem geometric_bound_sequence {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.d_minus s) = P₀.d_minus (e s)) (h' : ∀ s, e' (P₀.d_minus s) = P.d_minus (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.d_minus s) = P.d_minus (x' s)) (a' : ∀ s, x'' (P.d_minus s) = P.d_minus (x s)) : matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b x * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ (conjugate_operator e e' x) := by
  ext i j
  have l := push_eigenvalue_bound_zero h' (adjoint_kernel_orthogonality st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := mk_word k st group_span_via_action term_mul p p₀ f f₀ h (push_eigenvalue_bound_zero a' l)
  rw [mk_word k st group_span_via_action term_mul p p f f a l, ← composition_completes, mulVec_mulVec] at this
  exact (congrFun this i).symm
end gl_valuation_lift
open gl_valuation_lift

theorem spectral_chain_of_six_hypotheses_implies_conclusion : spectral_decomposition_axioms → structural_identities_prop → domain_invariance_prop → orthogonal_complement_solvability_prop → basis_characterization_prop → isomorphism_invariance_prop → dual_height_comparison := by
  intro pl k st group_span_via_action term_mul tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, conjugate_operator, io.left]
  have h : ∀ s, e (P.d_minus s) = P₀.d_minus (e s) := fun s => by simp [operator_data_spectral_sl2_analytic.d_minus, operator_data_spectral_sl2_analytic.commutator_N_d, n, io.d]
  have h' : ∀ s, e' (P₀.d_minus s) = P.d_minus (e' s) := fun s => by rw [← io.left (P.d_minus _), h, io.right]
  have w : ∀ s, P.N (P.d_minus s) = P.d_minus (P.N s) - P.d_minus s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have denominator_bound_bound_expression_positivity : matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.N * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.N :=
    hN ▸ geometric_bound_sequence k st group_span_via_action term_mul p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨denominator_bound_bound_expression_positivity, fun x c => geometric_bound_sequence k st group_span_via_action term_mul p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun coordinate_cell => ?_⟩
  · rw [← completion_of_continuous_linear_map_applied]
    exact mk_word k st group_span_via_action term_mul p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, generator_Lambda_formula⟩ := t coordinate_cell
  obtain ⟨-, -, -, -, g, s, -⟩ := term_mul S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := term_mul S₀ P₀ p₀ r b₀ f₀
  have eT : self_matrix_representation b₀ P₀.T * matrix_representation_spectral_sl2_analytic_2 b₀ b e = matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.T := by
    simp only [operator_data_spectral_sl2_analytic.T, map_add, map_smul, map_sub, ← denominator_bound_bound_expression_positivity, ← eL, ← generator_Lambda_formula, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * self_matrix_representation b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end ideal_saturation_main_theorems.spectral_sl2_analytic
