import Proofs.path_valuation_finite_dim
import Proofs.neighborhood_counting_approximation
import Proofs.triangulation_transfer
import Proofs.opaque_bound_implication

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.T MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds smooth_decay_condition)
open theta_series_lie_algebra (hom_preserves_smul fixes_low_vectors co)

theorem smul_zero_is_zero {κ : Type} {Q : MvPolynomial κ ℂ} {k : ℕ} (h : Q.IsHomogeneous k) {x y : κ → ℂ} (p : valid_params_probabilistic_independence_bounds x y) : eval x Q = 0 ↔ eval y Q = 0 := by
  obtain ⟨s, s0, rfl⟩ := p
  rw [hom_preserves_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
section
variable {A κ : Type} (Y : Set A) (Θ : A → κ → ℂ) (δ : ℕ)
def definable_by_bounded_degree_polynomials (P : A → Prop) : Prop := ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ Q ∈ 𝒢, ∃ k ≤ δ, Q.IsHomogeneous k) ∧
  ∀ z ∈ Y, P z ↔ ∀ Q ∈ 𝒢, eval (Θ z) Q = 0
def good_point_structure_analytic_rigidity_jet_transfer (W : A → Prop) : Prop := ∃ (P : A → Prop) (ι : Type) (_ : Finite ι) (U : ι → A → Prop), definable_by_bounded_degree_polynomials Y Θ δ P ∧ (∀ k, definable_by_bounded_degree_polynomials Y Θ δ (U k)) ∧
  ∀ z ∈ Y, W z ↔ P z ∧ ∀ k, ¬ U k z
def structure_factorization_bound (φ : A → A) : Prop := ∃ G : κ → MvPolynomial κ ℂ, (∀ i, (G i).IsHomogeneous 1) ∧
  ∀ z ∈ Y, φ z ∈ Y ∧ valid_params_probabilistic_independence_bounds (Θ (φ z)) fun i => eval (Θ z) (G i)
variable {Y Θ δ} {P W : A → Prop} {φ : A → A} {z z' : A}
theorem definable_by_bounded_degree_polynomials.all {ι : Type} {P : ι → A → Prop} (h : ∀ i, definable_by_bounded_degree_polynomials Y Θ δ (P i)) : definable_by_bounded_degree_polynomials Y Θ δ fun z => ∀ i, P i z := by
  choose 𝒢 a b using h
  exact ⟨⋃ i, 𝒢 i, fun Q m => let ⟨i, u⟩ := Set.mem_iUnion.1 m; a i Q u, fun z m => ⟨fun u Q v =>
    let ⟨i, v⟩ := Set.mem_iUnion.1 v; (b i z m).1 (u i) Q v, fun u i => (b i z m).2 fun Q v => u Q (Set.mem_iUnion.2 ⟨i, v⟩)⟩⟩
theorem definable_by_bounded_degree_polynomials.congr (h : definable_by_bounded_degree_polynomials Y Θ δ P) (e : ∀ z ∈ Y, W z ↔ P z) : definable_by_bounded_degree_polynomials Y Θ δ W := h.imp fun _ u => ⟨u.1, fun z m => (e z m).trans (u.2 z m)⟩
theorem definable_by_bounded_degree_polynomials.theta_proportionality (h : definable_by_bounded_degree_polynomials Y Θ δ P) (m : z ∈ Y) (m' : z' ∈ Y) (p : valid_params_probabilistic_independence_bounds (Θ z) (Θ z')) : P z ↔ P z' :=
  let ⟨_, a, b⟩ := h
  (b z m).trans ((forall₂_congr fun Q v => let ⟨_, _, u⟩ := a Q v; smul_zero_is_zero u p).trans (b z' m').symm)
theorem definable_by_bounded_degree_polynomials.pull (h : definable_by_bounded_degree_polynomials Y Θ δ P) (l : structure_factorization_bound Y Θ φ) : definable_by_bounded_degree_polynomials Y Θ δ fun z => P (φ z) := by
  obtain ⟨⟨𝒢, a, b⟩, G, g, m⟩ := And.intro h l
  refine ⟨bind₁ G '' 𝒢, Set.forall_mem_image.2 fun Q v => (a Q v).imp fun k u => ⟨u.1, by simpa using! u.2.aeval G g⟩, fun z o =>
    (b _ (m z o).1).trans (Iff.trans (forall₂_congr fun Q v => ?_) Set.forall_mem_image.symm)⟩
  obtain ⟨k, -, u⟩ := a Q v
  rw [theta_series_lie_algebra.eval_bind_eval]
  exact smul_zero_is_zero u (m z o).2
theorem definable_by_bounded_degree_polynomials.predicate_monotone_in_radius_v2 (h : definable_by_bounded_degree_polynomials Y Θ δ P) : approximation_growth_bounds.definable_set_via_polynomials Y Θ Set.univ δ {z ∈ Y | P z} :=
  h.imp fun _ u => ⟨fun Q v => ⟨u.1 Q v, fun _ => trivial⟩, Set.ext fun z => and_congr_right (u.2 z)⟩
theorem definable_by_bounded_degree_polynomials.ev (h : definable_by_bounded_degree_polynomials Y Θ δ P) {x : ℂ → A} (o : smooth_decay_condition fun t => Θ (x t)) (m : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ Y) (n : ¬ P (x 0)) :
    ∀ᶠ t in 𝓝 0, ¬ P (x t) := by
  obtain ⟨𝒢, -, b⟩ := h
  obtain ⟨Q, v, u⟩ : ∃ Q ∈ 𝒢, eval (Θ (x 0)) Q ≠ 0 := by simpa [b _ (m 0 (mem_ball_self one_pos))] using n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, (theta_series_lie_algebra.N.mvPoly_eval_analytic o Q 0 (mem_ball_self one_pos)).continuousAt.eventually_ne u] with t t1 t2
  exact fun w => t2 ((b _ (m t t1)).1 w Q v)
theorem good_point_structure_analytic_rigidity_jet_transfer.theta_proportionality (h : good_point_structure_analytic_rigidity_jet_transfer Y Θ δ W) (m : z ∈ Y) (m' : z' ∈ Y) (p : valid_params_probabilistic_independence_bounds (Θ z) (Θ z')) : W z ↔ W z' :=
  let ⟨_, _, _, _, a, b, c⟩ := h
  (c z m).trans ((and_congr (a.theta_proportionality m m' p) (forall_congr' fun k => ((b k).theta_proportionality m m' p).not)).trans (c z' m').symm)
theorem good_point_structure_analytic_rigidity_jet_transfer.pull (h : good_point_structure_analytic_rigidity_jet_transfer Y Θ δ W) (l : structure_factorization_bound Y Θ φ) : good_point_structure_analytic_rigidity_jet_transfer Y Θ δ fun z => W (φ z) :=
  let ⟨_, ι, i, _, a, b, c⟩ := h
  ⟨_, ι, i, _, a.pull l, fun k => (b k).pull l, fun z m => c _ (l.choose_spec.2 z m).1⟩
variable {α β : Type} {u : A → α → ℂ} {v : A → β → ℂ} (n : ∀ z ∈ Y, u z ≠ 0 ∧ v z ≠ 0) {p p' : MvPolynomial α ℂ} {k : ℕ}
  (h : p.IsHomogeneous k) (h' : p'.IsHomogeneous k) (l : k < δ)
include n h h' l
theorem bilinear_form_definable (j j' : β) : definable_by_bounded_degree_polynomials Y (fun z => top_level_sigma_equals_base (u z) (v z)) δ fun z => eval (u z) p * v z j = eval (u z) p' * v z j' := by
  refine ⟨Set.range fun i : α × β => rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j'), Set.forall_mem_range.2 fun i =>
    ⟨k + 1, l, (h.rename_isHomogeneous.mul (isHomogeneous_X _ _)).sub (h'.rename_isHomogeneous.mul (isHomogeneous_X _ _))⟩, fun z m => ?_⟩
  have e : ∀ i : α × β, eval (top_level_sigma_equals_base (u z) (v z)) (rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j')) =
      v z i.2 ^ k * u z i.1 * (eval (u z) p * v z j - eval (u z) p' * v z j') := fun i => by
    have y : top_level_sigma_equals_base (u z) (v z) ∘ (·, i.2) = v z i.2 • u z := funext fun _ => mul_comm _ _
    simp only [map_sub, map_mul, eval_X, eval_rename, y, hom_preserves_smul h, hom_preserves_smul h', top_level_sigma_equals_base]
    ring
  obtain ⟨⟨i, a⟩, i', b⟩ := And.intro (Function.ne_iff.1 (n z m).1) (Function.ne_iff.1 (n z m).2)
  simp only [Set.forall_mem_range, e]
  exact ⟨fun w i => by rw [w, sub_self, mul_zero], fun w => sub_eq_zero.1 ((mul_eq_zero.1 (w (i, i'))).resolve_left
    (mul_ne_zero (pow_ne_zero _ b) a))⟩
theorem linear_evaluation_definable : definable_by_bounded_degree_polynomials Y (fun z => top_level_sigma_equals_base (u z) (v z)) δ fun z => eval (u z) p = eval (u z) p' :=
  (definable_by_bounded_degree_polynomials.all fun j => bilinear_form_definable n h h' l j j).congr fun z m => ⟨fun w _ => by rw [w], fun w =>
    let ⟨j, b⟩ := Function.ne_iff.1 (n z m).2; mul_right_cancel₀ b (w j)⟩
end

variable {g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯}
theorem height_inv_real_le_two (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (M0 : 0 < M) (h2 : 2 ∣ M) (hb : B.D.Base M θ 𝒯) {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} (i : fixes_low_vectors γ) {δ : gl_int B.D.n}
    (d : δ ∈ B.D.tag_of 3) : structure_factorization_bound (B.X r) (slice_by_index (co M) θ) (map_submodule_by_linear γ δ) := by
  obtain ⟨π, m, H⟩ := (theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_representation_data a.G a.l a.b).existence_permutation_phase_factor M0 h2 i
  obtain ⟨G, g1, g2⟩ := automorphic_transfer_framework.M.linear_combination_of_evaluations x hb (inv_mem (set_antitone_in_M x.lv _ (one_dvd 3) d))
  refine ⟨fun k => C (matrix_quadratic_form_bounds.ex (m (k.1.1, π.symm k.1.2) / (4 * M))) * rename (((k.1.1, π.symm k.1.2), ·)) (G k.2),
    fun k => (g1 _).rename_isHomogeneous.C_mul _, fun z o => ⟨⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l i o.1, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv d o.2⟩, ?_⟩⟩
  obtain ⟨s, s0, e⟩ := H _ o.1
  obtain ⟨t, t0, e'⟩ := g2 _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv d o.2)
  rw [good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right] at e'
  refine ⟨t / s, div_ne_zero t0 s0, funext fun k => ?_⟩
  have e1 := e (k.1.1, π.symm k.1.2)
  have y : slice_by_index (co M) θ z ∘ (((k.1.1, π.symm k.1.2), ·)) = co M z.1 (k.1.1, π.symm k.1.2) • θ z.2 := rfl
  simp only [Equiv.apply_symm_apply] at e1
  rw [map_mul, eval_C, eval_rename, y, hom_preserves_smul (g1 _), congrFun e' k.2]
  change _ * (_ * (t * _)) = t / s * (co M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 z.1) (k.1.1, k.1.2) * θ (multiplicative_action_instance δ z.2) k.2)
  rw [e1]
  field_simp

theorem bounded_coset_covering (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (M0 : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n),
    G.card ≤ (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial * (4 * M) ^ Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) * (M ^ B.D.n) ^ B.D.n ∧ ∀ γ, fixes_low_vectors γ →
      ∀ δ ∈ B.D.tag_of 3, ∃ t ∈ G, fixes_low_vectors t.1 ∧ t.2 ∈ B.D.tag_of 3 ∧ t.1⁻¹ * γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M ∧ t.2⁻¹ * δ ∈ B.D.tag_of M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Γ, g1, g2⟩ := (theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_representation_data a.G a.l a.b).finite_transversal_existence_galois_action_height_bounds (g := g) (r := r) M0 h2
  choose! ρ r1 r2 using fun (t : Fin B.D.n → Fin B.D.n → ZMod M) (h : ∃ γ ∈ B.D.tag_of 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  refine ⟨Γ ×ˢ Finset.univ.image ρ, (Finset.card_product _ _).trans_le (Nat.mul_le_mul g1 (Finset.card_image_le.trans (by simp))),
    fun γ i δ d => ?_⟩
  obtain ⟨γ', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := g2 γ i
  obtain ⟨δ', v0, v1, v2⟩ : ∃ δ' ∈ Finset.univ.image ρ, δ' ∈ B.D.tag_of 3 ∧
      δ'.1.map (Int.castRingHom (ZMod M)) = δ.1.map (Int.castRingHom (ZMod M)) :=
    ⟨_, Finset.mem_image_of_mem ρ (Finset.mem_univ _), r1 _ ⟨δ, d, rfl⟩, r2 _ ⟨δ, d, rfl⟩⟩
  refine ⟨(γ', δ'), Finset.mem_product.2 ⟨u1, v0⟩, double_submodule_via_product, v1, triple_product_of_t_minus_one_is_zero,
    ((x.lv _ M).1 _).2 ⟨(((x.lv _ 3).1 _).1 (mul_mem (inv_mem v1) d)).1, fun p q => ?_⟩⟩
  have : (δ'⁻¹ * δ).1.map (Int.castRingHom (ZMod M)) = (1 : sq_matrix B.D.n ℤ).map (Int.castRingHom (ZMod M)) := by
    rw [Units.val_mul, Matrix.map_mul, ← v2, ← Matrix.map_mul, δ'.inv_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ this p q).symm
end diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
