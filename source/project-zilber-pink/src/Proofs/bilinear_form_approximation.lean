import Proofs.descent_approximation_framework
import Proofs.continuity_lie_algebra_maps
import Proofs.symplectic_bilinear_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Std
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure height_growth_structure isomorphism_intertwining one_step_reduction irreducibility_and_nonzero theta_functoriality root_system_parameters multiplicative_submultiplicative)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property uniformly_expressible_family)
open L (gl_int_to_matrix_R)

theorem bilinear_form_invariance_under_scaling {D : data_bundle_almost_complex_lattice_automorphic} {h : sq_matrix D.n ℝ} (a : N.is_good_transform D h) (y v : vec_2 D.n ℝ) : evaluation_norm_bound D (h *ᵥ y) (h *ᵥ v) = evaluation_norm_bound D y v := by
  rw [evaluation_norm_bound, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, evaluation_norm_bound]
theorem iterate_R_ge_two {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ evaluation_norm_bound D y v ∧ evaluation_norm_bound D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, mu_is_nonzero, a⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (Q := D.real_quadratic_operator y) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 h).2
  obtain ⟨S, S0, b⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.bilinear_deriv_lift (toBilin' (D.real_quadratic_operator y))
  exact ⟨μ, S, mu_is_nonzero, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem matrix_eq_entrywise {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : sq_matrix D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * evaluation_norm_bound D y (A *ᵥ v) ≤ evaluation_norm_bound D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, mu_is_nonzero, S0, a⟩ := iterate_R_ge_two h
  refine ⟨⌈S / μ⌉₊, fun A k kappa_injective b i j => (le_div_iff₀ kappa_injective).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have matrix_right_inverse := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) mu_is_nonzero.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at matrix_right_inverse
  refine le_of_eq_of_le ?_ matrix_right_inverse
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem integer_abs_bound_shift {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → sq_matrix D.n ℝ) {η : ℝ} (eta_pos : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : sq_matrix D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, evaluation_norm_bound D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * evaluation_norm_bound D y v := by
  obtain ⟨μ, S, mu_is_nonzero, S0, a⟩ := iterate_R_ge_two h
  have c : ContinuousAt (fun u : bracket_structure D.n => (of u)⁻¹) (1 : sq_matrix D.n ℝ) := continuousAt_matrix_inv (1 : sq_matrix D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : bracket_structure D.n in 𝓝 (1 : sq_matrix D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : sq_matrix D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos eta_pos mu_is_nonzero)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 eta_pos.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : data_bundle_almost_complex_lattice_automorphic) (y₀ : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℝ)
structure automorphic_data_structure_standard_approximation_transfer (k : ℕ) (Γ : Subgroup (gl_int D.n)) (Ω : Set (vec_2 D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → sq_matrix D.n ℝ)
    (f : ι → vec_2 D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ symplectic_structure D (l a), ∃ h ∈ height_growth_structure D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ height_growth_structure D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ height_growth_structure D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * evaluation_norm_bound D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ evaluation_norm_bound D y₀ v
  fixed_point_approximation_with_spectral_bound : ∀ h ∈ height_growth_structure D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, evaluation_norm_bound D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * evaluation_norm_bound D y₀ v) → ∀ x, (∀ i, x ∈ symplectic_structure D (l (a i))) → compatible_subring_structure D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ symplectic_structure D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ compatible_subring_structure D (1 / k) x' x
  grp : ∀ γ ∈ Γ, gl_int_to_matrix_R ℝ γ ∈ height_growth_structure D ∧ (∀ y ∈ Ω, multiplicative_action_instance γ y ∈ Ω) ∧ ∀ y ∈ D.X, multiplicative_action_instance γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | compatible_subring_structure D r (multiplicative_action_instance γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * gl_int_to_matrix_R ℝ γ.1 = gl_int_to_matrix_R ℝ γ.1 * l a ∧
    ∀ y ∈ symplectic_structure D (l a), f (γ • a) (multiplicative_action_instance γ.1 y) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ k * f a y
  extract_witness_from_existential_bounded_field_degree_framework : ∀ a, D.smooth_decay_condition (f a) ∧ ∀ y ∈ symplectic_structure D (l a), p_adic_norm_formula D k (f a) y ≤ 1
def finset_inr_univ : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (gl_int D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), automorphic_data_structure_standard_approximation_transfer c η D y₀ t k Γ Ω s l f →
  ∃ u, D.smooth_decay_condition u ∧ (∀ y ∈ D.X, p_adic_norm_formula D k u y ≤ c ∧ ∀ γ ∈ Γ, u (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ symplectic_structure D (l a), (∀ x, compatible_subring_structure D 1 x y → x ∈ Ω) → p_adic_norm_formula D k (u - f a) y ≤ 1 / 2
end

theorem square_matrix_ring_iso_and_inverse {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : sq_matrix n ℝ ≃+* sq_matrix m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem multiplicative_property_preserved {D : data_bundle_almost_complex_lattice_automorphic} {f j : vec_2 D.n ℝ → ℂ} (a : D.smooth_decay_condition f) (b : D.smooth_decay_condition j) (k : ℕ) : D.smooth_decay_condition fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, bound_iterated, k_leq_R_bound⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (bound_iterated.pow k), fun y m => by simp only [a2 y m, k_leq_R_bound y m]⟩

theorem transfer_approximation_property (cn : image_density_property) (tr : lie_algebra_padic_definitions) (gp : gl_n_over_l) (st : one_step_reduction) (D₁ : data_bundle_almost_complex_lattice_automorphic) (t₁ : Fin 2 → sq_matrix D₁.n ℝ) {η : ℝ} (eta_pos : 0 < η)
    (a1 : ∀ i, uniformly_expressible_family D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, isomorphism_intertwining D₁ D g → (∀ i, t i * g = g * t₁ i) → finset_inr_univ c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := matrix_eq_entrywise (D := D₁) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  obtain ⟨δ, δ0, intermediate_field_witness, g_inverse_lipschitz⟩ := integer_abs_bound_shift matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V t₁ eta_pos
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k derivation_vanishes_on_k0 Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, two_pow_le_ack_three⟩ := square_matrix_ring_iso_and_inverse r.1 r.2.1
  obtain ⟨T1, iterated_tower_bounds, -, irreducible_triple_structure, j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, diophantine_approximation_and_covering⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : vec_2 D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => two_pow_le_ack_three y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → sq_matrix D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ symplectic_structure D (Φ h) ↔ x ∈ symplectic_structure D₁ h := fun h x => and_congr (max_bound_bounded_arithmetic_instances_3_2 x) (by rw [mv, inj])
  have cl : ∀ ρ x y, compatible_subring_structure D ρ (g *ᵥ x) (g *ᵥ y) ↔ compatible_subring_structure D₁ ρ x y := fun ρ x y => and_congr (max_bound_bounded_arithmetic_instances_3_2 x) (by
    rw [← mulVec_sub, ← evaluation_norm_bound, iterated_tower_bounds, evaluation_norm_bound])
  have int_vec_to_rat : ∀ h, Φ h ∈ height_growth_structure D ↔ h ∈ height_growth_structure D₁ := fun h => (diophantine_approximation_and_covering h _ (p1 h)).2.1
  have ring_int_embedding : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (h_main_implication x m).1, z]; simp)
  have fiber_norm_scaling : ∀ (F : vec_2 D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → p_adic_norm_formula D k F (g *ᵥ x) = p_adic_norm_formula D₁ k F₁ x := fun F F₁ x m e => by
    rw [p_adic_norm_formula, p_adic_norm_formula, e, ← (h_main_implication x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have d_dx2 : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ring_int_embedding x m), one_pow, mul_one]
  obtain ⟨φ, q_bracket_bound, pm_identity⟩ : ∃ φ : gl_int D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = gl_int_to_matrix_R ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = multiplicative_action_instance γ (g *ᵥ x) := fun γ x => by rw [← mv, pm_identity]; rfl
  have h_height_growth : ∀ γ ∈ Γ, (φ γ).1 ∈ height_growth_structure D₁ := fun γ m => (int_vec_to_rat _).1 (pm_identity γ ▸ (w.grp γ m).1)
  have pair_element : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.twisted_determinant (integer_cast_bound_at_level D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.twisted_determinant ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := diophantine_approximation_and_covering _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (h_height_growth γ m)).1) x n
    rwa [pm_identity] at this
  have kappa_injective : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ q_bracket_bound).symm.toMonoidHom
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ symplectic_structure D₁ (l a) ∩ symplectic_structure D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (int_vec_to_rat h).1 bound_iterated, (inj _ _).1 ((mv _ _).symm.trans k_leq_R_bound), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h bound_iterated k_leq_R_bound i => by
      obtain ⟨a, c1, α, c2, abs_le_one_cases, main_result_step_three⟩ := w.den _ ((int_vec_to_rat h).2 bound_iterated) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h bound_iterated
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((int_vec_to_rat α).1 c2), e2 _ k kappa_injective fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := main_result_step_three (g *ᵥ v)
      rw [← map_sub, mv, mv, iterated_tower_bounds, iterated_tower_bounds] at this
      rw [← bilinear_form_invariance_under_scaling b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 (b.1.2 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h bound_iterated k_leq_R_bound a b s0 s1 n0 n1 x m c => by
      have card_le_two_pow_T := (g1 h bound_iterated).1.1
      have n : ∀ i a, W.approx_pair_polynomial_approximation_bounds_2 D₁ δ h (t₁ i) (l a) → ∀ v, evaluation_norm_bound D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * evaluation_norm_bound D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, iterated_tower_bounds, iterated_tower_bounds, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, bilinear_form_invariance_under_scaling card_le_two_pow_T]
        exact g_inverse_lipschitz u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.fixed_point_approximation_with_spectral_bound _ ((int_vec_to_rat h).2 bound_iterated) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le intermediate_field_witness 2)⟩)
      rw [← two_pow_le_ack_three x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨h_height_growth γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((max_bound_bounded_arithmetic_instances_3_2 y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ q_bracket_bound).surjective γ
      rw [show Γ.equivMapOfInjective φ q_bracket_bound γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ q_bracket_bound γ).1 = φ γ.1 from rfl]
      obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := w.eqv γ a
      refine ⟨bound_iterated, Φ.injective (by rwa [map_mul, map_mul, pm_identity]), fun y m => ?_⟩
      have z := ring_int_embedding y m.1
      have z' := ring_int_embedding _ ((g1 _ (h_height_growth _ γ.2)).1.2 y m.1)
      rw [ac, card_le_two_pow_T _ ((fx _ _).2 m), eq_div_of_mul_eq z (pair_element _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨multiplicative_property_preserved ((irreducible_triple_structure _).1 (w.extract_witness_from_existential_bounded_field_degree_framework a).1) delta_eq_difference.1 k, fun y m => (fiber_norm_scaling _ _ y m.1 (d_dx2 a y m.1)).ge.trans ((w.extract_witness_from_existential_bounded_field_degree_framework a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (irreducible_triple_structure _).2 (by simpa only [p2] using multiplicative_property_preserved u1 delta_x_expansion_sum.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [max_bound_bounded_arithmetic_instances_3_2] at m
    refine ⟨(fiber_norm_scaling _ u x m (by simp only [p2])).trans_le ((double_submodule_via_product x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (double_submodule_via_product x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← pair_element γ n x m]
    ring
  · rw [fx] at m
    exact (fiber_norm_scaling _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← d_dx2 a x m.1])).trans_le
      (triple_product_of_t_minus_one_is_zero a x m fun z n => o _ ((cl _ _ _).2 n))

end almost_complex_lattice_automorphic.descent_approximation_framework.Std
