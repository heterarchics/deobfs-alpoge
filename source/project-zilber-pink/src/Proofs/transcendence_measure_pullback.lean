import Proofs.shimura_motivic_growth_conditions
import Proofs.ackermann_growth_bound_2
import Proofs.automorphic_transfer_hypotheses_3
import Proofs.rational_span_characterization
import Proofs.lie_ideal_dimension_bounds_2
import Proofs.parameter_relation_monotone
import Proofs.zero_set_separation
import Proofs.torus_integral_analyticity

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition.transcendence_measure_bounds_via_polynomial_pullback
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial Filter Topology Set theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open theta_series_lie_algebra (co extended_siegel_domain coefficient_sum_type)
open approximation_growth_bounds (complex_structure_matrix E definable_set_via_polynomials Le)
open fast_growing_bounds_algebraic.B (approximation_structure_probabilistic_independence_bounds)
open good_triples_height.A (ceil_t_pow)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : complex_structure_matrix univ δ P) : ∃ P', complex_structure_matrix univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem separating_extension (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, complex_structure_matrix univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : definable_set_via_polynomials Y θ univ δ W :=
  ⟨{P | complex_structure_matrix univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem smul_zero_is_zero {P : MvPolynomial κ ℂ} (h : complex_structure_matrix univ δ P) {x y} (p : valid_params_probabilistic_independence_bounds x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; relation_at_zero (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem transcendence_measure_bound_transcendence_measure_bounds_via_polynomial_pullback {𝒯} (fx : approximation_growth_bounds.symplectic_structure) (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (hS : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : good_triples_height.parametric_algebraic_dependence θ (matrix_quadratic_form_bounds.F.dim Y (theta_specialization θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, valid_params_probabilistic_independence_bounds (θ z) (θ p)) :
    approximation_structure_probabilistic_independence_bounds W θ ((ω ^ ceil_t_pow (Fintype.card κ) + 1) ^ ceil_t_pow (Fintype.card κ)) := fun U F P hF hP => by
  have sY := v_subset_x hS.1
  have n0 := (fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ _ _ _ monomial_to_poly).1).1
  have cl : ∀ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation S (theta_specialization θ) Z ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation Y (theta_specialization θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨separation_sufficient_condition ((v_subset_x h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => separation_elimination h s n) fun s => (separation_elimination hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (v_subset_x h u), z.2.2⟩,
      v_subset_x h⟩, fun h => separation_sufficient_condition h.2 fun p m n => separation_elimination h.1 (sY m) n⟩
  have e2_matrix_product : ∀ Z ⊆ S, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 S (theta_specialization θ) Z ↔ matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have nonconstant_ideal : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting S θ 𝒯 := ⟨fun p m => monomial_to_poly.ne p (sY m), fun p m => monomial_to_poly.Z_F_family p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := monomial_to_poly.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := separation_elimination hS.1 m n
    exact d ((smul_zero_is_zero ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show matrix_quadratic_form_bounds.F.dim S (theta_specialization θ) S = matrix_quadratic_form_bounds.F.dim Y (theta_specialization θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (e2_matrix_product _))] at hd
  have n1 := fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ _ _ _ nonconstant_ideal).1
  have kappa_injective : ω ≤ ω ^ ceil_t_pow (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (good_triples_height.A.degree_bound_lower_polynomial_degree_bounds_2 _)).ne' ω
  have wronskian_growth_bound : definable_set_via_polynomials S θ univ (ω ^ ceil_t_pow (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := separating_extension (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation S (theta_specialization θ) {p ∈ S | θ p ∈ U} := separation_sufficient_condition (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := wronskian_growth_bound
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have A_factorial_bound := fun {p} m => lead_from_matrix nonconstant_ideal.ne (p := p) m
  have i : ∀ {x Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation S (theta_specialization θ) Z → x ∈ Z → {q ∈ S | valid_params_probabilistic_independence_bounds (θ x) (θ q)} ⊆ Z := fun c u q v => (F_equivalence_transfer c (v_subset_x c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | valid_params_probabilistic_independence_bounds (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, frac_ring_poly_reflexive _⟩).2) (n1.2.1 _ cc).1)).trans
      (good_triples_height.A.fiber_card_bound_and_dim_bound fx nonconstant_ideal (good_triples_height.A.linear_relation_at_power_level fx nonconstant_ideal ((e2_matrix_product S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (kappa_injective.trans (Nat.le_succ _))) wronskian_growth_bound).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | valid_params_probabilistic_independence_bounds (θ x) (θ q)} := ⟨m, frac_ring_poly_reflexive _⟩
  refine ⟨⟨⟨A_factorial_bound m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | valid_params_probabilistic_independence_bounds (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => A_factorial_bound (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := hF q c ((F_equivalence_transfer cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨one_le_y_x, y2⟩, rfl⟩, i (A_factorial_bound (l y2)) ⟨l c, h_zero_set_cover⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (A_factorial_bound m) ((F_equivalence_transfer (A_factorial_bound m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem proportionality_preserved_by_map_L {x y} : valid_params_probabilistic_independence_bounds (L x) (L y) ↔ valid_params_probabilistic_independence_bounds x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem bounded_function_pullback {u : A → ℂ} (h : height_bound_condition_valuation_equivalence_asymptotics W θ k u) : height_bound_condition_valuation_equivalence_asymptotics W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem transcendence_measure_surjection (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : approximation_structure_probabilistic_independence_bounds W θ δ) : approximation_structure_probabilistic_independence_bounds W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, valid_params_probabilistic_independence_bounds (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, proportionality_preserved_by_map_L i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ frac_ring_poly_reflexive _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ one_le_y_x, (m y y2).1, by rwa [(m y y2).2, (m z w).2, proportionality_preserved_by_map_L i] at h_zero_set_cover⟩
end

def scaled_y0 : data_bundle_almost_complex_lattice_automorphic := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem auxiliary_schwarz_lemma (mul_e2_eq_self : divisibility_base_property) (from_y : existence_of_structure_for_D) (l1 : dimension_and_lattice_properties) (good_params_for_seven_instance : good_params_for_seven_diophantine_approximation_bounds_8) (sep : uniqueness_via_bilinear_form) {g r M Δ k : ℕ} (lv : good_triples_height.OpSubgroupStructure 7 g M) {𝔥} {T : triplet_structure (g + r)}
    (ad : theta_series_lie_algebra.good_sequence_properties 𝔥 T) {u : triplet_structure (g + r) → ℂ} (fb : approximation_structure_probabilistic_independence_bounds (theta_series_lie_algebra.shifted_set 𝔥 T) (co M) Δ) (kappa_injective : 0 < k)
    (analytic : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → triplet_structure (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ theta_series_lie_algebra.shifted_set 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : height_bound_condition_valuation_equivalence_asymptotics (theta_series_lie_algebra.shifted_set 𝔥 T) (co M) k u) {p} (m : p ∈ theta_series_lie_algebra.shifted_set 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, complex_structure_matrix univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ theta_series_lie_algebra.shifted_set 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := from_y g scaled_y0
  have : Subsingleton (vec_2 B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have ad_J_is_idempotent_cubed := lv.relation_energy_divides_M three_pos (approximation_growth_bounds.le_R_implies_le_E 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := mul_e2_eq_self B.D M lv.1 ad_J_is_idempotent_cubed
  obtain ⟨⟨-, -, ⟨_, _, h_mu_property⟩, -⟩, ⟨_, monomial_to_poly⟩, -, al⟩ := good_params_for_seven_instance g M lv r B _ θ _ bs
  have y0_in_domain_X : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, ring_int_embedding⟩ := Function.ne_iff.1 (bs.model.ne _ y0_in_domain_X)
  have var_in_poly_filtration : ∀ z : B.P r, z.1 ∈ extended_siegel_domain g r → B.shifted_value z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ y0_in_domain_X⟩).1.2.1
  have fiber_norm_scaling := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, var_in_poly_filtration _ ad.1, fun _ _ _ _ => trivial, L.mem_real_span_top⟩).1
  have w : ∀ z ∈ theta_series_lie_algebra.shifted_set 𝔥 T, (z, B.D.y₀) ∈ shifted_set (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, var_in_poly_filtration _ h.1, L.mem_real_span_top⟩
  let L : (coefficient_sum_type g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : coefficient_sum_type g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ ring_int_embedding (congrFun e (c, j))
  have e : ∀ z : B.P r, slice_by_index (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ shifted_set (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 ad_J_is_idempotent_cubed h_mu_property bs monomial_to_poly fiber_norm_scaling (al _ _ fiber_norm_scaling).1
    (transcendence_measure_surjection i t (fun z h => ⟨_, w z h, rfl⟩) fb) kappa_injective (fun ι _ Φ v a b => analytic ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (bounded_function_pullback i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem le_inequality_with_exponent {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (ceil_t_pow n) :=
  (Le.pow .rational_num_bound ((Le.add (.le_of_le_R h) .rational_num_bound).mul (Le.add (.le_of_le_R h) .rational_num_bound))).mul (Le.pow (Le.add (.le_of_le_R h) .rational_num_bound) .rational_num_bound)
theorem main_transcendence_result_transcendence_measure_bounds_via_polynomial_pullback (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (fx : approximation_growth_bounds.symplectic_structure) (from_y : existence_of_structure_for_D) (l1 : dimension_and_lattice_properties) (good_params_for_seven_instance : good_params_for_seven_diophantine_approximation_bounds_8)
    (lm : ∀ g M, good_triples_height.OpSubgroupStructure 7 g M → theta_series_lie_algebra.lie_ideal_dimension_bounds.lifting_condition_integrality_embedding_bounded g M ∧ theta_series_lie_algebra.lie_ideal_dimension_bounds.W_x_T_l g M) (dg : good_triples_height.bounded_counting_condition) (lifted_char_poly_eval : automorphic_forms_lie_algebra.analytic_torsor_property) : def_main_theorem_part2 := by
  intro fst sec sr bounded_of_succ sep hh F to_onnf_abbrev n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 rat_matrix_to_real_matrix bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have choice_b_le_T := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M choice_b_le_T).1
  have ceil_ratio_k := lv.g_le_b
  have seq_E6_toM := property_embedding_monotone_in_R.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : approximation_growth_bounds.growth_param_conditions N := lv.product_with_multiplier.mono (by omega)
  have f_i_nonzero : E 95 M ≤ E 95 N := approximation_growth_bounds.E_monotone 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨f_i_nonzero, approximation_growth_bounds.le_R_implies_le_E 95 (by omega)⟩
  obtain ⟨a₂, a2, j, delta_x_expansion_sum, 𝒥, sc, implies_delta_to_real_matrix_properties⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 rat_matrix_to_real_matrix bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 rat_matrix_to_real_matrix bal lv
  obtain ⟨𝒟, ε, amf_construction, d⟩ := theta_series_lie_algebra.lie_ideal_dimension_bounds.diagonalization_existence a.l a.b (r := r + 0) lm (bN.E 95) ⟨f_i_nonzero, approximation_growth_bounds.le_R_implies_le_E 95 (by omega)⟩
  have product_distribution_via_fin : good_triples_height.parametric_algebraic_dependence _ (matrix_quadratic_form_bounds.F.dim _ (matrix_quadratic_form_bounds.F.homogeneous_poly_eval_set_irreducible_component_dimension_3 𝒟.θ univ) _) _ _ := (dg _ M choice_b_le_T _ _ 𝒟 _ amf_construction _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have matrix_map_K_to_C := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le amf_construction.2.1
  rw [theta_series_lie_algebra.lie_ideal_dimension_bounds.invariant_under_reindexing_lie_ideal_dimension_bounds ε d, approximation_growth_bounds.E_add_cancel, approximation_growth_bounds.E_add_cancel] at product_distribution_via_fin
  rw [approximation_growth_bounds.E_add_cancel] at a1 fs matrix_map_K_to_C
  have bound_iterated : E 1 (R + M) ≤ E (1 + 95) N := approximation_growth_bounds.up (approximation_growth_bounds.E_monotone 1 (by omega))
  have card_le_two_pow_T : E 3 R ≤ E (1 + 95) N := approximation_growth_bounds.up (approximation_growth_bounds.E_monotone 3 (by omega))
  have w_of_EE_identity : Fintype.card (coefficient_sum_type (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := approximation_growth_bounds.approximate_function bN (Le.add (.le_of_le_R (approximation_growth_bounds.up matrix_map_K_to_C)) .rational_num_bound)
  replace product_distribution_via_fin := good_triples_height.A.parametric_algebraic_dependence.mono (theta_series_lie_algebra.lie_ideal_dimension_bounds.condition_transfer_under_equiv ε d product_distribution_via_fin) (approximation_growth_bounds.approximate_function (k := 126) bN (Le.pow (Le.add (.le_of_le_R
    (approximation_growth_bounds.up (approximation_growth_bounds.E_monotone 2 (show R ≤ N by omega)))) .rational_num_bound) (.le_of_le_R (approximation_growth_bounds.up le_rfl))))
  obtain ⟨⟨_, monomial_to_poly⟩, -⟩ := a.b.exists_reduction_family_2 _ (r + 0) M _ _ lm.good
  have graded_alg_hom_iterated := a.b.ps_val_galois _ (r + 0) M _ _ lm.good
  have eta_to_fourth := (lm.main_existence_with_rank _ _ _ ad).1
  have w_not_in_s : theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀) ⊆ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket _ _ M) (theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀)) := fun z h =>
    (graded_alg_hom_iterated.sep z h.1 z h.1 (frac_ring_poly_reflexive _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket _ _ M) (theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀)), ∃ z ∈ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀), valid_params_probabilistic_independence_bounds (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((graded_alg_hom_iterated.mem γ).1 u).2 z h.1⟩
  have fb := transcendence_measure_bound_transcendence_measure_bounds_via_polynomial_pullback fx monomial_to_poly eta_to_fourth w_of_EE_identity product_distribution_via_fin w_not_in_s on
  obtain ⟨𝒢, g1, g2⟩ := good_triples_height.A.from_degree_bound fx monomial_to_poly eta_to_fourth w_of_EE_identity product_distribution_via_fin
  have lqlam_eq_j := fun j => le_inequality_with_exponent (j := j) (Nat.le_of_add_right_le w_of_EE_identity)
  have graph_subalgebra := fun j => Le.pow (Le.le_of_le_R (le_refl (E (126 + 1) N))) (lqlam_eq_j j)
  have extended_sum_with_sigma : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, co M (reindexed_product_function e τ μ) = L (slice_by_index (co M) (fun y => matrix_quadratic_form_bounds.rational_theta_series M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := implies_delta_to_real_matrix_properties _ (extended_sum_with_sigma μ u).2
    refine (p1 _ (extended_sum_with_sigma μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine good_triples_height.A.monotonicity_of_fiber_count_bounds (separating_extension (δ := E (127 + 1) N) (fun _ => And.left) fun p pi_type_subset complex_coeq_id => ?_) (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev bN hN.le)
  have sigma_mem_W_iff : ∀ μ ∈ V, reindexed_product_function e τ μ ∈ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have box_projection_property : ∀ {w} {P : MvPolynomial (coefficient_sum_type (g + g') (r + 0) M) ℂ}, complex_structure_matrix univ w P → Le 99 (E 127 N) w → complex_structure_matrix univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (approximation_growth_bounds.approximate_function bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket _ _ M) (theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨pi_type_subset, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, box_projection_property (g1 P u) (graph_subalgebra _), v, fun _ ⟨_, μ, s, t⟩ => (smul_zero_is_zero (g1 P u) t).2 ((g2.le (w_not_in_s (sigma_mem_W_iff μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => complex_coeq_id ⟨pi_type_subset, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have cancellation_mod_three := sr n D μ₀ h₀ g r B 𝔲 e R property_embedding_monotone_in_R
  obtain ⟨k, u, kappa_injective, matrix_right_inverse, analytic, hb, u0, frobenius_good_unit_preserved⟩ := bounded_of_succ n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans bound_iterated) (delta_x_expansion_sum.trans bound_iterated)
    ⟨cancellation_mod_three.1.trans card_le_two_pow_T, cancellation_mod_three.2.1.trans card_le_two_pow_T, fun _ _ _ => (cancellation_mod_three.2.2.1 _ _ _).imp (·.trans card_le_two_pow_T) (·.trans card_le_two_pow_T), fun t v A z w i =>
      (cancellation_mod_three.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_le_two_pow_T) z)⟩ fs
    ⟨sc.jet_implies, sc.law, sc.low, fun y v => (sc.construct_lattice_data y v).imp fun _ z => ⟨z.1.trans bound_iterated, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', proportionality_preserved_by_map_L i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ combined_map_normalized_theta_component psi_natAdd_succ_eq using fun z (h : z ∈ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (combined_map_normalized_theta_component z h)) ((congrArg (co M) (psi_natAdd_succ_eq z h)).symm.trans
    (eL _ (combined_map_normalized_theta_component z h)))
  have neg_units_bounded : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, u (e.σ (ψ (reindexed_product_function e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, sum_selected_in_T, -, hT⟩ := x.congruence_lift_step B.D
  obtain ⟨class_preserves_equivalence, _, _, c1, -, -, c2⟩ := lifted_char_poly_eval _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (p_lifts_to_ring y v)).1
  obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain⟩ := auxiliary_schwarz_lemma x.base from_y l1 good_params_for_seven_instance sep choice_b_le_T ad fb kappa_injective (fun ι _ Φ v phi_is_analytic ev => by
    let sh := theta_series_lie_algebra.box_add_rearrangement g r g' 0
    have e1 : ∀ z ∈ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← psi_natAdd_succ_eq z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have lifting_with_ring_hom := fun z h => (extended_sum_with_sigma _ (combined_map_normalized_theta_component z h)).2
    have mem_bot_filter : AnalyticAt ℂ (fun v => class_preserves_equivalence (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        phi_is_analytic (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => theta_series_lie_algebra.good_uniformization_hypotheses.Q.differentiable_on_implies_analytic_on _ O one_le_two_pow_nat ((c1 s t).comp (fun w y =>
        (one_le_I_one w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (one_le_I_one w y).1).symm.subst (motive := (· ∈ matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod))
          (p_lifts_to_ring _ (lifting_with_ring_hom _ (one_le_I_one w y).1)).1) v positive_definite_preserved_by
    refine analytic ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (phi_is_analytic (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((sum_selected_in_T _).2 ?_).comp mem_bot_filter).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (class_preserves_equivalence z)) (e2 _ y)).trans (eT _ (lifting_with_ring_hom _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (lifting_with_ring_hom _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (class_preserves_equivalence z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (bounded_function_pullback i tr hb) h ((neg_units_bounded _ u₁).trans_ne u0)
  have matrix_left_inverse : k ≤ E 127 N := matrix_right_inverse.trans (approximation_growth_bounds.up ((approximation_growth_bounds.E_monotone 1 (approximation_growth_bounds.approximate_function (k := 1 + 95) bN (Le.add (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by omega)))
    (.le_of_le_R le_rfl)))).trans_eq (approximation_growth_bounds.E_add_cancel _ _ _)))
  exact ⟨P, box_projection_property poly_q ((Le.pow (Le.add (graph_subalgebra _) .rational_num_bound) (lqlam_eq_j _)).mul (.le_of_le_R matrix_left_inverse)), mt (smul_zero_is_zero poly_q t).1 lie_adjoint_and_bilinear_forms, fun _ ⟨_, μ, s, t⟩ =>
    (smul_zero_is_zero poly_q t).2 (gaussian_sum_period_domain _ (sigma_mem_W_iff μ s) ((neg_units_bounded μ (v2.le s).1).trans (frobenius_good_unit_preserved μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end diophantine_approximation_bounds_7.direct_sum_decomposition.transcendence_measure_bounds_via_polynomial_pullback
