import Proofs.integral_eval_ring_hom
import Proofs.symplectic_form_bilinear

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.rho_structure
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action)

section matrix_entrywise_analytic_complex_structure_analytic_matrices
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def matrix_entrywise_analytic_complex_structure_analytic_matrices (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def analytic_subring_coe {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : matrix_entrywise_analytic_complex_structure_analytic_matrices S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def eval_general {S : Set X} (p : S) : matrix_entrywise_analytic_complex_structure_analytic_matrices S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (matrix_entrywise_analytic_complex_structure_analytic_matrices S).subtype

def ring_hom_agreement_on_vanishing_elements (S : Set X) : ℂ →+* matrix_entrywise_analytic_complex_structure_analytic_matrices S :=
  (Pi.constRingHom S ℂ).codRestrict (matrix_entrywise_analytic_complex_structure_analytic_matrices S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem analytic_subring_evaluation_injective {S : Set X} {a b : matrix_entrywise_analytic_complex_structure_analytic_matrices S} (h : ∀ p, eval_general p a = eval_general p b) : a = b := Subtype.ext (funext h)

end matrix_entrywise_analytic_complex_structure_analytic_matrices

theorem analytic_subring_is_integral_domain_analytic_subring_integrality (hC : good_uniformization_hypotheses.lattice_fundamental_domain_bound) (left_kernel_of_one_minus_eps : good_uniformization_hypotheses.strip_domain_existence) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)} (hc : good_set_conditions h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ good_uniformization_hypotheses.transcendence_flatness_framework g)
    (hS : IsConnected S) : IsDomain (matrix_entrywise_analytic_complex_structure_analytic_matrices S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (matrix_entrywise_analytic_complex_structure_analytic_matrices S) := (eval_general ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (matrix_entrywise_analytic_complex_structure_analytic_matrices S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, lift_upper_half_plane⟩ := a.2
    obtain ⟨G, hG, gb_result⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => analytic_subring_evaluation_injective fun q => (gb_result q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (analytic_subring_evaluation_injective fun p => (lift_upper_half_plane p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, bound_iterated, k_leq_R_bound⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := k_leq_R_bound _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((bound_iterated s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => fiber_action_on_point γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := extend_action γ) (f := fun w => (s w).1)
        (((left_kernel_of_one_minus_eps g).2.2 γ).1 _ (hs _ ((bound_iterated s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, fiber_action_on_point γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.u_range_countable γ hγ _ ((bound_iterated s hs').2 w h1)
    have := congrArg (eval_general ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (gb_result ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((lift_upper_half_plane ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem extract_bool_block_is_analytic {g : ℕ} (b : Bool) (v : upper_triangle_function (g + g)) : AnalyticAt ℂ (extract_bool_block b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [extract_bool_block, good_uniformization_hypotheses.restrict_upper, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : good_uniformization_hypotheses.finset_inr_univ (g + g) => ℂ) _).analyticAt v

theorem analytic_at_composed_function (hA : theta_norm_determinant_power_relation) {g M m : ℕ} (l : ℕ) (c₀ : separating_model_data g M) (b : Bool) (a : lie_algebra_basis_structure g) (q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m))
    (h : sym (extract_bool_block b q.1) ∈ symm_implies g) (h0 : rational_theta_series M (sym (extract_bool_block b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m) => pair_well_formed l c₀ (sym (extract_bool_block b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m) => coefficient_true_branch (sym (extract_bool_block b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : upper_triangle_function g => coefficient_true_branch (sym v) y) (f := fun q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m) => extract_bool_block b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := extract_bool_block b) (extract_bool_block_is_analytic b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem option_fin_extension_iff {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = matrix_to_complex f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, matrix_to_complex], fun h => funext fun o => by simp [matrix_to_complex, h]⟩

theorem complex_exponential_at_rational_is_algebraic {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (complex_exponential_at_rational h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : complex_exponential_at_rational h k ^ (8 * h ^ 2) = 1 := by
    rw [complex_exponential_at_rational, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem theta_product_expansion_theta_series_analytic_framework {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : lie_algebra_basis_structure g → ℂ} (S : zeta_measure_structure h ζ u) (κ : ℂ) (a : lie_algebra_basis_structure g) :
    ∃ s : (fin_g_coproduct g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * closure_transfer_across_spans (-a) (unit_factor_of_two m)) / 2 ^ g *
      (u (h • unit_factor_of_two m) / κ) ^ 3 * (u (-a + -a + h • unit_factor_of_two m) / κ) := by
  obtain ⟨s, hs⟩ := S.base_case_trivial_2
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [valuation_gauss_sum_transcendence.zeta_periodic_mod S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * closure_transfer_across_spans (-a) (unit_factor_of_two m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem orbit_closure_of_point_orbit_is_arithmetic (hC : good_uniformization_hypotheses.lattice_fundamental_domain_bound) (left_kernel_of_one_minus_eps : good_uniformization_hypotheses.strip_domain_existence) (hA : theta_norm_determinant_power_relation) (hS : uniform_growth_bound) (hE : algebra_extension_step) : tate_curve_property := by
  intro g M m n h_fderiv_dot L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ block_to_move_alt hl p₀ hp₀ hind
  classical
  haveI := analytic_subring_is_integral_domain_analytic_subring_integrality hC left_kernel_of_one_minus_eps block_to_move_alt.block_to_move_alt block_to_move_alt.hs block_to_move_alt.conn
  have h_last_bound_4 : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := h_fderiv_dot
  let W : Fin (n + 1) → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun i => analytic_subring_coe (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let option_eval_selector : MvPolynomial (Fin (n + 1)) ℚ →+* matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := eval₂Hom ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_nilpotent : ∀ p : 𝒮, (eval_general p).comp option_eval_selector = mvPolynomial_eval_ring_hom fun i => p.1.1 (finSuccEquiv n i) := fun p => adic_complete_ring_hom_unique fun i => by
    rw [eval_ring_hom_X_analytic_subring_integrality, RingHom.comp_apply, eval₂Hom_X']; rfl
  have ring_homomorphism_composition_special_vectors_and_weights : ∀ i, option_eval_selector.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact option_eval_selector.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → option_eval_selector.IsIntegralElem (ring_hom_agreement_on_vanishing_elements 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (option_eval_selector.comp C) ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let weighted_sum_construction_probabilistic_independence_bounds : Fin m → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun i => analytic_subring_coe (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, option_eval_selector.IsIntegralElem (weighted_sum_construction_probabilistic_independence_bounds i) := fun i => by
    obtain ⟨q, hq, e⟩ := integral_iff_is_integral_elem.1 (hξ i)
    refine ⟨q, hq, analytic_subring_evaluation_injective fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := block_to_move_alt.special_mu_set p p.2
    rw [Polynomial.hom_eval₂, h_nilpotent, map_zero, ← funext (option_fin_extension_iff.1 e1), show eval_general p (weighted_sum_construction_probabilistic_independence_bounds i) = val φ (ξ i) from e2 i]
    exact eval2_ring_hom_compatibility φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (extract_bool_block b p.2.1) ∈ symm_implies g ∧ rational_theta_series M (sym (extract_bool_block b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = growth_factor_growth_sequence_moments M c₀ (sym (extract_bool_block b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -, iterate_ack_four_le_ack_six⟩ := (block_to_move_alt.special_mu_set p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (iterate_ack_four_le_ack_six c).1⟩, ⟨a2, a_le_t_minus_invR_times_J_with_Q, fun c => (iterate_ack_four_le_ack_six c).2⟩]
  let U : Bool → lie_algebra_basis_structure g → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun b a => analytic_subring_coe (fun p => pair_well_formed l c₀ (sym (extract_bool_block b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m) => pair_well_formed l c₀ (sym (extract_bool_block b q.1)) a)
      (analytic_at_composed_function hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have S_maps_basis_into_U : ∀ b a (p : 𝒮), eval_general p (U b a) = complex_span_of_rational_lattice (2 * l) (sym (extract_bool_block b p.1.2.1)) a / rational_theta_series M (sym (extract_bool_block b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, option_eval_selector.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) h_last_bound_4 _ (hτ b p p.2).1).1
    have inv_gamma_mul_eq_one : ∀ μ : fin_g_coproduct g → Fin 2, option_eval_selector.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • unit_factor_of_two μ)) := fun μ => by
      let c : separating_model_data g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • unit_factor_of_two μ) = weighted_sum_construction_probabilistic_independence_bounds (cond b (I.u' c) (I.u c)) := analytic_subring_evaluation_injective fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [S_maps_basis_into_U, growth_factor_growth_sequence_moments, complex_span_of_rational_lattice]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => coefficient_true_branch _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, unit_factor_of_two, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine integral_from_power_relation (κ := fin_g_coproduct g → Fin 2) option_eval_selector (U b)
      (valuation_gauss_sum_transcendence.periodic_function_finite_range _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => analytic_subring_evaluation_injective fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [S_maps_basis_into_U, S_maps_basis_into_U, e, valuation_gauss_sum_transcendence.u_shift_by_smul (sys p), valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.zeta_periodic_mod (sys p) (b := 0) (closure_transfer_across_spans ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((fin_g_coproduct g → Fin 2) → Fin 2) → (fin_g_coproduct g → Fin 2) → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun s μ =>
        ring_hom_agreement_on_vanishing_elements 𝒮 (complex_exponential_at_rational (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * closure_transfer_across_spans (-a) (unit_factor_of_two μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • unit_factor_of_two μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • unit_factor_of_two μ)) = 0 := analytic_subring_evaluation_injective fun p => by
        obtain ⟨s, hs⟩ := theta_product_expansion_theta_series_analytic_framework (sys p) (rational_theta_series M (sym (extract_bool_block b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, S_maps_basis_into_U]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (complex_exponential_at_rational_is_algebraic h_last_bound_4 _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (inv_gamma_mul_eq_one μ).mul _ ((inv_gamma_mul_eq_one μ).mul _ (inv_gamma_mul_eq_one μ))
  obtain ⟨h_extra_24, φ₀, e1, e2⟩ := block_to_move_alt.special_mu_set p₀ hp₀
  have aeval_injective : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := rep_ratfunc_extension hT φ₀ (by rw [funext (option_fin_extension_iff.1 e1)]; exact aeval_injective)
  have h_j_not_mem_t : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (option_fin_extension_iff.1 e1 i)
  have wronskian_nonzero : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := integral_extension_property_analytic_subring_integrality hE hT.1 option_eval_selector (eval_general ⟨p₀, hp₀⟩) j (by
    rw [h_nilpotent]; exact adic_complete_ring_hom_unique fun i => by rw [eval_ring_hom_X_analytic_subring_integrality, RingHom.comp_apply, eval_ring_hom_X_analytic_subring_integrality, h_j_not_mem_t])
  choose Z integer_matrix_one total_scale using fun k => h1 _ (iC _ (complex_exponential_at_rational_is_algebraic h_last_bound_4 k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : field_data g L := ⟨Z, V false, V true, j, sum_deriv_f_eval p₀.2, auxiliary_main p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, compatible_embedding_predicate G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (eval_general ⟨p, hp⟩)
    exact ⟨ψ, ⟨option_fin_extension_iff.2 fun i => hψ _ (ring_homomorphism_composition_special_vectors_and_weights i) _ (h_j_not_mem_t i), fun i => (hψ _ (iX i) _ (wronskian_nonzero i)).symm,
      fun k => hψ _ (iC _ (complex_exponential_at_rational_is_algebraic h_last_bound_4 k)) _ (total_scale k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, total_scale, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨option_fin_extension_iff.2 h_j_not_mem_t, fun i => (wronskian_nonzero i).symm, total_scale, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext wronskian_nonzero]; exact h_extra_24
  · obtain ⟨ψ, ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := rep_ratfunc_extension hT ψ (by rw [funext (option_fin_extension_iff.1 u1), e]; exact aeval_injective)
    obtain ⟨s, hs⟩ := automorphism_agreeing_on_basis hT j j' fun i => by rw [hj' _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i), option_fin_extension_iff.1 u1 i, e, h_j_not_mem_t]
    have k : ∀ a ∈ integral_closure_with_rationals T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (algebraic_element_in_integral_closure_analytic_subring_integrality h)).trans (ha a h)),
      option_fin_extension_iff.2 fun i => (k _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (option_fin_extension_iff.1 u1 i), fun i => (double_submodule_via_product i).trans (k _ (hξ i)).symm,
      fun i => (k _ (integer_matrix_one i)).trans (triple_product_of_t_minus_one_is_zero i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer.rho_structure
