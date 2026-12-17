import Proofs.system_data_valid_solution
import Proofs.theta_function_system
import Proofs.companion_matrix_encoding
import Proofs.analytic_inverse_quadratic
import Proofs.hecke_character_lattice_forms

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.analytic_divisibility_contour multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open Filter Topology MvPolynomial

theorem periodic_analytic_is_linear {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have T_r_determine_point {P Q : D → E} {w} (countable_polynomial : ContinuousAt P w) (box_theta_transform : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (countable_polynomial.sub box_theta_transform).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P coefficient_with_base hP using lift
  have of_target (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(coefficient_with_base w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact T_r_determine_point (coefficient_with_base z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (coefficient_with_base w).fderiv.differentiableAt.congr_of_eventuallyEq (of_target w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (T_r_determine_point (coefficient_with_base w).continuousAt ((coefficient_with_base _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((coefficient_with_base w).eventually_analyticAt.and (of_target w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : alg_closure_Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem lattice_coset (h : analytic_theta_conditions e Λ f) {z z' w : Fin g →
    ℂ} (a : ring_aut_scalar_relation f σ z w) : ring_aut_scalar_relation f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := ring_aut_scalar_nonzero h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem local_analytic_quotient_lift (h : analytic_theta_conditions e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (morphism_evaluation_at_points : ∀ w, ring_aut_scalar_relation f σ (Z w) w)
    (hW : ∀ z, ring_aut_scalar_relation f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.functoriality_of_complex_torus h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have vec_val_fin_to_nat_valued : Differentiable ℂ F := differentiable_pi.2 fun i => eval_differentiable_galois_evaluation_ideal _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have bound_A_by_F : AnalyticAt ℂ F y :=
    differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ vec_val_fin_to_nat_valued.differentiableOn y trivial
  choose c hc using morphism_evaluation_at_points
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (eval_scaled_homogeneous_galois_evaluation_ideal _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (prod_powers_nonzero d fun j =>
      ring_aut_scalar_nonzero h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, coefficient_with_base, -, -, base_change_index⟩ :=
    theta_structure_matrix_quadratic_forms.elim_2 ⟨h.diff, h.ne, h.derivative_injectivity, h.inj, h.q_bounded_closed_is_compact⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at coefficient_with_base base_change_index
  refine ⟨P ∘ F, coefficient_with_base.comp bound_A_by_F, ?_⟩
  filter_upwards [bound_A_by_F.continuousAt.eventually base_change_index, bound_A_by_F.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem additive_homomorphism_existence (h : analytic_theta_conditions e Λ f) (valuation_submodule_valuation_counting_bounds_2 : ∀ z, ∃ w,
    ring_aut_scalar_relation f σ z w) (surjective_cover : ∀ w, ∃ z, ring_aut_scalar_relation f σ z w)
    (origin : ring_aut_scalar_relation f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, ring_aut_compatible_with_phi f σ φ := by
  refine ring_aut_induces_quotient_map h valuation_submodule_valuation_counting_bounds_2 (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using valuation_submodule_valuation_counting_bounds_2
  choose Z morphism_evaluation_at_points using surjective_cover
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : ring_aut_scalar_relation f σ z (x 0))
    (a' : ring_aut_scalar_relation f σ z' (x 1)) :
      ring_aut_scalar_relation f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ring_aut_scalar_mod_lattice h ((lattice_coset h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((lattice_coset h (morphism_evaluation_at_points _)).1 a) ((lattice_coset h (morphism_evaluation_at_points _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.q_bounded_closed_is_compact
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := periodic_analytic_is_linear (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (theta_structure_matrix_quadratic_forms.lattice_isolated_at_zero ⟨h.diff, h.ne, h.derivative_injectivity, h.inj, h.q_bounded_closed_is_compact⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v boolean_component_weight => (law (x + v) ((ring_aut_scalar_mod_lattice h (morphism_evaluation_at_points _)).2 (by
      simpa using boolean_component_weight 0 trivial))
      ((ring_aut_scalar_mod_lattice h (morphism_evaluation_at_points _)).2 (by
        simpa using boolean_component_weight 1 trivial))).1 (hW _)) (local_analytic_quotient_lift h morphism_evaluation_at_points hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

theorem abelian_variety_exp_normalization (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : theta_structure_matrix_quadratic_forms f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, lifts_to_algebra_hom e y (f z))
    (upper_range_set_is_closed : ∀ σ : fixing_subgroup_galois_scheme_definitions (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : proper_integral_group_obj K) (F : abelian_var_structure A e g) (c : chart_data_matrix_quadratic_forms A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, lifts_to_algebra_hom e y (f z) → ∃ P,
        points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp (T z)) ∧
        (∀ (P : admissible_prime_spectrum A) y z, points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp (T z) →
          (c.lifts_to_affine P.to_left_component y ↔ lifts_to_algebra_hom e y (f z))) ∧
        ∀ (P : admissible_prime_spectrum A) (y : Fin m → algebraic_closure_Q_galois_scheme_definitions) (s : intermediate_field_degree_as_set_function K),
          c.lifts_to_affine P.to_left_component y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : analytic_theta_conditions e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.main_existence_with_galois_condition K fun σ hσ => by
    let τ : fixing_subgroup_galois_scheme_definitions (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine additive_homomorphism_existence tor (upper_range_set_is_closed τ).2 (fun w => ?_) (upper_range_set_is_closed τ).1
    obtain ⟨z, a, q⟩ := (upper_range_set_is_closed τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ring_aut_scalar_nonzero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : topological_krull_dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_equals_index_count tor).trans (by simp)
  obtain ⟨F⟩ := ((main_conjecture_statement_matrix_quadratic_forms_7 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.continuous_equiv_from_sections tor (w := F.exp) ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.choose_integral_root, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.G_property_transference_main_8 P.to_left_component y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.membership_iff_scalar_condition z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).chart_data_scalar_equiv.1 (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function c (algebraMap K algebraic_closure_Q_galois_scheme_definitions) e (P := (u z).to_monoid_hom)
      ((hu.co z).chart_data_scalar_equiv.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      evaluation_map_injective_galois_evaluation_ideal B e ((additive_monoid_hom_to_obj.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.G_property_transference_main_8 (s • P).to_left_component fun i => s.1 (y i) :=
      affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map c (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) k
    refine ⟨fun q i j => ?_, fun q => affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.ext c (P := (s • P).to_monoid_hom)
      (Q := P.to_monoid_hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.chart_data_scalar_equiv.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.chart_data_scalar_equiv.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField IntermediateField

def padic_norm_dominance_matrix_quadratic_forms_3 (n : ℕ) (u : algebraic_closure_Q_galois_scheme_definitions) (v : Set algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def pairwise_norm_dominance (n : ℕ) {g : ℕ} (y : pair_of_fin_functions (Fin g) 8 → algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∀ a b : pair_of_fin_functions (Fin g) 8,
    padic_norm_dominance_matrix_quadratic_forms_3 n (y a) (y '' {b' | ∃ t, pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 2 • t})

def fixed_by_ring_autos_mod_p (n : ℕ) (z : algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) (γ : RingAut algebraic_closure_Q_galois_scheme_definitions),
  n < p → padic_power_compatibility ι 1 γ → γ z = z

def algebraic_proportionality_condition {g N M s : ℕ} (w : pair_of_fin_functions (Fin g) s → pair_of_fin_functions (Fin g) N → algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∃ (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (Ω : _) (κ : ℂ),
  valid_kahler_potential Ω ∧ κ ≠ 0 ∧ ∀ l b, lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) b = κ * e (w l b)

structure construction_data_structure_matrix_quadratic_forms (g k m : ℕ) where
  classes : Set (pair_of_fin_functions (Fin g) k)
  table : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) → pair_of_fin_functions (Fin g) (16 * k) → algebraic_closure_Q_galois_scheme_definitions
  eval_quadratic_form_on_lattice : pair_of_fin_functions (Fin g) 8 → algebraic_closure_Q_galois_scheme_definitions
  value : Fin m → pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) → algebraic_closure_Q_galois_scheme_definitions
  origin : Fin m → algebraic_closure_Q_galois_scheme_definitions
  triple_from_pair : List ((Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → algebraic_closure_Q_galois_scheme_definitions)

namespace construction_data_structure_matrix_quadratic_forms

variable {g k m : ℕ} (c : construction_data_structure_matrix_quadratic_forms g k m)

def class_divisibility_condition (b : pair_of_fin_functions (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (pair_nat_to_int_cast b).1 ⬝ᵥ (pair_nat_to_int_cast a).2 - (pair_nat_to_int_cast b).2 ⬝ᵥ
    (pair_nat_to_int_cast a).1

structure good_hypotheses (K : intermediate_field_Q_galois_scheme_definitions) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, pair_nat_to_int_cast a = 0
  ring_hom_preserves_gaussian_sum : algebraic_proportionality_condition (M := scaled_tower_exponent_bound g k) c.table
  y_bound_implies_integral : Submodule.span algebraic_closure_Q_galois_scheme_definitions (Set.range c.value) = Submodule.span algebraic_closure_Q_galois_scheme_definitions ((fun b l =>
    c.table l b) '' {b | c.class_divisibility_condition b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span algebraic_closure_Q_galois_scheme_definitions {Q | Q ∈ c.triple_from_pair}
  bounded_degree_polynomial_representation_height_integrality_etale_results : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.triple_from_pair, ∀ μ, Q μ ∈ K
  zero : ∀ l, pair_nat_to_int_cast l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', pair_nat_to_int_cast b' = (2 * k) • pair_nat_to_int_cast b → c.table l b' = c.eval_quadratic_form_on_lattice b
  distance_is_little_o : pairwise_norm_dominance n c.eval_quadratic_form_on_lattice
  unramified_at_good_places : ∀ l, ∀ a ∈ c.classes, ∀ t,
    pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • (pair_nat_to_int_cast a + k • t) →
    ∀ i j, fixed_by_ring_autos_mod_p n (c.value i l / c.value j l)

def choice_admissibility (H : ℕ) : Prop :=
  k + m + c.triple_from_pair.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.triple_from_pair, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def character_origin_condition {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) : Prop :=
  ∃ ch : chart_data_matrix_quadratic_forms A.X (Fin m), ch.lifts_to_affine (0 : admissible_prime_spectrum A).to_left_component c.origin ∧
  ∀ y : Fin m → algebraic_closure_Q_galois_scheme_definitions, (∃ P : admissible_prime_spectrum A, ch.lifts_to_affine P.to_left_component y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end construction_data_structure_matrix_quadratic_forms

def main_equivalence_prop : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) g
  (F : abelian_var_structure A e g) Ω k n
  (y : pair_of_fin_functions (Fin g) 8 → algebraic_closure_Q_galois_scheme_definitions), 2 ≤ n → k ≠ 0 → lattice_omega_condition F.exp.ker Ω k →
    lifts_to_algebra_hom e y (eval_quadratic_form_on_lattice 8 Ω) →
  (bounded_degree_property_matrix_quadratic_forms g n A ↔ pairwise_norm_dominance n y ∧
    ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w) (s : intermediate_field_degree_as_set_function K) (P : admissible_prime_spectrum A), n < E.p →
    padic_power_compatibility E.e 1 s.1 → 4 • P = 0 → s • P = P)

def span_membership_property : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : abelian_data g k C Γ) F, X.is_theta_function F →
  F ∈ Submodule.span ℂ (Set.range X.torsion_theta_value)

def discr_coprime_equivalence : Prop := ∀ (L : intermediate_field_Q_galois_scheme_definitions) [NumberField L] (n : ℕ),
  (∀ z ∈ L, fixed_by_ring_autos_mod_p n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end matrix_quadratic_forms

end
