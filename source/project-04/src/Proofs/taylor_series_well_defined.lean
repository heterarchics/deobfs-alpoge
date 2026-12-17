import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace hahn_series_derivations

open MeasureTheory Set Filter Topology
open scoped ContDiff
open main_multivariable_approximation (complex_vector_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate complex_hessian_quadratic_form_main_multivariable_approximation compact_support_test_function)

variable {n : ℕ}

theorem complex_derivative_congr {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative f y v = complex_holomorphic_derivative g y v := by
  unfold main_multivariable_approximation.complex_holomorphic_derivative; rw [h.fderiv_eq]

theorem taylor_derivative_well_defined {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    pderiv_addMonoidHom f y v = pderiv_addMonoidHom g y v := by
  unfold main_multivariable_approximation.pderiv_addMonoidHom; rw [h.fderiv_eq]

theorem taylor_series_well_defined {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) :
    braid_vector f y = braid_vector g y := by
  funext j; exact complex_derivative_congr h _

theorem taylor_map_well_defined {a b : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n} {y : complex_vector_main_multivariable_approximation n} (h : a =ᶠ[𝓝 y] b) :
    matrix_vector_bilinear_form a y = matrix_vector_bilinear_form b y := by
  unfold matrix_vector_bilinear_form
  exact Finset.sum_congr rfl fun j _ => taylor_derivative_well_defined (h.mono fun z hz => congrFun hz j) _

theorem taylor_series_of_zero (y : complex_vector_main_multivariable_approximation n) : braid_vector (fun _ : complex_vector_main_multivariable_approximation n => (0 : ℂ)) y = 0 := by
  funext j; simp [braid_vector, main_multivariable_approximation.complex_holomorphic_derivative]

theorem taylor_map_of_zero (y : complex_vector_main_multivariable_approximation n) : matrix_vector_bilinear_form (fun _ : complex_vector_main_multivariable_approximation n => (0 : complex_vector_main_multivariable_approximation n)) y = 0 := by
  simp [matrix_vector_bilinear_form, main_multivariable_approximation.pderiv_addMonoidHom]

theorem taylor_derivative_smooth_on_open (hK : directional_derivative_properties) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O) {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : complex_vector_main_multivariable_approximation n) : ContDiffOn ℝ ∞ (fun z => pderiv_addMonoidHom g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem product_integrable_on_open (hK : second_order_derivative_properties) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O) {g θ : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : compact_support_test_function O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : measurable_fibration_structure Y n}

theorem section_local_properties (hG : C.manifold_structure) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} (hS : C.local_section O σ)
    {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.base_preimage ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.lintegral_tsum_ite_eq_change_of_vars O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem vanishes_if_all_powers_factor (hG : C.manifold_structure) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (complex_vector_main_multivariable_approximation n)} (hf : C.compactly_supported_on_base K f) {x : Y} (hx : x ∈ C.base_preimage)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.sec_vanishing x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem bounded_section_implies_compensator (hK : directional_derivative_properties) {v : Y → complex_vector_main_multivariable_approximation n} (fatou_component : C.compatible_shift_sequences v) : C.smooth_lift_on_base v := by
  intro x hx
  obtain ⟨g, hg⟩ := fatou_component x hx
  have aeval_height_bound_height_valuation_bounds : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] braid_vector g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ aeval_height_bound_height_valuation_bounds
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (pigeonhole_large_coordinate j) hgx).2

theorem bounded_section_implies_smooth_compensator (hK : full_closure_properties_bundle) (hG : C.manifold_structure) {v : Y → complex_vector_main_multivariable_approximation n} (fatou_component : C.compatible_shift_sequences v) :
    C.ring_like_structure_on_relation v := by
  have hs := bounded_section_implies_compensator hK.first fatou_component
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (complex_vector_main_multivariable_approximation n) v hs).2 O σ hS
  have h_pair_elim : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, compact_support_test_function O (fun y => complex_holomorphic_derivative θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (h_pair_elim j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * complex_holomorphic_derivative θ y w) O := fun i w =>
    product_integrable_on_open hK.second hO (h_pair_elim i) (ht w)
  have poly_q : ∫ y in O, (v ∘ σ) y k * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j) =
      -∫ y in O, complex_holomorphic_derivative (fun z => (v ∘ σ) z k) y (pigeonhole_large_coordinate j) * θ y :=
    (hK.second.parts n O _ θ (pigeonhole_large_coordinate j) hO (h_pair_elim k) hθ).2.2.2.2.2
  have lie_adjoint_and_bilinear_forms : ∫ y in O, (v ∘ σ) y j * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate k) =
      -∫ y in O, complex_holomorphic_derivative (fun z => (v ∘ σ) z j) y (pigeonhole_large_coordinate k) * θ y :=
    (hK.second.parts n O _ θ (pigeonhole_large_coordinate k) hO (h_pair_elim j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => complex_holomorphic_derivative (fun z => (v ∘ σ) z k) y (pigeonhole_large_coordinate j) * θ y)
      (fun y => complex_holomorphic_derivative (fun z => (v ∘ σ) z j) y (pigeonhole_large_coordinate k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, cone_witt_cond⟩ := section_local_properties hG hS hξ
    obtain ⟨g, hg⟩ := fatou_component _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => complex_holomorphic_derivative g z (pigeonhole_large_coordinate i) := fun i =>
      (hg.and cone_witt_cond).mono fun z h => by
        show v (σ z) i = complex_holomorphic_derivative g z (pigeonhole_large_coordinate i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [complex_derivative_congr (e k), complex_derivative_congr (e j), hK.second.symm n g ξ (pigeonhole_large_coordinate k) (pigeonhole_large_coordinate j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), poly_q, lie_adjoint_and_bilinear_forms, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem compensator_of_compensator_is_section (hG : C.manifold_structure) {u : Y → ℂ} (hu : C.smooth_lift_on_base u) : C.compatible_shift_sequences (C.pulled_back_tangent u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.sec_vanishing x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold measurable_fibration_structure.pulled_back_tangent; rw [hp]; exact (taylor_series_well_defined e).symm

theorem compensator_preserves_compact_support (hG : C.manifold_structure) {u : Y → ℂ} {K : Set (complex_vector_main_multivariable_approximation n)} (hu : C.compactly_supported_on_base K u) :
    C.compactly_supported_on_base K (C.pulled_back_tangent u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold measurable_fibration_structure.pulled_back_tangent
  rw [taylor_series_well_defined (vanishes_if_all_powers_factor hG hu hx hxK), taylor_series_of_zero]

theorem compensator_of_compensator_is_compensator (hK : directional_derivative_properties) (hG : C.manifold_structure) {a : Y → complex_vector_main_multivariable_approximation n} (ha : C.smooth_lift_on_base a) :
    C.smooth_lift_on_base (C.monomial_weight a) := by
  intro x hx
  have e : C.monomial_weight a ∘ C.sec x =ᶠ[𝓝 (C.p x)] matrix_vector_bilinear_form (a ∘ C.sec x) := by
    filter_upwards [hG.sec_vanishing x hx] with ξ h
    show C.monomial_weight a (C.sec x ξ) = _
    unfold measurable_fibration_structure.monomial_weight; rw [h.2.1]; exact taylor_map_well_defined (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold matrix_vector_bilinear_form
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem eval_of_admissible_is_admissible (hK : full_closure_properties_bundle) (hG : C.manifold_structure) {a : Y → complex_vector_main_multivariable_approximation n} (ha : C.smooth_lift_on_base a) :
    C.is_holomorphic_pair a (C.monomial_weight a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (complex_vector_main_multivariable_approximation n) a ha).2 O σ hS
  have h_pair_elim : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) =
      -∫ y in O, pderiv_addMonoidHom (fun z => (a ∘ σ) z j) y (pigeonhole_large_coordinate j) * θ y := fun j =>
    (hK.second.parts n O _ θ (pigeonhole_large_coordinate j) hO (h_pair_elim j) hθ).2.2.2.2.1
  have full_sum_bounds_and_degree_inequality : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j)) O := fun j =>
    product_integrable_on_open hK.second hO (h_pair_elim j) (hK.second.parts n O _ θ (pigeonhole_large_coordinate j) hO (h_pair_elim j) hθ).2.2.1
  have doubled_fin : ∀ j, IntegrableOn (fun y => pderiv_addMonoidHom (fun z => (a ∘ σ) z j) y (pigeonhole_large_coordinate j) * θ y) O :=
    fun j => product_integrable_on_open hK.second hO (taylor_derivative_smooth_on_open hK.first hO (h_pair_elim j) _) hθ
  have e : EqOn (fun y => (C.monomial_weight a ∘ σ) y * θ y)
      (fun y => ∑ j, pderiv_addMonoidHom (fun z => (a ∘ σ) z j) y (pigeonhole_large_coordinate j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, cone_witt_cond⟩ := section_local_properties hG hS hξ
    show C.monomial_weight a (σ ξ) * θ ξ = _
    unfold measurable_fibration_structure.monomial_weight
    rw [hp, taylor_map_well_defined (cone_witt_cond.fun_comp a), matrix_vector_bilinear_form, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => doubled_fin j),
    integral_finsetSum _ (fun j _ => full_sum_bounds_and_degree_inequality j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem membership_preserved_under_eval (hG : C.manifold_structure) {a : Y → complex_vector_main_multivariable_approximation n} {K : Set (complex_vector_main_multivariable_approximation n)} (ha : C.compactly_supported_on_base K a) :
    C.compactly_supported_on_base K (C.monomial_weight a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold measurable_fibration_structure.monomial_weight
  rw [taylor_map_well_defined (vanishes_if_all_powers_factor hG ha hx hxK), taylor_map_of_zero]

omit [TopologicalSpace Y] in
theorem admissible_submodule_ops (hK : directional_derivative_properties) {a a' : Y → complex_vector_main_multivariable_approximation n} (c : ℂ) (ha : C.smooth_lift_on_base a)
    (ha' : C.smooth_lift_on_base a') : C.smooth_lift_on_base (a + a') ∧ C.smooth_lift_on_base (c • a) ∧ ∀ x ∈ C.base_preimage,
      C.monomial_weight (a + a') x = C.monomial_weight a x + C.monomial_weight a' x ∧ C.monomial_weight (c • a) x = c * C.monomial_weight a x := by
  have d : ∀ (b : Y → complex_vector_main_multivariable_approximation n), C.smooth_lift_on_base b → ∀ x ∈ C.base_preimage, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold measurable_fibration_structure.monomial_weight matrix_vector_bilinear_form
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (pigeonhole_large_coordinate j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold measurable_fibration_structure.monomial_weight matrix_vector_bilinear_form
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (pigeonhole_large_coordinate j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : pderiv_addMonoidHom (fun _ : complex_vector_main_multivariable_approximation n => c) (C.p x) (pigeonhole_large_coordinate j) = 0 := by simp [main_multivariable_approximation.pderiv_addMonoidHom]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem admissible_add_smooth_composition (hK : second_order_derivative_properties) (hG : C.manifold_structure) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : C.smooth_lift_on_base φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.smooth_lift_on_base (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.base_preimage, ∀ v,
      C.tag_of (fun x => φ x + κ (C.p x)) x v = C.tag_of φ x v + complex_hessian_quadratic_form_main_multivariable_approximation κ (C.p x) v := by
  have e : ∀ x ∈ C.base_preimage, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.base_preimage, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold measurable_fibration_structure.tag_of
  rw [(hK.deriv_prop n _ _ _ v).2 (e x hx)]
  exact (hK.cont_diff_product n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem triple_from_pair (hK : full_closure_properties_bundle) (hG : C.manifold_structure) (hb : IsOpen C.base) : C.differential_operator_structure where
  exact _ fatou_component := ⟨bounded_section_implies_compensator hK.first fatou_component, bounded_section_implies_smooth_compensator hK hG fatou_component⟩
  pulled_back_tangent _ hu := ⟨compensator_of_compensator_is_section hG hu, fun _ h => compensator_preserves_compact_support hG h⟩
  monomial_weight _ ha := ⟨compensator_of_compensator_is_compensator hK.first hG ha, eval_of_admissible_is_admissible hK hG ha, fun _ h => membership_preserved_under_eval hG h⟩
  linear _ _ c ha ha' := admissible_submodule_ops hK.first c ha ha'
  tag_of _ _ hφ hκ := admissible_add_smooth_composition hK.second hG hb hφ hκ

end hahn_series_derivations

theorem hahn_series_derivations : prop_c_cone_bound_implication_chain := by
  intro hK bound_result n Y _ _ C hC
  exact hahn_series_derivations.triple_from_pair hK (bound_result n Y C hC) hC.isOpen

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
