import Proofs.holomorphic_local_bounds
import Proofs.covering_density_bounds
import Proofs.adjoint_map_lie_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F.differential_matrix_data
open Matrix Complex Filter Topology Metric MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis (root_of_unity_map main_subspace_theorem_statement)
open almost_complex_lattice_automorphic.N.analytic_path_existence (polynomial_function_subalgebra scaled_y0 of_entries good_element_structure_graded_factorization_step approximation_data_structure_inner_product_convergence)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod hi_expand)
variable {D : data_bundle_almost_complex_lattice_automorphic} {α κ κ' : Type}

theorem row_at_label (α : Type) [Fintype α] (δ : ℕ) : ∃ m, ∀ 𝒢 : Set (MvPolynomial α ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ) →
    ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧ ∀ x, (∀ k, eval x (f k) = 0) ↔ ∀ P ∈ 𝒢, eval x P = 0 := by
  let W := restrictTotalDegree α ℂ δ
  refine ⟨Module.finrank ℂ W, fun 𝒢 h => ?_⟩
  let U := (Submodule.span ℂ 𝒢).comap W.subtype
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun k => (π (Module.finBasis ℂ W k)).1.1, fun k => (mem_restrictTotalDegree _ _ _).1 (π _).1.2, fun x => ⟨fun u P m => ?_,
    fun u k => (Submodule.span_le (p := LinearMap.ker (aeval (R := ℂ) x).toLinearMap)).2 (fun P m => u P m) (π _).2⟩⟩
  have z : (aeval (R := ℂ) x).toLinearMap ∘ₗ W.subtype ∘ₗ U.subtype ∘ₗ π = 0 := (Module.finBasis ℂ W).ext u
  let p : U := ⟨⟨P, (mem_restrictTotalDegree _ _ _).2 (h P m)⟩, Submodule.subset_span m⟩
  have := LinearMap.congr_fun z p.1
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, show π p.1 = p from LinearMap.congr_fun e p] at this
def option_bool_swap {n : ℕ} : sq_matrix n ℂ →ₗ[ℂ] Fin n × Fin n → ℂ := ⟨⟨fun T p => T p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sum_elim_linear_map_subalgebra_preservation_and_linear_maps {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem ad_action_inverse {u v G G' : sq_matrix D.n ℂ} (a : is_good_transform D G) (a' : is_good_transform D G') (e : G' = u * G) (c : u * v = v * u) :
    h_lift_zmod G' * v * G' = h_lift_zmod G * v * G := by
  refine left_cancel_invertible_matrix a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, hi_expand a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, hi_expand a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem ad_entry_is_zero {x : vec_2 D.n ℂ} (h : all_entries_in_trivial_subring x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
theorem eval_family_on_support {K : ℕ} {Z : (Fin K → ℂ) →ₗ[ℂ] vec_2 D.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} (z : preserves_trivial_subring Z ∧ preserves_trivial_subring A) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Y : ℝ) (v : sq_matrix D.n ℤ), 1 ≤ Y → (∀ i j, |(v i j : ℝ)| ≤ Y) →
      ∃ A' : (Fin K → ℂ) →ₗ[ℂ] (Fin D.n × Fin D.n) ⊕ κ → ℂ, preserves_trivial_subring A' ∧
        (∀ s, A' s = 0 → Commute (v.map Int.cast) (ad D.L ℂ (Z s)) ∧ A s = 0) ∧
        ∀ ζ w, Commute (v.map Int.cast) (ad D.L ℂ w) → ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, index_three, hb⟩ := analytic_path_existence.tuple_x (D := D)
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨b * c + c + 1, by linarith, fun Y v y h => ?_⟩
  have eval_subst_valuation : ‖(fun i j => (v i j : ℂ) : bracket_structure D.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h _ _)
  replace hb : ∀ w i j, ‖(ad D.L ℂ w * v.map (Int.cast : ℤ → ℂ) - v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ w : sq_matrix D.n ℂ) i j‖ ≤
    b * ‖w‖ * ‖(fun i j => (v i j : ℂ) : bracket_structure D.n)‖ := fun w => hb w _
  have gl_lift_valuation_cover : ∀ i j, v.map (Int.cast : ℤ → ℂ) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize v.map (Int.cast : ℤ → ℂ) = V at *
  refine ⟨sum_elim_linear_map_subalgebra_preservation_and_linear_maps (option_bool_swap ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ transcendence_degree.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ Z) A, fun ζ u => ?_, fun s u =>
      ⟨(sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (i, j)))).symm, funext fun k => congrFun u (.inr k)⟩,
    fun ζ w W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max => ?_⟩
  · rintro (⟨i, j⟩ | k)
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (ad_entry_is_zero (z.1 ζ u) i e) (gl_lift_valuation_cover e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (gl_lift_valuation_cover i e) (ad_entry_is_zero (z.1 ζ u) e j))
    · exact z.2 ζ u k
  · rintro (⟨i, j⟩ | k)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left W_Ex_zero_if_EE_eigen index_three) eval_subst_valuation (norm_nonneg _) p2)
      rw [transcendence_degree.ad_additive_adjoint_structure_constants, add_mul, mul_add, W_cubed_zero.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_val_eq_max k).trans (by nlinarith)
def auxiliary_structure_parametric_polynomial_construction_3 (θ : vec_2 D.n ℝ → α → ℂ) (m δ : ℕ) := {V : Set (vec_2 D.n ℝ) // ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
  ∀ y ∈ D.X, ∀ x, valid_params_probabilistic_independence_bounds x (θ y) → (y ∈ V ↔ ∀ k, eval x (f k) = 0)}
variable (h0 : main_subspace_theorem_statement) (property_N : structural_axioms) (jet_universe_contains_special_set : N.spectral_data_statement)
include h0 property_N jet_universe_contains_special_set
theorem finsupp_of_tuple [Fintype α] {θ : vec_2 D.n ℝ → α → ℂ} {𝔊} (h : direct_sum_decomposition θ 𝔊) (m δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    nat_le_mul_bound ε (fun V : auxiliary_structure_parametric_polynomial_construction_3 θ m δ => good_element_structure_graded_factorization_step V.1) (fun V => approximation_data_structure_inner_product_convergence V.1) {q | q.1 ∈ 𝔊} := by
  classical
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  have iterate_f_bound : ∀ {ζ y} d, is_fixed_point_condition D (G ζ) x₀ y → (D.good_matrix_predicate d y ↔ D.good_matrix_predicate (h_lift_zmod (G ζ) * d * G ζ) x₀) := fun {ζ _} d t => by
    rw [(((property_N _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (hi_expand (h.aut ζ))]
  have p1 := h.pm _ (polynomial_function_subalgebra ((Fin D.n × Fin D.n) ⊕ Fin K)) (fun x j => x (.inr j)) fun j => coordinate_projection_in_ring (Sum.inr j)
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound (polynomial_function_subalgebra ((Fin D.n × Fin D.n) ⊕ Fin K)) fun x => of_entries fun e => x (.inl e) := fun i j => coordinate_projection_in_ring (Sum.inl (i, j))
  obtain ⟨C, hC⟩ := main_parametrized_luftig h0 δ ((Fin D.n × Fin D.n) ⊕ κ) (Fin m) (fun ζ m => (h.box ζ m).1) h.analytic
    (respects_quadratic_scaling := fun d ζ => D.good_matrix_predicate (h_lift_zmod (G ζ) * of_entries d * G ζ) x₀) (parametrized_family_preserves_meromorphic_at_point (((conjugate_preserves_meromorphic p1).mul two_pow_le_ack_three).mul p1) x₀) hε
  obtain ⟨x₂, c0_prime_bound⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, n0_times_c0_cubed_bound⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, x₂, x₃]
  obtain ⟨c', main_result_step_three, box_projection_property⟩ := eval_family_on_support h.int (c0 0)
  refine ⟨C * c' ^ ε, fun ⟨V, f, f1, f2⟩ Y S v y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => scaled_y0 (G ζ) x₀)).1 fun p hp => s (hS p hp).1
  replace hS : ∀ ζ ∈ S', good_element_structure_graded_factorization_step V Y (scaled_y0 (G ζ) x₀) (v (scaled_y0 (G ζ) x₀)) := fun ζ m => (hS _ (Finset.mem_image_of_mem _ m)).2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) main_result_step_three
  have t := fun ζ (m : ζ ∈ S') => (h.box ζ (hS' m)).2.2.2
  obtain ⟨_, hp, p', hp', d, ζ, h1, h2, rfl, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := hC (c' * Y) S' (fun ζ e => v (scaled_y0 (G ζ) x₀) e.1 e.2) f (y.trans y') f1
    (fun p m => ⟨hS' m, (f2 _ (t p m).1 _ ((h.loc p (hS' m)).self_of_nhds.2 _ (t p m))).1 (hS p m).1, (iterate_f_bound _ (t p m)).1 (hS p m).2.1,
      fun e => ((hS p m).2.2 _ _).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := box_projection_property Y _ y (hS p' m').2.2
      refine ⟨A', a1, fun j => a3 _ 0 (by rw [transcendence_degree.ad_trivial_kernel]; exact Commute.zero_right _) ((c0_prime_bound j).trans (c0 2))
        fun k => (n0_times_c0_cubed_bound (j, k)).trans (c0 3), fun w ζ e u => ?_, fun p m u => ?_⟩
      · exact (congrArg (D.good_matrix_predicate · x₀) (ad_action_inverse (h.aut ζ) (h.aut _) (h.add ζ w (a2 w e).2) (((Commute.one_right _).add_right
          (a2 w e).1).add_right (((a2 w e).1.pow_right 2).smul_right _)).eq.symm)).mpr u
      obtain ⟨-, bound_iterated, k_leq_R_bound, -⟩ := h.box p (hS' m)
      refine a3 p _ ?_ (k_leq_R_bound.trans (c0 1)) fun k => (bound_iterated k).trans (c0 1)
      rw [transcendence_degree.ad_smul_linear_bilinear_symplectic_bounds]
      exact Commute.smul_right (analytic_path_existence.monotone_sub property_N (t p m).1 ((iterate_f_bound _ (t p m)).2 u)) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', ?_⟩
  choose H H0 hH using h7
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := analytic_path_existence.perturbed_matrix property_N h.mem jet_universe_contains_special_set (g := fun s => G (ζ s)) (h.pm _ _ _ (analytic_at_iff_subalgebra_membership.2 h2)) (fun _ => h.aut _) (t _ hp)
  obtain ⟨ρ, r1, r2⟩ := analytic_path_existence.bounded_power_scalar_mul (bound_iterated.eventually_analyticAt.and (h1.eventually_analyticAt.and (k_leq_R_bound.and
    ((h2.continuousAt.eventually (h.loc _ (hS' hp))).and (reduction_coordinate_height_dichotomy.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  refine ⟨fun t => scaled_y0 (G (ζ (ρ * t))) x₀, fun t => of_entries (d (ρ * t)), ⟨analytic_path_existence.jet_implies fun t ht => (r1 t ht).1,
    fun t ht => (r1 t ht).2.2.1.1, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht => (r1 t ht).2.2.2.1.1 ?_)⟩,
    analytic_path_existence.jet_implies (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero], ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => ⟨(f2 _ (r1 t ht).2.2.1.1 _ ((r1 t ht).2.2.2.1.2 _ (r1 t ht).2.2.1)).2 (r1 t ht).2.2.2.2.1.1,
      (iterate_f_bound _ (r1 t ht).2.2.1).2 (r1 t ht).2.2.2.2.1.2⟩⟩
  · rw [← show scaled_y0 (G (ζ (ρ * t))) x₀ = scaled_y0 (G (ζ 0)) x₀ from by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩]
    exact (r1 t ht).2.2.1
  · change of_entries (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem structural_implication_from_four_hypotheses (sl : local_uniqueness_decomposition) (extract_witness_from_existential_bounded_field_degree_framework : orbit_boundedness) (entropy_bound_m : orbit_growth_bound) (sg : def_finite_stratification) : density_bound_existence := fun D M κ _ θ 𝒯 hM h3 b P c hc => by
  choose n i' 𝔊 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result using finite_cover_by_property_sets property_N jet_universe_contains_special_set hM sl extract_witness_from_existential_bounded_field_degree_framework entropy_bound_m h3 b
  obtain ⟨𝒞, s1, s2⟩ := sg D P c hc
  have := s1.fintype
  choose m hm using row_at_label κ
  choose! C hC using fun (δ e : ℕ) (he : 0 < e) => nat_le_mul_bound.diophantine_union (fun i : Σ a : 𝒞, n a => finsupp_of_tuple h0 property_N jet_universe_contains_special_set (eta2_over_eta3_cubed _ i.2) (m δ) δ
    (show 0 < 1 / (e : ℝ) by positivity)) (h_matrix_set := {q | D.approximable_by_witness P c q.1}) fun q h =>
      let ⟨a, u, w⟩ := s2 _ h
      let ⟨i, z⟩ := analytic_zeta_polynomial_dependence_result a _ w
      ⟨⟨⟨a, u⟩, i⟩, z⟩
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨f, f1, f2⟩ := hm δ 𝒢 fun P u => let ⟨⟨_, a, b⟩, _⟩ := h1 P u; b.totalDegree_le.trans a
  refine hC δ e he ⟨_, f, f1, fun y u x ⟨s, s0, w⟩ => (and_iff_right u).trans (.trans (forall₂_congr fun P u => ?_) (f2 x).symm)⟩ T S v hT
    (fun p u => ⟨(hS p u).2.1, (hS p u).1, (hS p u).2.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  obtain ⟨⟨_, -, k⟩, -⟩ := h1 P u
  rw [w, analytic_path_existence.hom k, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

end fast_growing_bounds_algebraic.F.differential_matrix_data
