import Proofs.smooth_formal_completion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : graded_structure n l} {μ : Fin l → ℤ}

def unit_transfer_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ algebraic_group_decomposition.G e.H Λ (⊤ : Subring A), is_good_transform e.H.L g
theorem tau_scales_unit_v (rel : algebraic_group_decomposition.definable_lattice_transfer) : unit_transfer_property := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((hasDerivAt_product_scaled.coprime_iff_not_dvd.2 fun d => l.not_ge (hasDerivAt_product_scaled.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem mu_property_under_p_condition : uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], p_adic_complete_regular p A → filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights e.H e.μ A := fun _ _ g _ =>
  (lift_preserves_property_probabilistic_independence_bounds g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ hasDerivAt_product_scaled l (dot_product_bounded_by_one e.toapprox_condition_A)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
theorem relation_B_unique (el : formal_etale_algebraic_uniqueness) (q : p.Prime) (h : p_adic_complete_regular p S) {η : R →+* S} (etale_and_subring : induces_etale_map_mod_p p η) {I : Ideal B} (c : IsAdicComplete I B) (k : (p : B) ∈ I)
    {y y' : S →+* B} (u : ∀ s, y s - y' s ∈ I) (v : y.comp η = y'.comp η) : y = y' :=
  (el p R S B η q h etale_and_subring I c k _ ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (u s), v⟩ ⟨rfl, rfl⟩
theorem invertibility_power_p (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (u : ∀ Λ, ∀ g ∈ algebraic_group_decomposition.G H Λ (⊤ : Subring W), is_good_transform H.L g) {σ : W →+* W} {x} (h : x ∈ lattice_relation_data p H μ σ N) :
    ∃ x', x * x' = (p : W) ^ (4 * N) • 1 := by
  obtain ⟨ν, g, a, b, rfl⟩ := h
  refine ⟨g⁻¹ * diagonal_twist p H (-μ) N (-ν) W, ?_⟩
  rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (is_unit_det_of_is_unit (u _ _ a.1).1), diagonal_twist, diagonal_twist, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have a := abs_le.1 (w i)
  have b := abs_le.1 (b i)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, Pi.smul_apply, mul_one, ← pow_add]
  obtain h | h | h : H.wt i ⬝ᵥ μ = -1 ∨ H.wt i ⬝ᵥ μ = 0 ∨ H.wt i ⬝ᵥ μ = 1 := by omega
  all_goals rw [h]; congr 1; omega
theorem unit_reflection_under_ring_map (h : p_adic_complete_regular p A) (k : (project_onto_lie_g p A).IsMaximal) (k' : project_onto_lie_g p B ≠ ⊤) (f : A →+* B) {g : sq_matrix n A} (u : IsUnit (g.map f)) : IsUnit g :=
  (isUnit_iff_isUnit_det g).2 (is_unit_of_not_dvd_maximal h k fun d => k' (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 (f.map_det g ▸ map_dvd_2 f d)) (is_unit_det_of_is_unit u)))
theorem unit_factorization_compatibility_pade_approximation_main (w : growth_condition_siegel_parabolic_covering p W) (h : p_adic_complete_regular p T) (k : project_onto_lie_g p T ≠ ⊤) (j : W →+* A) (z : A →+* T) {x x' y : sq_matrix n W} {a b ε : sq_matrix n A} {g : sq_matrix n T}
    (i : x * x' = (p : W) ^ N • 1) (twisted_action_on_triple : IsUnit a) (ub : IsUnit b) (witt_vec_eq_test : IsUnit ε) (case_split_complex_function : IsUnit g)
    (e : (b * y.map j * ε).map z = g * (a * x.map j * ε).map z) :
    ∃ c, IsUnit c ∧ b * y.map j * ε = c * (a * x.map j * ε) ∧ c.map z = g := by
  have s := p_regular_of_maximal w.2.2.1 k (z.comp j)
  have va : IsUnit (a.map z) := twisted_action_on_triple.map z.mapMatrix
  have vb : IsUnit (b.map z) := ub.map z.mapMatrix
  simp only [Matrix.map_mul, ← mul_assoc] at e
  replace e : y.map (z.comp j) = (b.map z)⁻¹ * g * a.map z * x.map (z.comp j) := vb.mul_left_cancel
    (((witt_vec_eq_test.map z.mapMatrix).mul_right_cancel e).trans (by
      simp only [mul_assoc]; exact (mul_nonsing_inv_cancel_left _ _ (is_unit_det_of_is_unit vb)).symm))
  have e' : (y * x').map (z.comp j) = (p : T) ^ N • ((b.map z)⁻¹ * g * a.map z) := by
    rw [Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, i, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_smul_comm, mul_one, map_pow, map_natCast]
  choose c hc using fun r t => dvd_lift_of_regular s h.1 N _ ⟨_, congrFun₂ e' r t⟩
  have q : (of c).map (z.comp j) = (b.map z)⁻¹ * g * a.map z := Matrix.ext fun r t => (h.1.pow N).1 (Eq.trans (by
    simp [hc]) (congrFun₂ e' r t))
  obtain rfl : y = of c * x := Matrix.map_injective (injective_of_p_regular s w.2.1 h.1) (e.trans (by rw [← q]; exact Matrix.map_mul.symm))
  refine ⟨b * (of c).map j * a⁻¹, (ub.mul ((unit_reflection_under_ring_map w.2.1 w.2.2.1 k _ (q ▸ ((isUnit_nonsing_inv_iff.2 vb).mul case_split_complex_function).mul va)).map
    j.mapMatrix)).mul (isUnit_nonsing_inv_iff.2 twisted_action_on_triple), ?_, ?_⟩
  · simp only [Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ (is_unit_det_of_is_unit twisted_action_on_triple)]
  · rw [Matrix.map_mul, Matrix.map_mul, inv_map_ring_hom (is_unit_det_of_is_unit twisted_action_on_triple), show ((of c).map j).map z = _ from q, mul_assoc _ g,
      mul_nonsing_inv_cancel_left _ _ (is_unit_det_of_is_unit vb), mul_nonsing_inv_cancel_right _ _ (is_unit_det_of_is_unit va)]
theorem map_distributivity_over_product {V : presentation_data_pade_approximation_main p W m} (ρ : V.S →+* A) (π : R →+* V.S) (g : sq_matrix n V.S) (x : sq_matrix n W) (ε : sq_matrix n R) :
    (g * x.map V.j * ε.map π).map ρ = g.map ρ * x.map (ρ.comp V.j) * ε.map (ρ.comp π) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl
theorem power_series_map_preserves_property {f : A →+* B} (s : truncation_cone_approximation p f) : truncation_cone_approximation p (MvPowerSeries.map (σ := Fin m) f) := fun a ⟨b, h⟩ => by
  have k : ∀ (A : Type) [CommRing A] (b : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) d, MvPowerSeries.coeff d ((p : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) * b) = (p : A) * MvPowerSeries.coeff d b :=
    fun A _ b d => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose c hc using fun d => s (MvPowerSeries.coeff d a) ⟨_, (congrArg (MvPowerSeries.coeff d) h).trans (k B b d)⟩
  exact ⟨c, MvPowerSeries.ext fun d => (hc d).trans (k A c d).symm⟩
theorem variable_zero_divides_constant_shift (s : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A) : (X 0 : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A) ∣ s - C (constantCoeff s) := MvPowerSeries.X_dvd_iff.2 fun d h => by
  obtain rfl : d = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem ring_hom_triple_property {j : e.W →+* O} {φ} (h : maximal_ideal_lift_condition e j φ) : compatible_lift_data p φ φ (RingHom.id O) := ⟨h.1, h.2.2.2, h.2.1, rfl, identity_is_lift⟩
def jet_uniqueness_up_to_twist : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ unit_approximation_set D p 3, ∀ κ₂ ∈ unit_approximation_set D p 3,
  ∀ x₁ x₂ Γ (g : sq_matrix e.s.N O), lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) → IsUnit g → pairing_with_nu_definition e N a a₁ κ₁ j x x₁ Γ →
    pairing_with_nu_definition e N a a₂ κ₂ j x x₂ (g * Γ) → pairing_with_nu_definition e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem teichm_ller_lift (w : loc_global_hypotheses) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (twisted_eval_hom : p_henselian_dual_basis) (quarter_min : theta_functoriality) (tau_scales_unit_v : unit_transfer_property) (embed_to_r_vector : base_change_and_descent_property) (pr : property_val_divisibility) (coordinate_growth_bound : property_lift_existence) (st : def_pade_approximation_main_4) (iterated_power_tower_bounded_height_finiteness : growth_bounds_and_global_properties) : jet_uniqueness_up_to_twist :=
  Q_from_P_via_transfer tau_scales_unit_v <| Q_from_P_via_transfer embed_to_r_vector <| Q_from_P_via_transfer pr <| Q_from_P_via_transfer coordinate_growth_bound <| Q_from_P_via_transfer st <| Q_from_P_via_transfer iterated_power_tower_bounded_height_finiteness <| Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ iterated_power_tower_bounded_height_finiteness _ st _ coordinate_growth_bound _ pr _ embed_to_r_vector _ tau_scales_unit_v M countable_mv_polynomial a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h case_split_complex_function P₁ P₂ => by
  have k := option_degree_weight w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := coordinate_growth_bound M countable_mv_polynomial a m O j φ x G (4 * N + 1) (ring_hom_triple_property o)
    (pr M countable_mv_polynomial a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((embed_to_r_vector _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((embed_to_r_vector _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ :=
    st N M countable_mv_polynomial a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, sum_problem_instance_parameters, ⟨-, -, h₂, a2, F₂⟩, c1, c2, abs_le_one_cases⟩ :=
    st N M countable_mv_polynomial a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((embed_to_r_vector _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := prod_card_bound k quarter_min twisted_eval_hom h₁ h₂
  obtain ⟨v, s1, rfl⟩ := fin24_to_fin4_integer_table T₂ (i₂.comp w₁) w₂ sum_problem_instance_parameters.1.2 (by rw [c1, ← bound_iterated]; rfl)
  obtain ⟨n', q⟩ := invertibility_power_p (dot_product_bounded_by_one e.toapprox_condition_A) (tau_scales_unit_v _ fun _ => coprime_to_p_is_unit k.2.1.2) l₁
  replace F₁ := F₁.pull w shift_odd_indexed_linear_map twisted_eval_hom r1
  replace F₂ := F₂.pull w shift_odd_indexed_linear_map twisted_eval_hom r2
  have d1 := map_distributivity_over_product ρ₁ π₁ g₁ n₁ I.e
  have d2 := map_distributivity_over_product ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, minimum_exponential_sum_implies_zero_derivative] at d2
  obtain ⟨c, main_result_step_three, linear_bound_coefficient, main_result_final⟩ := unit_factorization_compatibility_pade_approximation_main k sum_problem_instance_parameters.1 sum_problem_instance_parameters.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (case_split_complex_function.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (abs_le_one_cases.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) card_le_two_pow_T).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (linear_bound_coefficient.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, minimum_exponential_sum_implies_zero_derivative] at F₂
  have := ((embed_to_r_vector _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (iterated_power_tower_bounded_height_finiteness M countable_mv_polynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c main_result_step_three F₁ F₂)).1 T₂ v
  rw [main_result_final, ← r2.pair_element, ← h₂.pair_element, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, k_leq_R_bound, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((embed_to_r_vector _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((ring_hom_triple_property o).theta_image_set ((u.comp u₁).comp sum_problem_instance_parameters)) sum_problem_instance_parameters.1.1 this

def power_series_convergence_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ unit_approximation_set D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → lift_compatibility_condition e a φ' x G → lift_compatibility_condition e a' φ' x' G' → IsUnit (restricted_submatrix_determinant e.H e.μ G) →
    commutes_with_all_tovs φ' G G' Γ → strict_weight_vanishing e.H e.μ Γ → pairing_with_nu_definition e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → pairing_with_nu_definition e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem power_series_convergence_condition_holds (w : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (twisted_eval_hom : p_henselian_dual_basis) (sr : power_series_ring_properties) (modified_derivative_sequence : p_adic_solution_uniqueness) (lift_commute_and_matrix_identity : idempotent_existence_proposition) (matrix_map_K_to_C : lift_uniqueness_condition) (tau_scales_unit_v : unit_transfer_property) (embed_to_r_vector : base_change_and_descent_property) (pr : property_val_divisibility) (coordinate_growth_bound : property_lift_existence) (st : def_pade_approximation_main_4)
    (theta_specialization : adic_lifting_and_extension_condition) : power_series_convergence_condition := Q_from_P_via_transfer (toE (toP modified_derivative_sequence)) <| Q_from_P_via_transfer (toE (toP lift_commute_and_matrix_identity)) <| Q_from_P_via_transfer matrix_map_K_to_C <| Q_from_P_via_transfer tau_scales_unit_v <| Q_from_P_via_transfer embed_to_r_vector <| Q_from_P_via_transfer pr <| Q_from_P_via_transfer coordinate_growth_bound <| Q_from_P_via_transfer st <| Q_from_P_via_transfer theta_specialization <|
  Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ theta_specialization _ st _ coordinate_growth_bound _ pr _ embed_to_r_vector _ tau_scales_unit_v _ matrix_map_K_to_C _ lift_commute_and_matrix_identity _ modified_derivative_sequence M countable_mv_polynomial a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨lift_ring_hom_3, la, f1⟩
    ⟨abc_conjunction, lb, f2⟩ h cm proper_subgroup_existence P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, hasDerivAt_product_scaled.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, h_iso_2, i₀, z, l, nb, u₀, e1, e2⟩ := coordinate_growth_bound M countable_mv_polynomial a m O j φ _ _ (4 * N + 1) (ring_hom_triple_property o)
    (pr M countable_mv_polynomial a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨lift_ring_hom_3, la, hasse_deriv_transport_ring_hom f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (map_commutes_with_special_element _).symm)
  have Q := ((embed_to_r_vector _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := st N M countable_mv_polynomial a m J φ₀ I l nb a' m' κ k T₀ h_iso_2 z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, nat_poly_bound_growth_bound_predicates, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ hasDerivAt_product_scaled u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have sum_bounded_by_next_growth : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have opaque_implication_3 : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ hasDerivAt_product_scaled o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ hasDerivAt_product_scaled.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (nat_poly_bound_growth_bound_predicates.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (nat_poly_bound_growth_bound_predicates.2.2.1 0))⟩)
  have pm : (p : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 T) ∈ Ideal.span (insert (p : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun bound_iterated _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (sum_bounded_by_next_growth _).symm)]
    exact Ideal.mem_of_dvd _ (variable_zero_divides_constant_shift _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ hasDerivAt_product_scaled V.pad V.etale_and_subring _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have cancellation_mod_three : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have existence_bound_nat_param : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have iterated_ack_right_bound : s.comp (π.comp I.x) = τ.comp x := relation_B_unique el hasDerivAt_product_scaled ⟨a.list_to_fin_function, a.exists_compl_x⟩ (top_A a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 T) ▸ sub_mem (s1 _) (x0 r))
    (eval_hom_compat fun r => (congrArg s (F.nb.1.1 r)).trans (existence_bound_nat_param r))
  have e6_weight_finset : constantCoeff.comp s = v := relation_B_unique el hasDerivAt_product_scaled V.pad V.etale_and_subring u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (project_onto_lie_g p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun cancellation_mod_three c)) fun r => by
      simpa [existence_bound_nat_param, sum_bounded_by_next_growth] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun bound_iterated _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := invertibility_power_p (dot_product_bounded_by_one e.toapprox_condition_A) (tau_scales_unit_v _ fun _ => coprime_to_p_is_unit (option_degree_weight w e.toLoc).2.1.2) ln
  obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi, -⟩ := theta_specialization M countable_mv_polynomial a m a' m' N κ V _ _ _ F
  have ok := (((matrix_map_K_to_C _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := lift_commute_and_matrix_identity _ _ _ ok T rfl (Fin 1) _ _ (e.prod_pow_units a lift_ring_hom_3) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (is_unit_det_of_is_unit a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨quotient_ker_map_first proper_subgroup_existence τ, modified_derivative_sequence _ _ _ ((matrix_map_K_to_C _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok nat_poly_bound_growth_bound_predicates (hasse_deriv_transport_ring_hom f1 opaque_implication_3) (hasse_deriv_transport_ring_hom f2 opaque_implication_3) (relation_map_ring_homomorphism cm opaque_implication_3)⟩
      ⟨quotient_ker_map_first bracket_mul_vec_commute_phi s, fun d _ => iterated_ack_right_bound ▸ relation_preserved_under_ring_hom_comp w twisted_eval_hom F.fl pa s lift_ring_hom_3 abc_conjunction d⟩)
    ((congrArg (RingHom.comp · y) e6_weight_finset).trans (k_leq_R_bound.trans (RingHom.ext fun r => (sum_bounded_by_next_growth _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) e6_weight_finset).trans (card_le_two_pow_T.trans (Matrix.ext fun r t => (sum_bounded_by_next_growth _).symm)))
  have := ((embed_to_r_vector _ N a m a' m' κ _ _ _ _ _).2 l_fixes_vector_c).1 _ s
  rw [cancellation_mod_three, iterated_ack_right_bound, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.pair_element, bound_iterated, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((embed_to_r_vector _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using map_dvd_2 ϑ.symm.toRingHom (power_series_map_preserves_property ((ring_hom_triple_property o).theta_image_set u') _ d)) pa.1 this

end almost_complex_lattice_automorphic.pade_approximation_main
