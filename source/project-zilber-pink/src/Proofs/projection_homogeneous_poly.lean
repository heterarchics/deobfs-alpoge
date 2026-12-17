import Proofs.integral_extn_automorphism
import Proofs.integral_closure_localization
import Proofs.valuation_linear_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex MvPolynomial almost_complex_lattice_automorphic.cell_lifting_data.T
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is parabolic_automorphism_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {j M w p : ℕ} {f : T.R} {a : W.F} {x : T.X} {y : vec_2 D.n ℝ} {B : Subgroup T.G} {v : transcendental_witness p}

theorem pr_maps_to_D_X (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem pr_scalar_invariance (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 x _).2 ⟨c, rfl⟩).symm
theorem sec_pr_decomposition (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (x : T.X) : ∃ c : ℂˣ, x = c • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (pr_maps_to_D_X o x)).1
theorem normalize_unit_evaluation (x : T.X) : measurable_bounded_measurable_bounded_integrability.scaled_y0 (D' := D) o 1 x = o.pr x := hom_identity_action _
theorem z_k_power_is_in_T (k : m.κ) (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j (m.z k ^ j) := by simpa using trace_power_mul_index (m.integer_matrix_one k) j
theorem ev_smul_eq_mul_valuation_integral_closure_galois (c : ℂˣ) (x : T.X) (k : m.κ) : T.ev (c • x) (m.z k) = c * T.ev x (m.z k) := (m.integer_matrix_one k c x).trans (by rw [pow_one])
theorem good_index_implies_submatrix_isomorphism (h : has_good_index v C y) (n : C.θ 3 y i ≠ 0) (k : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ v.V) : matrix_inverse_data v C i y := by
  obtain ⟨i', a, n', b, E, c, d⟩ := h
  refine ⟨a, n, k, E, c, fun l q => ?_⟩
  rw [← div_mul_div_cancel₀ n', map_mul, d l q, one_mul]
  exact (unit_mul_mem_iff _ (k i')).2 fun r => ((normed_field_ideal_divisibility _).1 r).elim (div_ne_zero n' n) fun z => z (by rw [inv_div]; exact b i)
section
variable (L : measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 M B) (M0 : 0 < M) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) w)
include L M0 wt
theorem equivariance_characterization (fx : f ∈ T.span_implies B) (d : T.cyclic_vector_property_cartan_subalgebra_spectral (w * j) f) : ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous (T.k * j) ∧
    ∀ y ∈ D.X, T.ev (o.sec y) f = eval (C.θ M y) P := (wt.2 _ _).1 (by
  rw [mul_left_comm]
  exact (o.theta_specialization M _ _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ h e => fx a ((L a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩)
theorem homogeneous_poly_linear_combination {P : MvPolynomial _ ℂ} (h : P.IsHomogeneous T.k) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R),
    (∀ e, g e ∈ T.span_implies B) ∧ ∀ y ∈ D.X, ∀ u : ℂˣ, ∑ e, c e * T.ev (u • o.sec y) (g e) = u ^ w * eval (C.θ M y) P := by
  obtain ⟨l, c, g, a, b⟩ := (o.theta_specialization M w _ M0).1 (mul_comm w _ ▸ (wt.2 _ fun y => eval (C.θ M y) P).2 ⟨P, h, fun _ _ => rfl⟩)
  refine ⟨l, c, g, fun e r k => ?_, fun y k u => ?_⟩
  · obtain ⟨γ, q, z⟩ := (L r).1 k
    exact (a e).2 r γ q (by simpa using z)
  · rw [b y k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (congrArg _ ((a e).1 u _)).trans (mul_left_comm _ _ _)
end
theorem phi_compatibility (ψ : W.F ≃+* T.F) {k : m.κ} (n : m.z k ≠ 0) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : ∃ a, T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f := by
  obtain ⟨b, e⟩ := (T.range_characterization_of_embedding _).2 ⟨j, f, _, d, z_k_power_is_in_T k j, rfl⟩
  exact ⟨ψ.symm b, by rw [ψ.apply_symm_apply, e, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 n))]⟩
theorem product_inverse_in_S {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N) (j : Fin W.n) : ∃ E ∈ C.𝒯 3,
    ∏ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (∏ l ∈ insert (W.i j) E, W.f (W.i j) l)⁻¹ ∈ W.S j := by
  obtain ⟨E, hE, dvd_map⟩ := A.U_j_factorization j
  have proper_subgroup_existence : ∀ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (W.f (W.i j) l)⁻¹ ∈ W.S j := fun l h => by
    obtain ⟨P, z⟩ := dvd_map l (Finset.mem_insert.1 h)
    have z : W.h (W.i j) j 1 = W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P := by rw [arithmetic_data_bundle_integral_extension_automorphism.h, z, eval₂_mul, eval₂_X]; rfl
    have n := mul_ne_zero_iff.1 (z.symm.trans_ne (A.gen j).2.1)
    have := mul_mem (A.s_le_t_pow.1 le_rfl).2.2 (eval2_mv_poly_in_S A.kappa_in_S_j (A.f_in_S_j (j := j)) P)
    rw [z, mul_inv, inv_mul_cancel_right₀ n.2] at this
    exact ⟨n.1, this⟩
  exact ⟨E, hE, Finset.prod_ne_zero_iff.2 fun l h => (proper_subgroup_existence l h).1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun l h => (proper_subgroup_existence l h).2⟩
variable (t : auxiliary_data_weight_decomposition_proximity o m ε W ψ)
include t
theorem linear_combination_of_evaluations (x : T.X) : ∃ c ≠ 0, ∀ k, T.ev x (m.z k) = c * C.θ 3 (o.pr x) (ε k) := by
  obtain ⟨a, h⟩ := t.is.2.1.2
  obtain ⟨c, e⟩ := sec_pr_decomposition o x
  have u : ∀ k, T.ev x (m.z k) = c * a * C.θ 3 (o.pr x) (ε k) := fun k => by rw [mul_assoc, ← h _ (pr_maps_to_D_X o x), ← ev_smul_eq_mul_valuation_integral_closure_galois, ← e]
  obtain ⟨q, k, b⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨l, r⟩ := Finsupp.support_nonempty_iff.2 fun z : q = 0 => m.degree_eq_e.1.ne' (by rw [← m.degree_eq_e.2 q k, z, map_zero])
  exact ⟨_, left_ne_zero_of_mul (u l ▸ b l r), u⟩
theorem ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring (x : T.X) : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := by
  obtain ⟨c, n, h⟩ := linear_combination_of_evaluations t x
  simp [h, n]
theorem avg_eq_smul_inv (x : T.X) (k : m.κ) : T.ev x (m.z k) / T.ev x (m.z (ε.symm i)) = C.θ 3 (o.pr x) (ε k) / C.θ 3 (o.pr x) i := by
  obtain ⟨c, n, h⟩ := linear_combination_of_evaluations t x
  rw [h, h, mul_div_mul_left _ _ n, ε.apply_symm_apply]
theorem phi_zeta_identity (i : Fin (C.r 3)) : T.φ (ψ (W.ζ 1 i)) * T.ι T.ν = T.ι (m.z (ε.symm i)) := by simpa using t.main_bounded_result 1 i
theorem zeta_nonzero_iff_z_ne_zero : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  rw [← map_ne_zero_iff _ (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (T := T)), ← phi_zeta_identity t]
  simp [T.nu_nonzero_parabolic.1]
theorem coeff_is_integral (n : W.ζ 1 i ≠ 0) (g : T.G) (l : Fin (C.r 3)) :
    T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) * T.ι (m.z (ε.symm i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) := by
  rw [← t.main_bounded_result, ← phi_zeta_identity t, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ n]
theorem ev_injective_second {k : m.κ} (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (e : T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f) (n : T.ev x (m.z k) ≠ 0) :
    W.set_indicator_representation (o.pr x) a (T.ev x f / T.ev x (m.z k) ^ j) :=
  have b : ∀ f, f ∈ T.span_implies ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  (t.ev x a _).2 ⟨j, f, b _, _, b _, d, z_k_power_is_in_T k j, by simp [n], by rwa [map_pow], by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)]⟩
theorem deriv_coefficient_vanishing (S : Subring T.R) (z : ∀ k, m.z k ∈ S) {E} (h : E ∈ C.𝒯 3) : m.z (ε.symm i) ∈ p_adic_valuation_bound_spectral_decomposition_core S (∏ l ∈ insert i E, m.z (ε.symm l)) ∧
    ∃ c ∈ m.χ, m.monomial_two_var c ∈ p_adic_valuation_bound_spectral_decomposition_core S (∏ l ∈ insert i E, m.z (ε.symm l)) := by
  obtain ⟨n, e, h1, h2, h3⟩ := t.is.1.deriv_coefficient_vanishing
  have u : ∀ l ∈ insert i E, m.z (ε.symm l) ∈ p_adic_valuation_bound_spectral_decomposition_core S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q =>
    ⟨1, _, prod_mem fun _ _ => z _, (pow_one _).trans (Finset.mul_prod_erase _ _ q).symm⟩
  have u' : ∀ l ∈ insert i E, ∀ r, m.monomial_two_var (.single (e.symm fun _ => l) r) ∈ p_adic_valuation_bound_spectral_decomposition_core S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q r => by
    obtain ⟨N, b, c, d⟩ := mul_mem (u i (E.mem_insert_self i)) (pow_mem (u l q) (n + 1))
    rw [show m.monomial_two_var (.single _ r) = _ ^ r from Finsupp.prod_single_index (h := fun i j => m.z i ^ j) (pow_zero _)]
    refine (p_adic_valuation_bound_spectral_decomposition_core S _).pow_mem ⟨N, (∏ r, m.z (ε.symm (e (ε.symm i) r))) * b, mul_mem (prod_mem fun _ _ => z _) c, ?_⟩ r
    rw [d, ← mul_assoc]
    refine congrArg (· * b) (ev_eq_implies_f_eq_f fun x => ?_)
    obtain ⟨c, -, k⟩ := linear_combination_of_evaluations t x
    obtain ⟨c', k'⟩ := h1 x
    rw [map_mul, map_mul, k', k' (e.symm _), map_pow, map_prod]
    simp only [k, hom_identity_action, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have ad : ∀ a b, m.monomial_two_var (a + b) = m.monomial_two_var a * m.monomial_two_var b := fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _
  refine ⟨u i (E.mem_insert_self i), ∑ l ∈ E, .single (e.symm fun _ => l) 1 + .single (e.symm fun _ => i) (m.e - E.card),
    (h3 _).2 ⟨by simp [h2 E h, -Finsupp.single_tsub], E, h, fun l q => ⟨e.symm fun _ => l, ?_, 0, by simp⟩⟩, ad _ _ ▸ mul_mem (Finset.sum_induction _
      (m.monomial_two_var · ∈ p_adic_valuation_bound_spectral_decomposition_core S _) (fun a b r r' => ad a b ▸ mul_mem r r') (one_mem _) fun l q => u' l (Finset.mem_insert_of_mem q) 1)
        (u' i (E.mem_insert_self i) _)⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finset_sum_apply, ← Finset.add_sum_erase _ _ q]
  simp
theorem exists_finite_family_coprime (lv : chain_threshold_structure M) (L : measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 M B) {g} (hg : shift_le_out v C M i g) : ∃ (ι : Type) (_ : Finite ι) (u : ι → T.R),
    (∀ a, u a ∈ T.span_implies B) ∧ equiv_data_structure_approximation_exponent_transfer u (m.z (ε.symm i)) fun x => g (o.pr x) := by
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  choose r c u fx ev using fun a : Fin (C.r M) × Fin (C.r M) => homogeneous_poly_linear_combination (P := X a.2 ^ (T.k - 1) * X a.1) L lv.1 wt (by
    simpa [Nat.sub_add_cancel T.kpos] using ((isHomogeneous_X ℂ a.2).pow (T.k - 1)).mul (isHomogeneous_X ℂ a.1))
  refine ⟨Σ a, Fin (r a), inferInstance, fun a => u a.1 a.2, fun a => fx a.1 a.2, fun x₀ k => ?_⟩
  obtain ⟨d, P, Q, a, a', b, b'⟩ := hg.2 _ (pr_maps_to_D_X o x₀) ((ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t _).1 k)
  obtain ⟨l₀, z⟩ := Function.ne_iff.1 ((C.base M lv.1 lv.2).1.model.ne _ (pr_maps_to_D_X o x₀))
  obtain ⟨Λ, h⟩ : ∃ Λ : _ → MvPolynomial (Σ a, Fin (r a)) ℂ, ∀ x, ∃ e : ℂˣ, ∀ l, aeval (fun a => T.ev x (u a.1 a.2)) (Λ l) =
      e ^ w * C.θ M (o.pr x) l₀ ^ (T.k - 1) * C.θ M (o.pr x) l := ⟨fun l => ∑ e, .C (c (l, l₀) e) * X ⟨(l, l₀), e⟩, fun x =>
    (sec_pr_decomposition o x).imp fun e k l => by simpa [← k, mul_assoc] using ev (l, l₀) _ (pr_maps_to_D_X o x) e⟩
  choose e h using h
  refine ⟨aeval Λ P, aeval Λ Q, ?_, fun x k => ?_⟩ <;> simp only [comp_aeval_apply, h]
  · rw [aeval_eq_eval, eval2_U_j_scaling a']
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (e _).ne_zero) (pow_ne_zero _ z))) b
  · rw [aeval_eq_eval, eval2_U_j_scaling a, eval2_U_j_scaling a', ← b' _ (pr_maps_to_D_X o x) ((ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t _).1 k), mul_left_comm]
theorem valuation_implies (commutator_x : measurable_bounded_measurable_bounded_integrability.main_conjunction_property_power_series_valuation_galois) (h : m.triplet_structure v.V x) : has_good_index v C (o.pr x) := by
  simpa only [normalize_unit_evaluation] using (((commutator_x T D D o 1 C m ⟨1, positive_d⟩ t.is.1).2.1 x).2.2.2 p v).1 ⟨1, by rwa [one_smul]⟩
variable (commutator_x : measurable_bounded_measurable_bounded_integrability.main_conjunction_property_power_series_valuation_galois) (from_a : submodule_correspondence_property) {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
include commutator_x from_a A
theorem modular_product_norm_decay_bound (v : transcendental_witness p) : weight_decomposition_data (valuation_subring_properties.modular_product_norm_decay_bound (W := W) (N := N) (v := v)) := fun M i lv b hb => by
  by_cases n : W.ζ 1 i = 0
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩
  obtain ⟨B, L, q, -⟩ := (commutator_x T D D o 1 C m ⟨1, positive_d⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨j, f, hf, d, e⟩ := ((from_a D C s K T o m ε W ψ l H N t v.V i n b).2.2 M B lv L).1 hb
  have z : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → T.ev (o.sec y) (m.z (ε.symm i)) ≠ 0 := fun y h k => (ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t _).2 (by rwa [(o.sc y h).1])
  refine ⟨fun y => T.ev (o.sec y) f / T.ev (o.sec y) (m.z (ε.symm i)) ^ j, ⟨fun y c => ?_, fun y₀ h k => ?_⟩,
    fun y h k => by simpa only [(o.sc y h).1] using ev_injective_second t d e (z y h k)⟩
  · have := m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev ((Units.mk0 _ (z y c.1 c.2.1))⁻¹ • o.sec y) : T.R →+* ℂ) v.V (m.ev_preserves_valuation_on_integral_closure fun k => by
      rw [ev_smul_eq_mul_valuation_integral_closure_galois, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_inv_mul, avg_eq_smul_inv t, (o.sc y c.1).1]; exact c.2.2.1 _) (m.mem_B_iff_mem_Galois_and_integral.1 hf).2
    rwa [RingHom.coe_coe, show T.ev _ f = _ * T.ev _ f from d _ _, Units.val_inv_eq_inv_val, inv_pow, ← div_eq_inv_mul] at this
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have frobenius_lift_degree_bound_result : m.z (ε.symm i) ∈ symplectic_structure B := fun g a => m.z_in_gamma_invariant _ g (q.le a)
  obtain ⟨P, a, b⟩ := equivariance_characterization (j := j) L lv.1 wt (mul_mem (pow_mem frobenius_lift_degree_bound_result (w * j)) (m.mem_B_iff_mem_Galois_and_integral.1 hf).1) (add_one_mul w j ▸ mul_reverses_order (z_k_power_is_in_T _ _) d)
  obtain ⟨Q, a', b'⟩ := equivariance_characterization (j := j) L lv.1 wt (pow_mem frobenius_lift_degree_bound_result _) (z_k_power_is_in_T _ _)
  refine ⟨_, P, Q, a, a', b' y₀ h ▸ by simp [z y₀ h k], fun y h k => ?_⟩
  have := z y h k
  rw [← b y h, ← b' y h, map_mul, map_pow, map_pow, add_one_mul, pow_add]
  field_simp
theorem extract_witness_from_exists_bounded_complexity_and_field_extension (valuation_integral_condition_unconditional : galois_analytic_division_framework.valuation_integral_condition) (h_mu_property : derivations_valuations_frobenius.hypothesis_structure_nonzero_weights m v.V p) (up : p_adic_field_data m v.V)
    (etale_and_subring : ∀ (M : ℕ) B, M.Coprime p → measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 M B → m.OpSubgroupStructure B → m.frame_structure_pade_approximation_main v.V B) :
    weight_decomposition_data (valuation_subring_properties.extract_witness_from_exists_bounded_complexity_and_field_extension (W := W) (N := N) (v := v)) := fun M j g lv distance_bound_for_approximants_probabilistic_independence_bounds hg => by
  have n := A.zeta_one_nonzero j
  obtain ⟨B, L, q, -⟩ := (commutator_x T D D o 1 C m ⟨1, positive_d⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨ι, _, u, fx, lq⟩ := exists_finite_family_coprime t lv L hg
  obtain ⟨E, hE, proper_subgroup_existence, h_fg_submodule⟩ := product_inverse_in_S A j
  obtain ⟨d₀, c, hc, d₁⟩ := deriv_coefficient_vanishing (i := W.i j) t (m.A v.V ⊤) (m.z_in_A_V_K _) hE
  have single_derivation : T.cyclic_vector_property_cartan_subalgebra_spectral (insert (W.i j) E).card (∏ l ∈ insert (W.i j) E, m.z (ε.symm l)) := fun e x => by
    simp only [map_prod, ev_smul_eq_mul_valuation_integral_closure_galois, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, r, a, b, hb, e⟩ := mem_open_map_mul valuation_integral_condition_unconditional h_mu_property q.op q.le (etale_and_subring M B distance_bound_for_approximants_probabilistic_independence_bounds L q) fx lq (fun e x => by simp [pr_scalar_invariance])
    (up _ ((zeta_nonzero_iff_z_ne_zero t).1 n)) (fun x h z => hg.1 _ (good_index_implies_submatrix_isomorphism (valuation_implies t commutator_x h)
      ((ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t _).1 fun k => by simp [k] at z) fun l => by
        rw [← ε.apply_symm_apply l, ← avg_eq_smul_inv t, div_eq_mul_inv]; exact mul_mem (h.1 _) (inv_mem' _ z.not_lt))) hc single_derivation d₀ d₁
  choose b' e' using fun l => phi_compatibility ψ ((zeta_nonzero_iff_z_ne_zero t).1 n) (hb l).2
  refine ⟨r, a, fun l => ⟨b' l * _ ^ k, mul_mem (le_sup_right (a := W.S j) (((from_a D C s K T o m ε W ψ _ H N t v.V _ n _).2.2 M B lv L).2
    ⟨_, _, (hb l).1, (hb l).2, e' l⟩)) (pow_mem (le_sup_left (a := W.S j) h_fg_submodule) k)⟩, fun y η h => ?_⟩
  obtain ⟨x, rfl⟩ := o.im.1.ge h.lift_zero_mem
  have le : W.S j ≤ W.L (o.pr x) := le_sup_left.trans h.le
  have z := (ev_nonzero_iff_theta_nonzero_zeta_theta_valuation_subring t x).2 (A.theta_nonzero_divisibility_equivariance h.lift_zero_mem le)
  have u := ev_injective_second t (a := ∏ l ∈ insert (W.i j) E, W.f (W.i j) l) single_derivation (by
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by simpa [arithmetic_data_bundle_integral_extension_automorphism.f] using coeff_is_integral t n 1 l) z
  have z' := u.spectrum_ncard proper_subgroup_existence (le h_fg_submodule)
  have h_inductive_2 := (div_ne_zero_iff.1 z').1
  refine mul_left_cancel₀ (pow_ne_zero k h_inductive_2) ((e x).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h _).is_lift_unique ((ev_injective_second t (hb l).2 (e' l) z).mul ((A.action_preserves_membership u z').pow k)), inv_div, div_pow, pow_mul]
  field_simp

end almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
