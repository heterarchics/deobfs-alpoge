import Proofs.rational_matrix_complexify
import Proofs.matrix_cast_torus_fourier
import Proofs.lie_ideal_theta_series
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.G
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series (base_scale_factor L separable_element symplectic_family_condition projective_three_points general_block_matrix ad_cubed_eq_ad operator_trace_invariance block_matrix_type cast_vec_int_to_rat construct_H_from_e map_ofReal_formula lifting_with_ring_hom three_way_index_sum_type zmod_matrix_equiv_iff congruence_iff_mod_reduction lattice_polarization_property equiv_iff_symplectic_conj theta_function_properties_trace_identities_and_valuation_bounds shift_le_out matrix_offdiag_left matrix_offdiag_right wittrig_evaluation_condition_instance)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u : ℕ → matrix_over (g + r) ℤ}

def expressible_by_small_shifted_circuit {G : ℕ} (P : ℕ → matrix_over G ℂ) (U U' : Set (matrix_over G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → matrix_over G ℚ, (∀ K, A' K ∈ U') ∧
  (shift_le_out fun K => le_pow_base_bound (A' K)) ∧ theta_function_properties_trace_identities_and_valuation_bounds fun K => P K * le_pow_base_bound A - le_pow_base_bound (A' K) * P K
theorem one_integral_extension_automorphism {G : ℕ} : le_pow_base_bound (1 : matrix_over G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem equiv_of_gen_map {G : ℕ} {u w : ℕ → matrix_over G ℤ} (galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N'))
    (hw : ∀ N, 0 < N → approx_mod_integer N (w N * u N) 1) {U U' : Set (matrix_over G ℚ)} (h : expressible_by_small_shifted_circuit (fun K => map_ofReal_formula (u K)) U U') : perm_agreeing_below u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have adjusted_weight := torus_fourier_theta_series.spanning_one (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using zmod_matrix_equiv_iff.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (torus_fourier_theta_series.inverse_integer_matrix_bounded w)).add (b.pred_mul_right adjusted_weight) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := zmod_matrix_equiv_iff.1 (galois_equivariant_pair_implies_approx_sequence N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : le_pow_base_bound (omega_is_good A) = map_ofReal_formula A := integer_matrix_cast_commutes_with_embedding A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : map_ofReal_formula (u K * A * w K - Z) = le_pow_base_bound (A' K) := by
    rw [map_sub, map_mul, map_mul, show map_ofReal_formula Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (map_q_matrix_injective ((integer_matrix_cast_commutes_with_embedding _).trans f) : omega_is_good _ = _) ▸ a K, zmod_matrix_equiv_iff.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact zmod_matrix_equiv_iff.1 (torus_fourier_theta_series.congruence_from_scalar_eq e')
theorem approx_product_shift {G : ℕ} {u : ℕ → matrix_over G ℤ} {U U' : Submodule ℚ (matrix_over G ℚ)} (h : perm_agreeing_below u U U') : expressible_by_small_shifted_circuit (fun K => map_ofReal_formula (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := torus_fourier_theta_series.rational_finite_set_common_denominator A
  have : ∀ K, ∃ B, omega_is_good B ∈ U' ∧ (0 < K → approx_mod_integer K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B bound_iterated k_leq_R_bound using this
  have q : ∀ X : matrix_over G ℤ, le_pow_base_bound ((D : ℚ)⁻¹ • omega_is_good X) = (D : ℂ)⁻¹ • map_ofReal_formula X := fun X => by
    rw [map_q_matrix_smul, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (integer_matrix_cast_commutes_with_embedding X)
  refine ⟨fun K => (D : ℚ)⁻¹ • omega_is_good (B K), fun K => U'.smul_mem _ (bound_iterated K), by simp only [q]; exact (torus_fourier_theta_series.inverse_integer_matrix_bounded B).bounded_div_instance hD,
    ((torus_fourier_theta_series.int_matrix_diff_converges k_leq_R_bound).bounded_div_instance hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, torus_fourier_theta_series.map_mul_int_to_complex, torus_fourier_theta_series.map_mul_int_to_complex, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem ofReal_transpose {G : ℕ} {P Q : ℕ → matrix_over G ℂ} {α α' β β' : matrix_over G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : theta_function_properties_trace_identities_and_valuation_bounds fun K => Q K * le_pow_base_bound α - le_pow_base_bound β * P K) {U U' V V' : Set (matrix_over G ℚ)} (h : expressible_by_small_shifted_circuit Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : expressible_by_small_shifted_circuit P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : le_pow_base_bound α' * le_pow_base_bound α = 1 := by rw [← mul_integral_extension_automorphism_4, ha, one_integral_extension_automorphism]
  have hb' : ∀ z, le_pow_base_bound β' * (le_pow_base_bound β * z) = z := fun z => by rw [← mul_assoc, ← mul_integral_extension_automorphism_4, hb, one_integral_extension_automorphism, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [mul_integral_extension_automorphism_4]; exact ((map_q_matrix_real_entries β').mul b).mul (map_q_matrix_real_entries β),
    ((map_q_matrix_real_entries β').pred_mul_right (((c.mul (map_q_matrix_real_entries α)).sub_2 (e.mul (map_q_matrix_real_entries A))).add (b.pred_mul_right e))).congr fun K _ => ?_⟩
  simp only [mul_integral_extension_automorphism_4, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem error_bound_from_relation {G : ℕ} {u u' : ℕ → matrix_over G ℤ} {α β : matrix_over G ℚ} (h : canonical_submodule_pair u u' α β) :
    theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (u' K) * le_pow_base_bound α - le_pow_base_bound β * map_ofReal_formula (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((torus_fourier_theta_series.int_matrix_diff_converges c).bounded_div_instance hD).congr fun K _ => ?_
  rw [torus_fourier_theta_series.map_mul_int_to_complex, torus_fourier_theta_series.map_mul_int_to_complex, show lifting_with_ring_hom A = (D : ℂ) • le_pow_base_bound α from (integer_matrix_cast_commutes_with_embedding A).symm.trans ((congrArg le_pow_base_bound a).trans (map_q_matrix_smul _ _)),
    show lifting_with_ring_hom B = (D : ℂ) • le_pow_base_bound β from (integer_matrix_cast_commutes_with_embedding B).symm.trans ((congrArg le_pow_base_bound b).trans (map_q_matrix_smul _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def shift_deriv (𝔥 : Lie g) : Submodule ℚ (matrix_over g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem derived_set_subset_original {𝔥 : Lie g} {a : matrix_over g ℚ} (h : a ∈ shift_deriv 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem centralizer_commutation_on_set (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {𝒯 : Set (matrix_over g ℚ)} (h : ∀ X ∈ 𝒯, cast_to_complex τ * toR X = toR X * cast_to_complex τ) :
    ∀ a ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (choice_cp_log_q_bound g).2.2.2.1 𝒯
  (p a).1 (((choice_cp_log_q_bound g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem centralizer_span_relation (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (field_descent_valuation_3 : field_descent_valuation) (main_hypotheses_implication_lie_lattice_entry_bounds : gaussian_sum_period_domain.derivation_commutator_bounds) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) {τ τ' : triplet_structure g} {u : ℕ → matrix_over g ℤ} (m : is_Galois_equivariant_pair σ τ τ' u) :
    expressible_by_small_shifted_circuit (fun K => map_ofReal_formula (u K)) (shift_deriv (matrix_quadratic_form_bounds.minimal_sub_object τ)) (shift_deriv (matrix_quadratic_form_bounds.minimal_sub_object τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := main_hypotheses_implication_lie_lattice_entry_bounds g τ m.src
  obtain ⟨coset_elem, t', c, -, -, le, -⟩ := (matrix_conjugate g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := approx_product_shift (U := 𝔩.toSubmodule) (U' := coset_elem.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, c0_prime_bound⟩ := h 𝔩 H X x
    obtain ⟨Y', one_le_y_x, y2⟩ := h 𝔩 H Y y
    have e1 := centralizer_commutation_on_set choice_cp_log_q_bound m.src (𝒯 := {X - X'}) (by simpa using c0_prime_bound) Y y _ rfl
    have e2 := centralizer_commutation_on_set choice_cp_log_q_bound m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 one_le_y_x) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((field_descent_valuation_3 g coset_elem τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (is_product_function g r ℚ)} {L₀ 𝔲 : Sub r}
theorem mk_element_membership_iff (m1 : seminorm_axioms) (t : principal_element_conditions 𝔥 B L₀) {c a v S} : submodule_of_sub c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem mk_set_decomposition (m1 : seminorm_axioms) (t : principal_element_conditions 𝔥 B L₀) {A} :
    A ∈ index_type_constructor (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ shift_deriv 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = submodule_of_sub c a v S := by
  have p : ∀ c a (v : is_product_function g r ℚ) S, submatrix_top_left_sum_type (submodule_of_sub c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : is_product_function g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      submatrix_top_left_sum_type (submodule_of_sub c a v S * submodule_of_sub c' a' v' S' - submodule_of_sub c' a' v' S' * submodule_of_sub c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = submatrix_top_left_sum_type (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨submodule_of_sub 0 a 0 0,
      (mk_element_membership_iff m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, submodule_of_sub 0 b 0 0, (mk_element_membership_iff m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [index_type_constructor, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, boolean_component_weight, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, boolean_component_weight, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(mk_element_membership_iff m1 t).2 ⟨derived_set_subset_original x, y, z⟩, (p c a v S).symm ▸ x⟩
def approx_condition_A (𝔲 : Sub r) (T : triplet_structure (g + r)) (B : Submodule ℚ (is_product_function g r ℚ)) (L₀ : Sub r) : Prop :=
  principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L₀
theorem dimension_bound_with_compatible_triple (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (m1 : seminorm_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (stabilizer_axioms : stabilizer_classification_axioms) (hT : T ∈ extended_siegel_domain g r) (s : approx_condition_A 𝔲 T B L₀) :
    combined_lie_algebra 𝔲 T ≤ mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀ ∧ 2 * product_height (mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀) T =
      2 * sd (delta_i T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((stabilizer_axioms g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((choice_cp_log_q_bound g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((transfer_integral_closure g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (mk_element_membership_iff m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((stabilizer_axioms g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((mk_element_membership_iff m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((transfer_integral_closure g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem degree_threshold_bound (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (m1 : seminorm_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (stabilizer_axioms : stabilizer_classification_axioms) (hT : T ∈ extended_siegel_domain g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : central_element g r ∈ minimal_sub_object T) : ∃ B L₀, approx_condition_A 𝔲 T B L₀ ∧ combined_lie_algebra 𝔲 T = mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀ := by
  have a := (((transfer_integral_closure g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : central_element g r ∈ combined_lie_algebra 𝔲 T := (le_sup_left : minimal_sub_object T ≤ combined_lie_algebra 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (stabilizer_axioms g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := ((stabilizer_axioms g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((choice_cp_log_q_bound g).2.2.2.2 _ bound_iterated.1).2 _ bound_iterated.2.2
  have s : approx_condition_A 𝔲 T (poly_q_is (combined_lie_algebra 𝔲 T)) (p_ne_two_jet_integral_uniqueness (combined_lie_algebra 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), k_leq_R_bound⟩
  refine ⟨_, _, s, le_antisymm (dimension_bound_with_compatible_triple choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, boolean_component_weight, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (mk_element_membership_iff m1 t).2 ⟨le hx, boolean_component_weight, hS⟩
theorem unitary_element_property (double_poly_map : symplectic_embedding_axioms) (b : is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (hc : c.IsSymm) : stabilizes_low_vectors (six_zero_instance 1 b c) :=
  (((double_poly_map g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem invertible_implies_two_sided_inv {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem pointwise_galois_descent (double_poly_map : symplectic_embedding_axioms) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) (t : ℚ) {a : matrix_over g ℚ} (ha : anti_commutes_with_J a) (v S) : six_zero_instance 1 b c * submodule_of_sub t a v S =
    submodule_of_sub t a (v - a * b + t • b) (S + make_tuple b v - (2 : ℚ)⁻¹ • make_tuple b (a * b) + (2 * t) • c) * six_zero_instance 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((double_poly_map g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem int_valuation (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (action_preserves_subspace_and_rank : axiom_equivariance) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms)
    (hT : T ∈ extended_siegel_domain g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : approx_condition_A 𝔲 T B L₀)
    (h : product_height (mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀) T ≤ product_height (combined_lie_algebra 𝔲 T) T) : combined_lie_algebra 𝔲 T = mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (stabilizer_axioms g r T hT).1
  obtain ⟨a1, a2, -⟩ := spiece_action_decomposition choice_q_H_pi_bound ad_J_is_idempotent_cubed hT (one_mem _) b hc
  rw [((choice_q_H_pi_bound g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := degree_threshold_bound choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms a1 hu w
  obtain ⟨-, -, c1, c2⟩ := galois_analytic_div g r _ (unitary_element_property double_poly_map b hc)
  obtain ⟨d1, d2⟩ := dimension_bound_with_compatible_triple choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms hT s
  have d3 := (dimension_bound_with_compatible_triple choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - make_tuple b v ∈ L₀ := fun v boolean_component_weight S hS => ((mk_element_membership_iff m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [pointwise_galois_descent double_poly_map b c 0 (by simp [anti_commutes_with_J]), mul_assoc, (invertible_implies_two_sided_inv (unitary_element_property double_poly_map b hc)).2, mul_one, e]
      exact (mk_element_membership_iff m1 s₁.1).2 ⟨zero_mem _, by simpa using boolean_component_weight, by simpa [make_tuple] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v boolean_component_weight => (f v boolean_component_weight 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [make_tuple] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((action_preserves_subspace_and_rank _ _ (unitary_element_property double_poly_map b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end theta_series_lie_algebra.G
