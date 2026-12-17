import Proofs.bilinear_form_preservation
import Proofs.big_o_matrix_congruence
import Proofs.p_adic_exp_approximation
import Proofs.dual_span_matrix_descent
import Proofs.annihilator_pairing_span

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff norm_sub_le_max norm_add_le_of_norm_le)
variable {n l p : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : sq_matrix n ℂ} {g g' W : sq_matrix n ℚ_[l]} {U : nat_le_mul_class n}
  {a b : vec_2 n ℚ_[l]} {𝔰 s1_2 etale_lifting_b : is_symplectic_form n ℂ}

theorem real_inner_product_compatibility (x : vec_2 n ℚ) : κ ∘ option_elim_nat x = unit_conjugate (int_to_rat_coe x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem ring_hom_matrix_vector_compat (A : sq_matrix n ℚ_[l]) (x : vec_2 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (ring_hom_map_matVec_mul κ A x).symm
theorem kappa_commutes_with_scalar_mult (c : ℚ_[l]) (x : vec_2 n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem kappa_additive (x y : vec_2 n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem ring_hom_adjoint_compat (x y : vec_2 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (ring_hom_matrix_vector_compat _ _).trans (congrArg (· *ᵥ _) (map_ad_map κ x))
theorem kappa_injective : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem matrix_mult_commutes_with_embedding (A : sq_matrix n ℚ) (x : vec_2 n ℚ) : (theta_linear_map A : sq_matrix n ℚ_[l]) *ᵥ option_elim_nat x = option_elim_nat (A *ᵥ x) := ring_hom_map_matVec_mul (Rat.castHom ℚ_[l]) A x
theorem ad_commutes_with_embedding_form_preservation_diophantine (x : vec_2 n ℚ) : ad L ℚ_[l] (option_elim_nat x) = theta_linear_map (ad L ℚ x) := (map_ad_map (Rat.castHom ℚ_[l]) x).symm
theorem kappa_preserves_span_membership {T : Set (vec_2 n ℚ_[l])} (S : is_symplectic_form n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((kappa_injective (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => kappa_additive (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => kappa_commutes_with_scalar_mult (κ := κ) c x ▸ S.smul_mem _ u) m
theorem kappa_maps_rational_form_into (m : a ∈ global_lift_condition l U) : κ ∘ a ∈ cons_bit U := kappa_preserves_span_membership _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (real_inner_product_compatibility x).symm⟩) m
theorem rational_form_characterization : a ∈ global_lift_condition l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.span_dual_characterization
theorem embedding_maps_into_rational_form {x : vec_2 n ℚ} (m : x ∈ U) : option_elim_nat x ∈ global_lift_condition l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem rational_form_leq {S : is_symplectic_form n ℚ_[l]} (h : ∀ x ∈ U, option_elim_nat x ∈ S) : global_lift_condition l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem invariant_matrix_preserves_rational_form {A : sq_matrix n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : theta_linear_map A ∈ lift_matrix_invariance (global_lift_condition l U) :=
  rational_form_leq (S := (global_lift_condition l U).comap (theta_linear_map A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, matrix_mult_commutes_with_embedding]; exact embedding_maps_into_rational_form (h x m)
theorem rational_form_finrank_eq : finrank ℚ_[l] (global_lift_condition l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (rational_form_leq fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ global_lift_condition l U from embedding_maps_into_rational_form (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem integer_matrix_norm_bound (A : sq_matrix n ℤ) : ‖(theta_linear_map (map_int_to_rat A) : sq_matrix n ℚ_[l])‖ ≤ 1 := (nat_le_pow_T zero_le_one).2 fun i j => by
  simpa [theta_linear_map, map_int_to_rat] using Padic.norm_int_le_one (A i j)
theorem norm_le_of_dvd_form_preservation_diophantine {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem norm_le_pow_of_pow_dvd {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using norm_le_of_dvd_form_preservation_diophantine (l := l) h
theorem integral_element_norm_le_one_form_preservation_diophantine (h : unitary_condition L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(ball_norm_equivalence zero_le_one).1 h.2.1, (ball_norm_equivalence zero_le_one).1 h.2.2⟩
theorem inverse_in_level_set (h : unitary_condition L g) : unitary_condition L g⁻¹ := unit_iff_two_sided_inverse_norm_one.2 ⟨parabolic_automorphism_structure.action_preserves_membership h.1.2 (scaled_sequence_is_cauchy h.1.1).1, (integral_element_norm_le_one_form_preservation_diophantine h).2, g, (scaled_sequence_is_cauchy h.1.1).2, (integral_element_norm_le_one_form_preservation_diophantine h).1⟩
theorem modular_set_mul_closed (h : unitary_condition L g) (h' : unitary_condition L g') : unitary_condition L (g * g') := unit_iff_two_sided_inverse_norm_one.2 ⟨parabolic_automorphism_structure.mul h.1.2 h'.1.2, (coordinate_cell (integral_element_norm_le_one_form_preservation_diophantine h).1 _).trans (integral_element_norm_le_one_form_preservation_diophantine h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (scaled_sequence_is_cauchy h'.1.1).1, one_mul, (scaled_sequence_is_cauchy h.1.1).1], (coordinate_cell (integral_element_norm_le_one_form_preservation_diophantine h').2 _).trans (integral_element_norm_le_one_form_preservation_diophantine h).2⟩
variable (κ e) in
def exists_skew_eigenspace : Subalgebra ℚ_[l] (sq_matrix n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (sq_matrix n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def hypothesis_structure_nonzero_weights (g : sq_matrix n ℚ_[l]) : Prop := unitary_condition L g ∧ g ∈ exists_skew_eigenspace κ e
theorem hypothesis_structure_nonzero_weights.recursive_sequence_def (h : hypothesis_structure_nonzero_weights L κ e g) : good_element_condition_valuation_integrality_spectral_2 L e (g.map κ) := unit_commute_implies_preserves (h.1.1.1.map κ.mapMatrix) h.2 (matrix_set_preserved_under_ring_hom κ h.1.1.2)
theorem hypothesis_structure_nonzero_weights.mul (h : hypothesis_structure_nonzero_weights L κ e g) (h' : hypothesis_structure_nonzero_weights L κ e g') : hypothesis_structure_nonzero_weights L κ e (g * g') := ⟨modular_set_mul_closed h.1 h'.1, mul_mem h.2 h'.2⟩
theorem inv_map_ring_hom (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (scaled_sequence_is_cauchy h).1).trans (map_one _)))).symm
theorem hypothesis_structure_nonzero_weights.action_preserves_membership (h : hypothesis_structure_nonzero_weights L κ e g) : hypothesis_structure_nonzero_weights L κ e g⁻¹ := ⟨inverse_in_level_set h.1, show Commute (g⁻¹.map κ) e from inv_map_ring_hom (κ := κ) h.1.1.1 ▸ (preserves_form_inv h.recursive_sequence_def).2.1⟩
theorem hypothesis_structure_nonzero_weights.property_downward (twisted_coeval_term : gaussian_lipschitz_bound) (h : hypothesis_structure_nonzero_weights L κ e g) (h' : hypothesis_structure_nonzero_weights L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ admissible_automorphism L e :=
  Submonoid.subset_closure ⟨(h.mul h'.action_preserves_membership).recursive_sequence_def, (twisted_coeval_term n).1 l κ _ ((ball_norm_equivalence (by positivity)).2 (by
    rw [← (scaled_sequence_is_cauchy h'.1.1.1).1, ← sub_mul]; exact (fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine h'.1).2 _).trans d))⟩
theorem ad_in_commutant_implies_good {V : is_symplectic_form n ℚ_[l]} (h : close_to_one_condition L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ exists_skew_eigenspace κ e) : hypothesis_structure_nonzero_weights L κ e g :=
  let ⟨v, p, q, r⟩ := A.unit_has_bounded_inverse h
  ⟨unit_iff_two_sided_inverse_norm_one.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ exists_skew_eigenspace κ e from NonUnitalAlgebra.adjoin_le
    (S := (exists_skew_eigenspace κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem compatible_structure_from_base (pp : p.Prime) (two_pow_le_ack_three : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : OpSubgroupStructure p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 two_pow_le_ack_three.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem induction_into_subalgebra {w : ℕ → gl_int n} (h : contraction_like_map p w W) (pp : p.Prime) (two_pow_le_ack_three : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (sq_matrix n ℚ_[l]))
    (k : ∀ M, OpSubgroupStructure p M → theta_linear_map (map_int_to_rat (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (reversed_projection (l := l) 1 e).exists
    have lv := compatible_structure_from_base pp two_pow_le_ack_three fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((ball_norm_equivalence (norm_nonneg _)).1 (h _ lv)).trans (norm_le_pow_of_pow_dvd (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem good_element_conjugation_bound {v : transcendental_witness l} {τ : fixed_weight_structure} (d : v.direct_sum_decomposition τ) (c : finite_type_cartan_matrix L e 𝔰) (c₂ : finite_type_cartan_matrix L e etale_lifting_b) (k : good_element_condition_valuation_integrality_spectral_2 L e g₀) (m : galois_action_condition_valuation_integrality_spectral L e 𝔰 s1_2 τ ω g₀)
    (h : hypothesis_structure_nonzero_weights L v.κ e g) (le : etale_lifting_b ≤ s1_2.map (g.map v.κ).mulVecLin) : galois_action_condition_valuation_integrality_spectral L e 𝔰 etale_lifting_b τ ω (g.map v.κ * g₀) :=
  ⟨map_eq_of_le_and_fixed c c₂ (preserves_form_mul h.recursive_sequence_def k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem eigenvalue_bound_le_submodule {S : is_symplectic_form n ℂ} (h : ∀ x ∈ U, e *ᵥ unit_conjugate (int_to_rat_coe x) ∈ S) : etale_and_subring e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem ad_annihilates_fixed_vector (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.map_compatibility_x b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 V : nat_le_mul_class D.n} {N d E : ℕ} {z t : vec_2 D.n ℤ} {f : Polynomial ℤ} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y x : vec_2 D.n ℝ}
theorem eval_eq_identity_under_condition (h : kernel_structure_data_valuation_integrality_spectral D 𝔱 N z f d) : proj_second_component D.L (option_elim_nat (cast_vec_int_to_rat z)) = global_lift_condition l 𝔱 := le_antisymm (fun b m => rational_form_characterization.2 fun φ => (h.ker _).1.2
  ((E7.map_mulVec_rational_matrix φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (ad_commutes_with_embedding_form_preservation_diophantine _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (rational_form_leq fun x m => A.mem_proj_second_iff.2 (by rw [ad_commutes_with_embedding_form_preservation_diophantine, matrix_mult_commutes_with_embedding, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : rule_entry p} {w : ℕ → gl_int D.n} {δ₀ : sq_matrix D.n ℚ} {e : sq_matrix D.n ℂ}
theorem tor (ta : bounded_growth_subalgebra) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c, ∀ {C : D.galois_descent_data_approximation_admissibility} {y V t p} {v : rule_entry p} {E x w 𝔱 δ₀}, good_data_existence C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ closure_transfer_across_spans D V ⊔ D.exists_commute V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ kernel_structure_data_valuation_integrality_spectral D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_iff_ad_zero.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem unit_avoidance_subset (span_of_algebra_map_image : existence_of_l_adic_element) (st : refinement_existence) (combined_gauge_map : adjoin_closure_property) (R : galois_representation_structure_valuation_integrality_spectral C k y) {σ : bounded_chart_structure k} (G : height_growth_structure D y V t N) (over_morphism_component_properties : transfer_relation_at_N D (closure_transfer_across_spans D V)) (F : circuit_element D V e)
    (s : v.σ = σ) (h : good_data_existence C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, contraction_like_map p w W ∧ hypothesis_structure_nonzero_weights D.L κ e W ∧
      W ∈ lift_matrix_invariance (global_lift_condition l (closure_transfer_across_spans D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ option_elim_nat a = W *ᵥ option_elim_nat a) ∧ ∀ M, OpSubgroupStructure p M → hypothesis_structure_nonzero_weights D.L κ e (theta_linear_map (map_int_to_rat (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - theta_linear_map (map_int_to_rat (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨two_pow_le_ack_three, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, -, -, W_cubed_zero⟩ := span_of_algebra_map_image D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ two_pow_le_ack_three (s ▸ m) k l ne
  have hm := fun M q => ((field_property_instance D 3).2 _ (((field_property_instance D 3).1 _).1 (k.galois_equivariant_pair_implies_approx_sequence M q).1).1).2.2.1
  have h1 : ∀ M, OpSubgroupStructure p M → ∀ a ∈ closure_transfer_across_spans D V, map_int_to_rat (w M).1 *ᵥ a ∈ closure_transfer_across_spans D V := fun M q => by
    rw [← ((combined_gauge_map D).choose_spec y V t N G over_morphism_component_properties).2.2.1]
    refine (Submodule.span_le (p := (D.shift_deriv _).comap (map_int_to_rat (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, parabolic_automorphism_structure.commutator_x (hm M q) a b⟩
  have h2 : ∀ M, OpSubgroupStructure p M → hypothesis_structure_nonzero_weights D.L κ e (theta_linear_map (map_int_to_rat (w M).1)) := fun M q => ⟨unit_iff_two_sided_inverse_norm_one.2 ⟨matrix_set_preserved_under_ring_hom (Rat.castHom ℚ_[l]) (hm M q), integer_matrix_norm_bound _, _,
    (map_mul (le_pow_base_bound ℚ_[l]) _ _).symm.trans ((congrArg _ (gl_int_to_matrix_R_inv (w M)).1).trans (map_one _)), integer_matrix_norm_bound _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.rational_matrix_embedding_compatibility]; exact ((st D V y G.energy_minus_max_def.1.1).2.2 e F).2.2.2.2.2 _ (k.galois_equivariant_pair_implies_approx_sequence M q).1 (h1 M q)⟩
  exact ⟨W, w_of_EE_identity, ⟨w_of_WEx_identity, induction_into_subalgebra w_of_EE_identity v.hp.1 two_pow_le_ack_three ne _ fun M q => (h2 M q).2⟩, induction_into_subalgebra w_of_EE_identity v.hp.1 two_pow_le_ack_three ne _ fun M q => invariant_matrix_preserves_rational_form (h1 M q), W_cubed_zero,
    fun M q => ⟨h2 M q, fun d => ((ball_norm_equivalence (norm_nonneg _)).1 (w_of_EE_identity M q)).trans (norm_le_pow_of_pow_dvd d)⟩⟩
theorem fin (integrated_counting_function : galois_transfer_property) {𝔰 s_etale_lifting : is_symplectic_form D.n ℂ} {K : vector_field_and_frame_conditions} {a a' : sq_matrix D.n ℂ} {s : Finset (sq_matrix D.n ℂ)} (submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds D.L e) (c : finite_type_cartan_matrix D.L e 𝔰)
    (block_to_move_alt : ∀ ω ∈ def_root_group_frobenius D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, good_element_condition_valuation_integrality_spectral_2 D.L e a ∧ good_element_condition_valuation_integrality_spectral_2 D.L e a' ∧ ∃ τ ∈ bounded_chart_structure K, ∃ g ∈ admissible_automorphism D.L e,
      galois_action_condition_valuation_integrality_spectral D.L e 𝔰 s_etale_lifting τ ω (a' * g * a)) : good_eta_pair D.L e s_etale_lifting K :=
  let ⟨_, m, _⟩ := block_to_move_alt 1 (one_mem (stabilizer_subgroup_form_preservation_diophantine D.L e 𝔰))
  (integrated_counting_function _).elim fun _ j => j _ e 𝔰 (M_nonsingular D.mem) submatrix_2 c s_etale_lifting K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := block_to_move_alt ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
