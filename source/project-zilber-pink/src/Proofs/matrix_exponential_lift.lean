import Proofs.rational_linear_map_matrix
import Proofs.idempotent_matrix_decomp
import Proofs.central_idempotent_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
open Matrix NormedSpace Filter Topology matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound quaternion_structure)
open matrix_determinant_diophantine_approximation.A
variable {D D₀ : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z A A' Y : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {g g' : sq_matrix D.n ℝ} {y : vec_2 D.n ℝ}

theorem continuous_matrix_exponential : Continuous (exp : sq_matrix m ℝ → sq_matrix m ℝ) := by open scoped Matrix.Norms.Operator in exact exp_continuous
theorem rapid_growth_sequence (h : g ∈ height_growth_structure D) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := ⟨mul_nonsing_inv _ (implies_central_idempotent_decomposition h).1.1, nonsing_inv_mul _ (implies_central_idempotent_decomposition h).1.1⟩
theorem lift_equiv {P : sq_matrix D.n ℝ → Prop} (o : P 1) (k : ∀ g x, P g → P (exp (ad D.L ℝ x) * g)) : ∀ g ∈ height_growth_structure D, P g :=
  connected_group_induction isPreconnected_connectedComponentIn subset_rfl one_mem_central_idempotent_decomposition univ_mem (fun g _ x _ _ => ⟨k g x, fun u => by
    simpa only [← mul_assoc, ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta (ad D.L ℝ x)), one_mul] using k _ (-x) u⟩) o
theorem phi_galois_inverse {n : ℕ} {A B C : sq_matrix n ℝ} (i : A⁻¹ * A = 1) (h : A * B = C * A) : A⁻¹ * C = B * A⁻¹ := by
  rw [← mul_one (_ * C), ← mul_eq_one_comm.1 i, mul_assoc, ← mul_assoc C, ← h, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem rank_bound_via_two_maps {U E : Fin 2 → sq_matrix m ℝ} {p : sq_matrix m ℝ} (i : ∀ j, (U j)⁻¹ * U j = 1) (c : U 0 * p = p * U 0) :
    (U 0 * E 0 * (U 0)⁻¹ * p).rank = (E 0 * p).rank ∧
      (U 1 * E 1 * (U 1)⁻¹ * (U 0 * E 0 * (U 0)⁻¹ * p)).rank = (E 1 * (U 1)⁻¹ * U 0 * E 0 * p).rank := by
  have l := fun B : sq_matrix m ℝ => rank_mul_eq_left_of_isUnit_det _ B (isUnit_det_of_right_inverse (i 0))
  have r := fun j (B : sq_matrix m ℝ) => rank_mul_eq_right_of_isUnit_det _ B (isUnit_det_of_left_inverse (i j))
  rw [mul_assoc _ _ p, phi_galois_inverse (i 0) c, ← mul_assoc, ← mul_assoc, l, l]
  simp only [mul_assoc, r, and_self]
variable (ρ a Y) in
def polynomial_closure (t : sq_matrix D.n ℚ) : Prop := Commute Y (over_morphism_component_properties a) ∧ ∀ x, over_morphism_component_properties t *ᵥ x = x → Commute Y (linear_map_from_basis ρ x)
theorem polynomial_closure.matrix_conjugate {t} (h : polynomial_closure ρ a Y t) (u : Lift ρ ψ a g A) (u' : Lift ρ ψ a g' A') (i : g * g' = 1) (c : g' * over_morphism_component_properties t = over_morphism_component_properties t * g') :
    polynomial_closure ρ a (A * Y * A') t := ⟨(Commute.mul_left u.2.1 h.1).mul_left u'.2.1, fun x f => show _ = _ by
  rw [mul_assoc, u'.2.2, ← mul_assoc, mul_assoc A, (h.2 _ (by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, f])).eq, ← mul_assoc, u.2.2,
    mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, mul_assoc]⟩
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem height_inv_inv_le (h : g ∈ height_growth_structure D) (u : Lift ρ ψ a g A) : Lift ρ ψ a g⁻¹ A⁻¹ := have i := lift_inv_x p u
  ⟨by rw [← congrArg (A⁻¹ᵀ * · * A⁻¹) u.1, mul_assoc, mul_assoc, i.2.1, mul_one, ← mul_assoc, ← transpose_mul, i.2.1, transpose_one, one_mul],
    phi_galois_inverse i.1 u.2.1, fun x => phi_galois_inverse i.1 (by rw [u.2.2, mulVec_mulVec, (rapid_growth_sequence h).1, one_mulVec])⟩
theorem idempotent_commutes_with_a (i) : Commute (over_morphism_component_properties (e i)) (over_morphism_component_properties a) := Commute.map (p.inv i).2.2.2.2.2.1.symm rat_matrix_to_real_matrix
theorem exp_decay_factor (i) : over_morphism_component_properties (e i) * over_morphism_component_properties (e i) = over_morphism_component_properties (e i) := (map_mul rat_matrix_to_real_matrix _ _).symm.trans (congrArg rat_matrix_to_real_matrix (p.inv i).2.2.2.1)
theorem trace_norm_weight (i) : over_morphism_component_properties (t i) * over_morphism_component_properties (t i) = 1 := (map_mul rat_matrix_to_real_matrix _ _).symm.trans ((congrArg rat_matrix_to_real_matrix (p.inv i).2.1).trans (map_one rat_matrix_to_real_matrix))
theorem conjugated_idempotent_idempotent (u : Lift ρ ψ a g A) (i) : A * over_morphism_component_properties (e i) * A⁻¹ * (A * over_morphism_component_properties (e i) * A⁻¹) = A * over_morphism_component_properties (e i) * A⁻¹ := by
  rw [mul_assoc, mul_assoc A _ A⁻¹, ← mul_assoc A⁻¹, (lift_inv_x p u).1, one_mul, mul_assoc, ← mul_assoc (over_morphism_component_properties _), exp_decay_factor p]
end
theorem lift_to_extended_index (d : quaternion_structure ρ ψ a y z t e) : ∃ p ∈ Algebra.adjoin ℝ {over_morphism_component_properties a}, p ≠ 0 ∧ p * p = p ∧ ∃ η > 0, ∀ (g : Fin 2 → _) (A : Fin 2 → sq_matrix m ℝ),
    (∀ i, g i ∈ height_growth_structure D ∧ Lift ρ ψ a (g i) (A i) ∧ ∀ u, evaluation_norm_bound D y ((g i * over_morphism_component_properties (t i) * (g i)⁻¹ - over_morphism_component_properties (t i)) *ᵥ u) ≤ η * evaluation_norm_bound D y u) →
    (A 0 * over_morphism_component_properties (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * over_morphism_component_properties (e 1) * (A 1)⁻¹ * (A 0 * over_morphism_component_properties (e 0) * (A 0)⁻¹ * p)).rank + 2 := by
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  let 𝓔 : Fin 2 → Set (sq_matrix m ℝ) := fun i => {E | ∃ c C, c ∈ height_growth_structure D ∧ c * over_morphism_component_properties (t i) = over_morphism_component_properties (t i) * c ∧ Lift ρ ψ a c C ∧ E = C * over_morphism_component_properties (e i) * C⁻¹}
  have proper_subgroup_existence : ∀ i, (𝓔 i).Finite := fun i => commuting_idempotent_set_is_finite (by rintro _ ⟨c, C, -, -, u, rfl⟩; exact conjugated_idempotent_idempotent q u i) (by
    rintro _ ⟨c, C, h, k, u, rfl⟩ _ ⟨c', C', h', k', u', rfl⟩
    have z := ((show polynomial_closure ρ a (over_morphism_component_properties (e i)) (t i) from ⟨idempotent_commutes_with_a q i, fun x f => ((affine_map_intertwining.matrix_mul_vec_eq_iff_commute (R := ℝ) q i x).1 f).symm⟩).matrix_conjugate u' (height_inv_inv_le q h' u') (rapid_growth_sequence h').1
      (phi_galois_inverse (rapid_growth_sequence h').2 k')).matrix_conjugate (height_inv_inv_le q h u) u (rapid_growth_sequence h).2 k
    generalize C' * over_morphism_component_properties (e i) * C'⁻¹ = Y at z
    have : over_morphism_component_properties (e i) * _ = _ * over_morphism_component_properties (e i) := centralizing_element_in_submodule (W := (Subalgebra.centralizer ℝ {over_morphism_component_properties (e i)}).toSubmodule)
      (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
        rintro _ rfl
        exact Commute.map (d.exists_commute i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm rat_matrix_to_real_matrix) (x := C⁻¹ * Y * C) (by
        rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
        exacts [z.1, show _ * over_morphism_component_properties _ = over_morphism_component_properties _ * _ from representation_map_on_linear_combination (ρ := ρ) x ▸ z.2 _ ((coe_matrix_vecMul_commute _ x).trans (congrArg int_to_rat_coe f))]) _ rfl
    simpa only [mul_assoc, (lift_inv_x q u).2.1, mul_one, ← mul_assoc C C⁻¹, one_mul] using congrArg (C * · * C⁻¹) this)
  have c := (continuous_linear_map_pi_proj ρ).continuous_of_finiteDimensional
  obtain ⟨h_valuation_subring_4, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (proper_subgroup_existence 0)).2 fun E₀ _ => (eventually_all_finite (proper_subgroup_existence 1)).2 fun E₁ _ =>
    ((show Continuous fun x : vec_2 D.n ℝ × vec_2 D.n ℝ => E₁ * exp (-continuous_linear_map_pi_proj ρ x.2) * exp (continuous_linear_map_pi_proj ρ x.1) * E₀ * p from (((continuous_const.mul
      (continuous_matrix_exponential.comp (c.comp continuous_snd).neg)).mul (continuous_matrix_exponential.comp (c.comp continuous_fst))).mul continuous_const).mul continuous_const).tendsto'
        (0, 0) (E₁ * (E₀ * p)) (by simp [mul_assoc])).eventually (rank_lower_semi_continuous _))
  have submonoid_element_is_nonsingular : ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (over_morphism_component_properties (t i)) := fun i =>
    ⟨⟨isUnit_det_of_right_inverse (trace_norm_weight q i), hom_equivariance_of_ad (q.inv i).1.2.2⟩, (q.inv i).1.2.2.2⟩
  choose η eta_pos hη using fun i => lifting_with_nonvanishing (bounded_lattice_approximation.posDef_bounded_lattice_approximation d.cut.exists_decomposition.2.2.2) (involution_conjugation_near_identity (submonoid_element_is_nonsingular i) (trace_norm_weight q i) (Z_satisfies_relation (inter_mem h₀ h₁)))
  refine ⟨p, mp, p0, pp, min (η 0) (η 1), lt_min (eta_pos 0) (eta_pos 1), fun g A h => ?_⟩
  have : ∀ i, ∃ x ∈ h_valuation_subring_4 ∩ O₁, ∃ c C, c ∈ height_growth_structure D ∧ c * over_morphism_component_properties (t i) = over_morphism_component_properties (t i) * c ∧ Lift ρ ψ a c C ∧ A i = exp (linear_map_from_basis ρ x) * C := fun i => by
    obtain ⟨m, l, k⟩ := h i
    have s : g i * over_morphism_component_properties (t i) * (g i)⁻¹ * (g i * over_morphism_component_properties (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (rapid_growth_sequence m).2, one_mul, mul_assoc, ← mul_assoc (over_morphism_component_properties _), trace_norm_weight q, one_mul, (rapid_growth_sequence m).1]
    obtain ⟨u, ⟨mu, o⟩, e⟩ := hη i _ (fun u => (k u).trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension d.cut.exists_decomposition.2.2.2 u)))
      ⟨isUnit_det_of_right_inverse s, parabolic_automorphism_structure.mul (parabolic_automorphism_structure.mul (implies_central_idempotent_decomposition m).1.2 (submonoid_element_is_nonsingular i).1.2) (implies_central_idempotent_decomposition (subgroup_closed_under_inv m)).1.2⟩ s
    obtain ⟨x, o', rfl⟩ := o (implies_central_idempotent_decomposition mu).1
    exact ⟨x, o', _, _, subgroup_closed_under_mul (subgroup_closed_under_inv mu) m, by
      rw [← mul_assoc, ← phi_galois_inverse (rapid_growth_sequence mu).2 e.symm, mul_assoc, mul_assoc, mul_assoc, (rapid_growth_sequence m).2, mul_one], lift_mul_reflection_lift_homomorphism (height_inv_inv_le q mu (lift_of_exponential q x)) l, by
      rw [← mul_assoc, (lift_inv_x q (lift_of_exponential q x)).2.1, one_mul]⟩
  choose x o c C map_ofReal_formula k u e₁ using this
  have r₁ := rank_bound_via_two_maps (E := fun i => over_morphism_component_properties (e i)) (fun i => (lift_inv_x q (u i)).1) (commute_with_adjoin_element (u 0).2.1 mp)
  have r₂ := rank_bound_via_two_maps (E := fun i => C i * over_morphism_component_properties (e i) * (C i)⁻¹) (fun i => (lift_inv_x q (lift_of_exponential q (x i))).1) (commute_with_adjoin_element (lift_of_exponential q (x 0)).2.1 mp)
  have r₃ := gen c C fun i => ⟨map_ofReal_formula i, k i, .of_mul_eq_one _ (lift_inv_x q (u i)).2.1, (u i).2.1, fun j => by
    rw [← representation_map_on_basis_vector, (u i).2.2, mulVec_single_one]; rfl⟩
  have r₄ := hO (Set.mk_mem_prod (o 0).1 (o 1).2) _ ⟨_, _, map_ofReal_formula 0, k 0, u 0, rfl⟩ _ ⟨_, _, map_ofReal_formula 1, k 1, u 1, rfl⟩
  simp only [e₁, Matrix.mul_inv_rev, Matrix.exp_neg, ← rho_linear_map_apply, mul_assoc] at r₁ r₂ r₃ r₄ ⊢
  omega

theorem metric_invariant_under_group_action (h : g ∈ height_growth_structure D) (w) : evaluation_norm_bound D (g *ᵥ y) (g *ᵥ w) = evaluation_norm_bound D y w := by
  rw [evaluation_norm_bound, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action (implies_central_idempotent_decomposition h).1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    (rapid_growth_sequence h).2, mul_one, one_mulVec, evaluation_norm_bound]
theorem coefficient_true_branch {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {π : Matrix (Fin n) (Fin n') ℝ} {y y'} (h : ad L ℝ y * π = π * ad L' ℝ y') :
    left_mult_conjugation L y * π = π * left_mult_conjugation L' y' := by
  simp only [left_mult_conjugation, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem metric_decrease_under_idempotent_action (hy : y ∈ D.X) (c : is_idempotent_adjoint_compatible D g) (i : g * g = g) (w) : evaluation_norm_bound D y (g *ᵥ w) ≤ evaluation_norm_bound D y w := by
  have k : ∀ {f}, is_idempotent_adjoint_compatible D f → f * f = f → evaluation_norm_bound D y (f *ᵥ w) = w ⬝ᵥ D.real_quadratic_operator y *ᵥ f *ᵥ w := fun c i => by
    rw [evaluation_norm_bound, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, mulVec_mulVec w, coefficient_true_branch (c y), ← mulVec_mulVec, ad_trace_bilinear_form, ad_trace_bilinear_form, c.ad, c.ad, ← c w, mul_assoc,
      ← mul_assoc _ _ (ad _ _ _), i]
  have := transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension hy ((1 - g) *ᵥ w)
  rw [k (fun x => by rw [mul_sub, sub_mul, c x, mul_one, one_mul]) (by simp [mul_sub, sub_mul, i]), sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, ← k c i] at this
  exact sub_nonneg.1 this
variable {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ} (c : matrix_mv_polynomial_entries D g) (S : Sc D₀ D (g * map_to_real_x ι) g s)
include S
theorem F_S_inverse : s * (g * map_to_real_x ι) * s = s := by rw [Matrix.mul_assoc, S.embed_to_r_vector, S.property_embedding_monotone_in_R]
theorem ad_s_g_w_right_identity (x) : ad D₀.L ℝ (s *ᵥ x) * (s * (g * map_to_real_x ι)) = ad D₀.L ℝ (s *ᵥ x) := by rw [S.pm.1, ← S.pm.1.ad, mulVec_mulVec, F_S_inverse S]
include c
theorem ad_conjugation_by_s (x) : s * ad D.L ℝ x = ad D₀.L ℝ (s *ᵥ x) * s := by
  rw [← ad_s_g_w_right_identity S, S.pm.1, Matrix.mul_assoc s, Matrix.mul_assoc s, ← S.ad, mulVec_mulVec, S.embed_to_r_vector, c.1.ad, ← Matrix.mul_assoc, S.property_embedding_monotone_in_R]
theorem equiv_under_s_g_w (y u) : evaluation_norm_bound D (integrality_conditions_main ι y) ((g * map_to_real_x ι) *ᵥ u) = evaluation_norm_bound D₀ y ((s * (g * map_to_real_x ι)) *ᵥ u) := by
  have : ad D.L ℝ (integrality_conditions_main ι y) * (g * map_to_real_x ι) = g * map_to_real_x ι * ad D₀.L ℝ y := by
    rw [← S.term_soudpy, ← Matrix.mul_assoc, c.1, ← c.1.ad, show g *ᵥ integrality_conditions_main ι y = _ from mulVec_mulVec y g (map_to_real_x ι), S.ad, Matrix.mul_assoc,
      Matrix.mul_assoc _ (ad _ _ _), S.pm.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ s, S.embed_to_r_vector]
  rw [evaluation_norm_bound, evaluation_norm_bound, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, mulVec_mulVec u (left_mult_conjugation _ _), mulVec_mulVec u (left_mult_conjugation _ _), coefficient_true_branch this, coefficient_true_branch (S.pm.1 y), ← mulVec_mulVec u _ (left_mult_conjugation _ _),
    ← mulVec_mulVec u _ (left_mult_conjugation _ _),
    ad_trace_bilinear_form, ad_trace_bilinear_form, S.ad, S.ad, S.pm.1.ad, S.pm.1.ad, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem approximation_by_root_set {y} (h : y ∈ D₀.X) (h' : integrality_conditions_main ι y ∈ D.X) {B : sq_matrix D.n ℝ} {η : ℝ} (eta_pos : 0 ≤ η) (k : ∀ v, evaluation_norm_bound D (integrality_conditions_main ι y) (B *ᵥ v) ≤ η * evaluation_norm_bound D (integrality_conditions_main ι y) v)
    (u) : evaluation_norm_bound D₀ y ((s * B * (g * map_to_real_x ι)) *ᵥ u) ≤ η * evaluation_norm_bound D₀ y u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec _ s, ← F_S_inverse S, ← mulVec_mulVec _ _ s, ← equiv_under_s_g_w c S, mulVec_mulVec _ _ s, S.embed_to_r_vector]
  exact ((metric_decrease_under_idempotent_action h' c.1 c.2.1 _).trans (k _)).trans (mul_le_mul_of_nonneg_left (equiv_under_s_g_w c S y u ▸ metric_decrease_under_idempotent_action h S.pm.1 S.pm.2.1 u) eta_pos)

end almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
