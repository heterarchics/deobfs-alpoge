import Proofs.denominator_bound_matrix
import Proofs.kernel_seminorm_triangle
import Proofs.filtered_ring_approximation
import Proofs.integral_coeff_homogeneity
import Proofs.scalar_mul_congruence
import Proofs.bounded_integrality
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {γ : gl_int D.n} {l t : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {B k Y : ℕ} {f g : vec_2 D.n ℝ → ℂ}

theorem equivariant_function_characterization_filtered_ring_approximation : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y := by
  simp only [poly_degree_bound_structure, matrix_determinant_diophantine_approximation.cell_lifting_data, mem_ball_iff_mem_X, mul_one, one_mul, forall_const]; rfl
theorem gamma_in_level3_implies_L_property (h : γ ∈ D.tag_of 3) : preserves_structure D.L D.y₀ γ := (((field_property_instance D 3).1 γ).1 h).1
theorem gamma_in_level3_implies (h : γ ∈ D.tag_of 3) : D.matroid_isomorphism D (map_int_to_rat γ) := (field_property_instance D 3).2 γ (gamma_in_level3_implies_L_property h)
theorem of_equals (γ : gl_int D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (map_int_to_rat γ) y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem mul_integral_extension_automorphism_2 (γ δ : gl_int D.n) : map_int_to_rat (γ * δ) = map_int_to_rat γ * map_int_to_rat δ := gl_int_to_matrix_R_mul γ δ
theorem inverse_property (γ : gl_int D.n) : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 ∧ map_int_to_rat γ⁻¹ * map_int_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
theorem matrix_product_composition_filtered_ring_approximation {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : vec_2 c ℝ) : integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec y _ _).symm
theorem level3_conjugation_preserves_set (h : γ ∈ D.tag_of 3) (m : y ∈ symplectic_structure D (over_morphism_component_properties l)) : multiplicative_action_instance γ y ∈ symplectic_structure D (over_morphism_component_properties (map_int_to_rat γ * l * map_int_to_rat γ⁻¹)) := ⟨group_action_preserves_subset (gamma_in_level3_implies_L_property h) m.1, by
  change integrality_conditions_main _ _ = _
  rw [← of_equals, ← matrix_product_composition_filtered_ring_approximation, mul_assoc, (inverse_property γ).2, mul_one, matrix_product_composition_filtered_ring_approximation, show integrality_conditions_main l y = y from m.2]⟩
theorem level3_preserves_B_predicate (h : γ ∈ D.tag_of 3) (m : multiplicative_submultiplicative D B y) : multiplicative_submultiplicative D B (multiplicative_action_instance γ y) := by
  simpa only [one_pow, mul_one, of_equals] using scaled_by_alpha_centralizer_extension_3 (gamma_in_level3_implies h) (scaled_aeval_is_integer _) ((congrArg (denominators_bounded_by 1) (inv_eq_right_inv (inverse_property γ).1)).mpr (scaled_aeval_is_integer γ⁻¹.1)) m
theorem level3_conjugation_preserves (gp : gl_n_over_l) (property_downward : joint_property_prop) (s : irreducibility_and_nonzero D) (h : γ ∈ D.tag_of 3) (m : morphism_data_spectral_diophantine_framework D B t l) : morphism_data_spectral_diophantine_framework D B t (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((field_property_instance D 3).1 γ).1 h).2
  have := property_downward D _ 1 s (gamma_in_level3_implies h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [map_int_to_rat, Matrix.one_apply, this])
  exact ⟨map_int_to_rat γ * α, ⟨unit_mul_closed (gamma_in_level3_implies h) a1, (congrArg (· ∈ height_growth_structure D) (rat_det_mul (map_int_to_rat γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ den_cocycle_identity (scaled_aeval_is_integer _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (map_int_to_rat γ⁻¹), (inverse_property γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem l_component_monotone {B' : ℕ} (m : morphism_data_spectral_diophantine_framework D B t l) (h : B ≤ B') : morphism_data_spectral_diophantine_framework D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, denominator_bound_monotone a.1.2.2 h⟩, a.2⟩
def spectral_data_statement : Prop := simplified_uniform_bound fun c D X _ t => ∀ Γ Y B, filtration_pair D Γ Y → ∃ s : Finset (sq_matrix D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → (symplectic_structure D (over_morphism_component_properties l)).Nonempty ∧ (∃ γ ∈ Γ, map_int_to_rat γ * l * map_int_to_rat γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, morphism_data_spectral_diophantine_framework D B (t i) (map_int_to_rat γ * l * map_int_to_rat γ⁻¹)
theorem jet_universe_contains_special_set (gp : gl_n_over_l) (property_downward : joint_property_prop) (finsupp_of_tuple : property_with_bound) (decomposition_implies_height_bound : h_evaluation_property) (involution_irreducible_submodule_result : involution_and_irreducible_submodule) : spectral_data_statement := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := involution_irreducible_submodule_result D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := decomposition_implies_height_bound n, finsupp_of_tuple n
  obtain ⟨c, hc⟩ : rho_structure fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, coefficient_true_branch, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, matrix_right_inverse, -, k⟩ := k i
  obtain ⟨i_two_ge_one, -, inv_gamma_mul_eq_one⟩ := k B l m
  have x : ∃ x, x ∈ symplectic_structure D (over_morphism_component_properties l) := m.elim fun α a => ⟨integrality_conditions_main α (integrality_conditions_main ι y₀), a.1.1.2.2.2 _ coefficient_true_branch.1, by
    change integrality_conditions_main _ _ = _
    rw [← matrix_product_composition_filtered_ring_approximation l, a.2, matrix_product_composition_filtered_ring_approximation, matrix_right_inverse]⟩
  obtain ⟨y₁, one_le_y_x, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ i_two_ge_one inv_gamma_mul_eq_one x.choose_spec
  obtain ⟨γ, g, q, q_bracket_bound, pm_identity, -⟩ := s2 l y₁ i_two_ge_one (denominator_bound_monotone inv_gamma_mul_eq_one (by omega)) one_le_y_x.2 (monotone_T_centralizer_extension_2 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, q_bracket_bound, by rw [← pm_identity, mul_assoc, (inverse_property γ).1, mul_one]⟩⟩,
    fun γ g => level3_conjugation_preserves gp property_downward s (L.1 g) m⟩
theorem equivariant_value_invariance (cn : image_density_property) (h : γ ∈ D.tag_of 3) (m : y ∈ D.X) (e : g (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y) :
    p_adic_norm_formula D k g (multiplicative_action_instance γ y) = p_adic_norm_formula D k f y := by
  rw [p_adic_norm_formula, p_adic_norm_formula, e, ← (vector_x cn (gamma_in_level3_implies_L_property h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem divisor_x_is_variable (le_H_plus_one_times_pi : F.gram_matrix_determinant) (D : data_bundle_almost_complex_lattice_automorphic) : D.irreducible_set_property D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_real_span_top : D.shifted_set ⊤ D.y₀ = D.X) ▸
  (le_H_plus_one_times_pi D ⊤ _ ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩).2.2.2.2.2.2.2.1
theorem degree_succ_decomposition (s : irreducibility_and_nonzero D) : ∃ e, derivation_as_end D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (ad_trivial_kernel D.mem (by
  have := finrank_meet_eq_double_dim (D := D) (U := ⊤) ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  rw [data_bundle_almost_complex_lattice_automorphic.product_height, (eq_top_iff.2 fun _ _ => mem_real_span_top : real_span_lie ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem le_dim : derivation_as_end D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem aeval_eq_eval_filtered_ring_approximation {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem eval_pair_in {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (aeval_eq_eval_filtered_ring_approximation s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def lift_zmod_equidistribution_approximation : (vec_2 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def subalgebra_on_X : Subalgebra ℂ (D.X → ℂ) := (symplectic_family_condition D).map (lift_zmod_equidistribution_approximation D)
def unitary_embedding (k : ℕ) : Submodule ℂ (subalgebra_on_X D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = multiplicative_action_instance γ y → g.1 y' = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (unitary_embedding D Γ k) := (unitary_embedding D Γ k).addCommGroup
instance : Module.Free ℂ (unitary_embedding D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : poly_degree_bound_structure D Γ 1 k f) : subalgebra_on_X D := ⟨lift_zmod_equidistribution_approximation D f, f, (equivariant_function_characterization_filtered_ring_approximation.1 h).1, rfl⟩
theorem twist_elements_in_domain (h : poly_degree_bound_structure D Γ 1 k f) : mk h ∈ unitary_embedding D Γ k := fun γ m y y' e => (congrArg f e).trans ((equivariant_function_characterization_filtered_ring_approximation.1 h).2 γ m y y.2)
theorem weight_element_surjection (L : Γ ≤ D.tag_of 3) {g : subalgebra_on_X D} (h : g ∈ unitary_embedding D Γ k) : ∃ (f : _) (s : poly_degree_bound_structure D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, equivariant_function_characterization_filtered_ring_approximation.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, group_action_preserves_subset (gamma_in_level3_implies_L_property (L a)) b⟩ rfl⟩, rfl⟩
theorem weight_product_rule_filtered_ring_approximation {a b : ℕ} {x z : subalgebra_on_X D} (p : x ∈ unitary_embedding D Γ a) (q : z ∈ unitary_embedding D Γ b) : x * z ∈ unitary_embedding D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem affine_set (i : D.irreducible_set_property D.X) : IsDomain (subalgebra_on_X D) := by
  haveI : Nonempty D.X := ⟨⟨_, zero_mem_V⟩⟩
  haveI : NoZeroDivisors (subalgebra_on_X D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem weight_submodule_finite_dimensional (L : Γ ≤ D.tag_of 3) {N : ℕ} (h : ∀ j (f : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, poly_degree_bound_structure D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (unitary_embedding D Γ k) ∧ Module.finrank ℂ (unitary_embedding D Γ k) ≤ N := by
  have : Module.rank ℂ (unitary_embedding D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => weight_element_surjection L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((subalgebra_on_X D).val.toLinearMap ∘ₗ (unitary_embedding D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem basis_extension_to_span (L : Γ ≤ D.tag_of 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (unitary_embedding D Γ k)) : ∃ z : vec_2 D.n ℝ → Fin r → ℂ,
    Span D D.X (poly_degree_bound_structure D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => weight_element_surjection L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, twist_elements_in_domain m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : unitary_embedding D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, twist_elements_in_domain m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((subalgebra_on_X D).val.toLinearMap ∘ₗ (unitary_embedding D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def evaluation_alg_hom_at_point (y : D.X) : subalgebra_on_X D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (subalgebra_on_X D).val
theorem eval_ring_hom_commutes_filtered_ring_approximation {κ : Type} {s : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, poly_degree_bound_structure D Γ 1 k (s · i)) (y : D.X) :
    (evaluation_alg_hom_at_point y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (evaluation_alg_hom_at_point y) P
theorem h_mu_property {e w Δ : ℕ} {s : vec_2 D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.tag_of 3) (w_is_grade_zero : 0 < w) (h : ∀ i, poly_degree_bound_structure D Γ 1 w (s · i)) (i_two_ge_one : is_good_basis D.X s)
    (inv_gamma_mul_eq_one : ∀ k f, poly_degree_bound_structure D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, poly_degree_bound_structure D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : hypothesis_structure_nonzero_weights (unitary_embedding D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := weight_product_rule_filtered_ring_approximation
  mem := ⟨w_is_grade_zero, fun i => twist_elements_in_domain (h i)⟩
  ind j P p z := i_two_ge_one j P p fun y m => (RingHom.congr_fun (eval_ring_hom_commutes_filtered_ring_approximation h ⟨y, m⟩) P).symm.trans ((congrArg (evaluation_alg_hom_at_point _) z).trans (map_zero _))
  dim k := weight_submodule_finite_dimensional L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := weight_element_surjection L m
    obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := inv_gamma_mul_eq_one k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (evaluation_alg_hom_at_point y).toRingHom _).trans
      (by rw [eval_ring_hom_commutes_filtered_ring_approximation]; exact two_pow_le_ack_three y y.2))⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
