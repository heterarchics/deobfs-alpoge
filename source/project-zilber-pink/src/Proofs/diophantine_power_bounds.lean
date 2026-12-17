import Proofs.denominator_bound_matrix
import Proofs.scalar_mul_congruence
import Proofs.continuity_lie_algebra_maps
import Proofs.exp_local_factorization
import Proofs.matrix_det_nullspace

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Ab
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_quadratic_form_bounds (triplet_structure matrix_over chain_threshold_structure)
open NormedSpace (exp)

theorem trace_bound_odd_powers (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (power_ge_self a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem weight_function_sieve_bilinear_intersection_axioms {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem and_of_null_sets {P Q : ℕ → Prop} (a : chain_threshold_structure P) (b : chain_threshold_structure Q) : chain_threshold_structure fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem bounded_family_power_scaling (h : nonvanishing_up_to_scalar β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : nonvanishing_up_to_scalar β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.pow (a j) k) l⟩
theorem bounded_family_scalar_rescaling (h : nonvanishing_up_to_scalar β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : nonvanishing_up_to_scalar β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.matrix_determinant_and_nullspace.mono (a i) l⟩
end
theorem affine_substitution {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : vec_2 a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖integrality_conditions_main Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (map_to_real_x Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖integrality_conditions_main Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (integrality_conditions_main Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem one_power_is_identity {a : ℕ} (y : vec_2 a ℝ) : integrality_conditions_main 1 y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem mk_derivative_from_leibniz {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : sq_matrix n ℝ →ₗ[ℝ] V) {A : sq_matrix n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : data_bundle_almost_complex_lattice_automorphic} {l l' : sq_matrix D.n ℚ} {y z : vec_2 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : gl_int D.n}
  {t : sq_matrix D.n ℚ} {B B' : ℕ}
theorem X_in_W_level_set : symplectic_structure D (over_morphism_component_properties 1) = D.X := Set.ext fun y => and_iff_left (one_power_is_identity y)
theorem gamma_in_level3_implies_L_property (h : γ ∈ D.tag_of 3) : preserves_structure D.L D.y₀ γ := (((field_property_instance D 3).1 γ).1 h).1
theorem gamma_in_level3_implies (h : γ ∈ D.tag_of 3) : D.matroid_isomorphism D (map_int_to_rat γ) := (field_property_instance D 3).2 γ (gamma_in_level3_implies_L_property h)
theorem of_equals (γ : gl_int D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (map_int_to_rat γ) y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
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
theorem l_component_monotone (m : morphism_data_spectral_diophantine_framework D B t l) (h : B ≤ B') : morphism_data_spectral_diophantine_framework D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, denominator_bound_monotone a.1.2.2 h⟩, a.2⟩
theorem equivariant_function_characterization_filtered_ring_approximation {Γ k f} : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y := by
  simp only [poly_degree_bound_structure, matrix_determinant_diophantine_approximation.cell_lifting_data, X_in_W_level_set, mul_one, one_mul, forall_const]; rfl
theorem monotonicity_in_bound_parameter {g r τ q} (h : transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q) (a : B ≤ B') : transfer_structure_embedding_tower_proportionality D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, denominator_bound_monotone h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.exists_commute.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.main_result_step_one y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (nonneg_centralizer_extension m.1 v))⟩
theorem monotone_pair_relation_in_Y (h : theta_functoriality H D φ B B) (a : B ≤ B') : theta_functoriality H D φ B' B' :=
  ⟨denominator_bound_monotone h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem mul_pow_diophantine_bounds_and_eigenspaces {f g : vec_2 D.n ℝ → ℂ} (a : D.smooth_decay_condition f) (b : D.smooth_decay_condition g) (k : ℕ) : D.smooth_decay_condition fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem product_property_transfer (s : irreducibility_and_nonzero D) : algebra_homomorphism_data D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [ad_zero_simultaneous_diagonalization_lie]⟩, by simp [one_power_is_identity, X_in_W_level_set],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem height_inv_inv_le (s : algebra_homomorphism_data D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, integrality_conditions_main ψ (integrality_conditions_main φ y + z) + -integrality_conditions_main ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.transpose_relation
  refine ⟨q⁻¹ • ((transpose_relation H.L ℚ)⁻¹ * (φᵀ * transpose_relation D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((matrix_product_composition_filtered_ring_approximation _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (M_nonsingular H.mem).isUnit, one_power_is_identity]
theorem tower_one_lower_bound (s : irreducibility_and_nonzero D) (b : growth_param_conditions D) (u : algebra_homomorphism_data D l H φ z) : growth_param_conditions H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.exists_commute.1 ω m
  obtain ⟨ψ, i⟩ := height_inv_inv_le u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [integrality_conditions_main] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem unit_factor_two (a : D.matroid_isomorphism D l) (b : l * l = 1) (e : symplectic_structure D (over_morphism_component_properties l) ⊆ symplectic_structure D (over_morphism_component_properties l')) (m : y ∈ symplectic_structure D (over_morphism_component_properties l)) :
    map_to_real_x l' * (ad D.L ℝ y * (1 + map_to_real_x l)) = ad D.L ℝ y * (1 + map_to_real_x l) ∧ map_to_real_x l * map_to_real_x l = 1 ∧ (map_to_real_x l)ᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * map_to_real_x l ∧
      Commute (map_to_real_x l) (ad D.L ℝ y) := by
  have q : map_to_real_x l * map_to_real_x l = 1 := (rat_det_mul l l).symm.trans ((congrArg map_to_real_x b).trans coe_matrix_one)
  have c : ∀ v, map_to_real_x l *ᵥ v = v → Commute (map_to_real_x l) (ad D.L ℝ v) := fun v h => (hom_equivariance_of_ad a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (is_fixed_by_l a).transpose_relation], c y m.2⟩
  have k := c ((1 + map_to_real_x l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + map_to_real_x l) *ᵥ u = v at k
  refine mk_derivative_from_leibniz (((map_to_real_x l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact ad_smul_linear_bilinear_symplectic_bounds (L := D.L) s v ▸ (exp_ad_preserves_data_structure D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem joint_condition_transfer (s : irreducibility_and_nonzero D) (a : D.matroid_isomorphism D l) (a' : D.matroid_isomorphism D l') (b : l * l = 1) (b' : l' * l' = 1) (e : symplectic_structure D (over_morphism_component_properties l) ⊆ symplectic_structure D (over_morphism_component_properties l'))
    (e' : symplectic_structure D (over_morphism_component_properties l') ⊆ symplectic_structure D (over_morphism_component_properties l)) (m : y ∈ symplectic_structure D (over_morphism_component_properties l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := unit_factor_two a b e m
  obtain ⟨p', -, k', c'⟩ := unit_factor_two a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie (L := D.L) (R := ℝ) x)
  have t : map_to_real_x l * (map_to_real_x l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * transpose_relation D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (transpose_relation D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * map_to_real_x l' = map_to_real_x l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, map_to_real_x l' *ᵥ x = map_to_real_x l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.beta_characterization_via_ring_hom D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (map_to_real_x l * map_to_real_x l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((is_fixed_by_l a').mul (is_fixed_by_l a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (map_to_real_x l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (map_to_real_x l) (map_to_real_x l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show map_to_real_x l' *ᵥ y = y from (e m).2, show map_to_real_x l *ᵥ y = y from m.2]
  let U : nat_le_mul_class D.n :=
    { carrier := {w | ∀ x ∈ D.X, int_to_rat_coe w ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [int_to_rat_coe, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show int_to_rat_coe (v + w) = int_to_rat_coe v + int_to_rat_coe w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [scalar_smul_map_commutes, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (funext fun i => ?_))).elim
  · rw [← ad_real_mulVec_coe, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact mk_derivative_from_leibniz (dotProductBilin ℝ ℝ (int_to_rat_coe w) ∘ₗ (transpose_relation D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (ad_smul_linear_bilinear_symplectic_bounds (L := D.L) r (int_to_rat_coe v) ▸ (exp_ad_preserves_data_structure D (r • int_to_rat_coe v)).2 x o)
  · rw [show int_to_rat_coe (l *ᵥ v - l' *ᵥ v) = int_to_rat_coe (l *ᵥ v) - int_to_rat_coe (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← coe_matrix_vecMul_commute, ← coe_matrix_vecMul_commute, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (map_to_real_x l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [int_to_rat_coe, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ zero_mem_V
theorem conjugation_map_apply (h : map_int_to_rat γ * l = l * map_int_to_rat γ) : map_int_to_rat γ * l * map_int_to_rat γ⁻¹ = l := by rw [h, mul_assoc, (inverse_property γ).1, mul_one]
theorem mapped_G_satisfies_condition (s : irreducibility_and_nonzero D) (a : D.matroid_isomorphism D l) (b : l * l = 1) (h : γ ∈ D.tag_of 3) (e : multiplicative_action_instance γ '' symplectic_structure D (over_morphism_component_properties l) = symplectic_structure D (over_morphism_component_properties l)) (m : y ∈ symplectic_structure D (over_morphism_component_properties l)) :
    map_int_to_rat γ * l = l * map_int_to_rat γ := by
  have c : ∀ A, map_int_to_rat γ⁻¹ * (map_int_to_rat γ * A) = A := fun A => by rw [← mul_assoc, (inverse_property γ).2, one_mul]
  have := joint_condition_transfer s a (unit_mul_closed (unit_mul_closed (gamma_in_level3_implies h) a) (gamma_in_level3_implies (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (inverse_property γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => level3_conjugation_preserves_set h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (inverse_property γ).2, mul_one] using level3_conjugation_preserves_set (inv_mem h) o, by
          rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, mul_inv_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]⟩) m
  rw [← mul_one (_ * l), ← (inverse_property γ).2, ← mul_assoc, ← this]
theorem set_antitone_in_M {M N : ℕ} (d : M ∣ N) : D.tag_of N ≤ D.tag_of M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem compatible_structure_canonical_family {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : filtration_pair D (D.tag_of M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.tag_of M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.tag_of 3 := Subgroup.ext fun γ => by
    have : congruent_mod_n M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((field_property_instance D M).1 γ).1 h).2, set_antitone_in_M d h⟩, fun h => ((field_property_instance D M).1 γ).2 ⟨gamma_in_level3_implies_L_property h.2, this.2 h.1⟩⟩
  rw [filtration_pair, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end almost_complex_lattice_automorphic.descent_approximation_framework.Ab
