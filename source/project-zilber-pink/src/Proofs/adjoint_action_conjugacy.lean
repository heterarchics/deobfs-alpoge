import Proofs.lie_ideal_real_span

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.adjoint_action_conjugacy
open Matrix Complex automorphic_forms Finset automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.trace_pairing_positivity automorphic_forms_lie_algebra.lie_ideal_membership
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set approx_mod_integer)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

theorem finite_index_from_separating_map {G ι : Type} [Group G] [Finite ι] (Λ : Subgroup G) (κ : G → ι) (h : ∀ a b, κ a = κ b → a⁻¹ * b ∈ Λ) :
    Λ.FiniteIndex := by
  have : Finite (G ⧸ Λ) := Finite.of_injective (fun q => κ q.out) fun p q e => by
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem rational_matrix_denominator_bound {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = D * q i := by
  have := Fintype.ofFinite ι
  choose k hk using fun p => dvd_prod_of_mem (fun p => (q p).den) (mem_univ p)
  refine ⟨_, fun i => k i * (q i).num, prod_pos fun p (_ : p ∈ univ) => (q p).den_pos, fun i => ?_⟩
  rw [hk i, Int.cast_mul, ← Rat.mul_den_eq_num]
  push_cast
  ring

section
variable (R : Type) [CommRing R]
def matrix_int_cast : multiplicative_submultiplicative g →* matrix_over g R := (Int.castRingHom R).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)
def matrix_conjugate (δ : multiplicative_submultiplicative g) : matrix_over g R →ₗ[R] matrix_over g R := .mulRight R (matrix_int_cast R δ⁻¹) ∘ₗ .mulLeft R (matrix_int_cast R δ)
variable {R}
theorem cast_inv_mul_cast_eq_one (δ : multiplicative_submultiplicative g) : matrix_int_cast R δ⁻¹ * matrix_int_cast R δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem cast_mul_cast_inv_eq_one (δ : multiplicative_submultiplicative g) : matrix_int_cast R δ * matrix_int_cast R δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem sandwich_linear_map_apply (δ : multiplicative_submultiplicative g) (Y : matrix_over g R) : matrix_conjugate R δ Y = matrix_int_cast R δ * Y * matrix_int_cast R δ⁻¹ := rfl
theorem ad_action_one_eq_id (Y : matrix_over g R) : matrix_conjugate R 1 Y = Y := by rw [sandwich_linear_map_apply, inv_one, map_one, one_mul, mul_one]
theorem ad_action_mul (a b : multiplicative_submultiplicative g) (Y : matrix_over g R) : matrix_conjugate R (a * b) Y = matrix_conjugate R a (matrix_conjugate R b Y) := by
  simp only [sandwich_linear_map_apply, _root_.mul_inv_rev, map_mul, mul_assoc]
theorem ad_action_inverse (a : multiplicative_submultiplicative g) (Y : matrix_over g R) : matrix_conjugate R a⁻¹ (matrix_conjugate R a Y) = Y ∧ matrix_conjugate R a (matrix_conjugate R a⁻¹ Y) = Y :=
  ⟨by rw [← ad_action_mul, inv_mul_cancel, ad_action_one_eq_id], by rw [← ad_action_mul, mul_inv_cancel, ad_action_one_eq_id]⟩
theorem conj_map_sylvester (δ : multiplicative_submultiplicative g) (Y Z : matrix_over g R) : matrix_conjugate R δ (Y * Z) = matrix_conjugate R δ Y * matrix_conjugate R δ Z := by
  simp only [sandwich_linear_map_apply, mul_assoc]
  rw [← mul_assoc (matrix_int_cast R δ⁻¹), cast_inv_mul_cast_eq_one, one_mul]
end

theorem cast_commutes_with_toR (δ : multiplicative_submultiplicative g) : toR (matrix_int_cast ℚ δ) = matrix_int_cast ℝ δ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem ad_action_commutes_with_toR (δ : multiplicative_submultiplicative g) (A : matrix_over g ℚ) : toR (matrix_conjugate ℚ δ A) = matrix_conjugate ℝ δ (toR A) := by
  have t : ∀ A B : matrix_over g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [sandwich_linear_map_apply, t, t, cast_commutes_with_toR, cast_commutes_with_toR, sandwich_linear_map_apply]
theorem ad_action_preserves_set_and_map (choice_q_H_pi_bound : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    multiplicative_action_instance δ.1 τ ∈ symm_implies g ∧ cast_to_complex (multiplicative_action_instance δ.1 τ) = matrix_conjugate ℝ δ (cast_to_complex τ) := by
  obtain ⟨a, b, -⟩ := ((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 δ).1).2 τ h
  rw [(choice_q_H_pi_bound g).1, b, show toR (omega_is_good δ.1) = matrix_int_cast ℝ δ from cast_commutes_with_toR δ, inv_eq_left_inv (cast_inv_mul_cast_eq_one δ)]
  exact ⟨a, rfl⟩

theorem nz {𝔥 : Lie g} {δ : multiplicative_submultiplicative g} (h : δ ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥) : ∀ Y ∈ real_span_lie 𝔥, matrix_conjugate ℝ δ Y ∈ real_span_lie 𝔥 := by
  refine Subgroup.closure_induction (p := fun δ _ => ∀ Y ∈ real_span_lie 𝔥, matrix_conjugate ℝ δ Y ∈ real_span_lie 𝔥)
    (fun δ h Y y => (Submodule.span_le (p := (real_span_lie 𝔥).comap (matrix_conjugate ℝ δ))).2 ?_ y) (fun Y y => by rwa [ad_action_one_eq_id])
    (fun a b _ _ ha hb Y y => by rw [ad_action_mul]; exact ha _ (hb _ y)) (fun a _ ha Y y => ?_) h
  · rintro _ ⟨A, a, rfl⟩
    obtain ⟨B, b, e⟩ := h A a
    refine Submodule.subset_span ⟨B, b, (Eq.trans ?_ (congrArg (· * matrix_int_cast ℝ δ⁻¹) e).symm)⟩
    change _ = _ * matrix_int_cast ℝ δ * matrix_int_cast ℝ δ⁻¹
    rw [mul_assoc, cast_mul_cast_inv_eq_one, mul_one]
  · obtain ⟨Z, e⟩ := (LinearMap.injective_iff_surjective (f := (matrix_conjugate ℝ a).restrict ha)).1 (fun Z Z' e => Subtype.ext
      ((ad_action_inverse a Z.1).1.symm.trans ((congrArg (matrix_conjugate ℝ a⁻¹) (congrArg Subtype.val e)).trans (ad_action_inverse a Z'.1).1))) ⟨Y, y⟩
    rw [← show matrix_conjugate ℝ a Z.1 = Y from congrArg Subtype.val e, (ad_action_inverse a _).1]
    exact Z.2

variable (c : group_action_separation_structure L J₀ g m)
def respects_quadratic_scaling (δ : multiplicative_submultiplicative g) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x w, ∃ w', matrix_conjugate ℝ δ (continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) = continuous_linear_map_pi_proj ℝ c (M *ᵥ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w'

variable {c} (h₀ : J₀ ∈ special_mu_set L) {a b : multiplicative_submultiplicative g} {M M' : Matrix (Fin n) (Fin n) ℝ}
theorem identity_matrix_represents_ad_one : respects_quadratic_scaling c 1 1 := fun x w => ⟨w, by rw [ad_action_one_eq_id, one_mulVec]⟩
theorem conjugacy_mul_product (h : respects_quadratic_scaling c a M) (k : respects_quadratic_scaling c b M') : respects_quadratic_scaling c (a * b) (M * M') := fun x w => by
  obtain ⟨w', e⟩ := k x w
  rw [ad_action_mul, e, ← mulVec_mulVec]
  exact h _ _
include h₀
theorem conjugacy_unique (h : respects_quadratic_scaling c a M) (k : respects_quadratic_scaling c a M') : M = M' := matrix_bilinear_form_injective fun _ x => congrArg _ <|
  let ⟨w, e⟩ := h x 0
  let ⟨w', e'⟩ := k x 0
  injectivity_of_decomposition c h₀ (rho_z_commute c w) (rho_z_commute c w') (e.symm.trans e')
theorem conjugacy_inverse (z : a ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod) (h : respects_quadratic_scaling c a M) (i : M' * M = 1) : respects_quadratic_scaling c a⁻¹ M' := fun x w => by
  obtain ⟨y, w', e⟩ := (toR_mem_span_toR c _).1 (nz (inv_mem z) _ ((toR_mem_span_toR c _).2 ⟨x, w, rfl⟩))
  obtain ⟨w'', e'⟩ := h y w'
  rw [← e, (ad_action_inverse a _).2] at e'
  exact ⟨w', by rw [e, injectivity_of_decomposition c h₀ (rho_z_commute c w) (rho_z_commute c w'') e', mulVec_mulVec, i, one_mulVec]⟩
theorem conjugacy_ad_interaction (h : respects_quadratic_scaling c a M) (x : Fin n → ℝ) : M * ad L ℝ x = ad L ℝ (M *ᵥ x) * M := matrix_bilinear_form_injective fun _ y => congrArg _ (by
  obtain ⟨w, e⟩ := h x 0
  obtain ⟨w', e'⟩ := h y 0
  obtain ⟨w'', e''⟩ := h (ad L ℝ x *ᵥ y) 0
  rw [map_zero, add_zero, ← commutator_product_antisymmetry c x y 0 0, map_sub, conj_map_sylvester, conj_map_sylvester, e, e', commutator_product_antisymmetry, mulVec_mulVec, mulVec_mulVec] at e''
  exact injectivity_of_decomposition c h₀ (rho_z_commute c w'') (fun _ => Commute.zero_left _) (e''.symm.trans (add_zero _).symm))
theorem conjugacy_preserves_orbit (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (p : hodge_locus_property) (h : respects_quadratic_scaling c a M) {τ : triplet_structure g} {x : Fin n → ℝ} (o : c.morphism_compatibility_structure τ x) :
    c.morphism_compatibility_structure (multiplicative_action_instance a.1 τ) (M *ᵥ x) := by
  obtain ⟨s, e⟩ := ad_action_preserves_set_and_map choice_q_H_pi_bound a o.1.1
  obtain ⟨w, e'⟩ := h ((2 : ℝ) • x) c.t
  rw [map_smul, ← card_eq_double, ← o.2, ← e] at e'
  obtain ⟨y, -, o'⟩ := p g n m L J₀ c h₀ _ ((mem_complexify_cone_iff l1 s).2 ((toR_mem_span_toR c _).2 ⟨_, _, e'⟩))
  rw [o'.2, card_eq_double, ← map_smul, mulVec_smul] at e'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (injectivity_of_decomposition c h₀ (rho_z_commute c _) (rho_z_commute c w) e') ▸ o'
theorem conjugacy_weight_surjection (z : a ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod) (w : Fin m → ℝ) : ∃ w', matrix_conjugate ℝ a (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) = low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w' := by
  obtain ⟨y, w', e⟩ := (toR_mem_span_toR c _).1 (nz z _ ((toR_mem_span_toR c _).2 ⟨0, w, rfl⟩))
  rw [map_zero, zero_add] at e
  have : 0 = y := injectivity_of_decomposition c h₀ (fun u => by
    obtain ⟨u', v, f⟩ := (toR_mem_span_toR c _).1 (nz (inv_mem z) _ ((toR_mem_span_toR c _).2 ⟨u, 0, rfl⟩))
    rw [map_zero, add_zero] at f
    rw [← (ad_action_inverse a (continuous_linear_map_pi_proj ℝ c u)).2, f]
    exact (conj_map_sylvester _ _ _).symm.trans ((congrArg _ ((rho_z_commute c w u').add_right (z_map_self_commute c w v)).eq).trans (conj_map_sylvester _ _ _)))
    (rho_z_commute c w') (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans e)
  exact ⟨w', by rw [e, ← this, map_zero, zero_add]⟩

variable (c) in
theorem conjugacy_integer_matrix_existence (m_divisible_by_three : pade_approximation_main) : ∃ N : ℕ, 0 < N ∧ ∀ a ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod, approx_mod_integer N a.1 1 →
    ∃ X : Matrix (Fin n) (Fin n) ℤ, respects_quadratic_scaling c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π, hπ⟩ := projection_from_J0 (R := ℚ) c h₀
  obtain ⟨D, k, zero_pos_def, hk⟩ := rational_matrix_denominator_bound fun p : Fin n × fin_g_coproduct g × fin_g_coproduct g => c.ρ p.1 p.2.1 p.2.2
  obtain ⟨E, l, mu_prime_at_base, hl⟩ := rational_matrix_denominator_bound fun p : Fin n × fin_g_coproduct g × fin_g_coproduct g => π (single p.2.1 p.2.2 1) p.1
  refine ⟨E * D, mul_pos mu_prime_at_base zero_pos_def, fun a z h => ?_⟩
  choose V hV using h
  let q : matrix_over g ℤ →+* matrix_over g ℚ := (Int.castRingHom ℚ).mapMatrix
  have h1 : ∀ (W : matrix_over g ℤ) i, ∃ s : ℤ, (s : ℚ) = E * π (q W) i := fun W i => ⟨∑ r, ∑ t, W r t * l (i, r, t), by
    rw [matrix_eq_sum_single (q W)]
    simp only [map_sum, Finset.sum_apply, mul_sum, Int.cast_sum, Int.cast_mul, hl]
    refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
    rw [show single r t (q W r t) = (W r t : ℚ) • single r t 1 by rw [smul_single, smul_eq_mul, mul_one]; rfl, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩
  choose s hs using h1
  have h2 : ∀ j, ∃ W, matrix_conjugate ℚ a (c.ρ j) = c.ρ j + (E : ℚ) • q W := fun j => by
    refine ⟨(of V * of (fun r t => k (j, r, t)) - of (fun r t => k (j, r, t)) * of V) * a⁻¹.1, ?_⟩
    have e1 : q (of fun r t => k (j, r, t)) = (D : ℚ) • c.ρ j := Matrix.ext fun r t => hk (j, r, t)
    have e2 : matrix_int_cast ℚ a = 1 + (E * D : ℚ) • q (of V) := by
      rw [← sub_eq_iff_eq_add', ← map_one q]
      refine (map_sub q a.1 1).symm.trans (Matrix.ext fun r t => (congrArg (Int.cast : ℤ → ℚ) (hV r t)).trans ?_)
      simp [q]
    have g_inverse_lipschitz : matrix_conjugate ℚ a (c.ρ j) = c.ρ j + (matrix_int_cast ℚ a * c.ρ j - c.ρ j * matrix_int_cast ℚ a) * matrix_int_cast ℚ a⁻¹ := by
      rw [sub_mul, mul_assoc (c.ρ j), cast_mul_cast_inv_eq_one, mul_one, add_sub_cancel, sandwich_linear_map_apply]
    rw [g_inverse_lipschitz, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = matrix_int_cast ℚ a⁻¹ from rfl]
    generalize matrix_int_cast ℚ a⁻¹ = b
    rw [e2]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have r : ∀ j, c.ρ j = continuous_linear_map_pi_proj ℚ c (Pi.single j 1) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, continuous_linear_map_pi_proj, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (X : Fin n → ℤ) (w : Fin m → ℝ), matrix_conjugate ℝ a (toR (c.ρ j)) = continuous_linear_map_pi_proj ℝ c (fun i => X i) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (rational_algebra_membership_characterization c _).1 ((((m_divisible_by_three g).2.2 c.h_lift_zmod).2.1 (matrix_conjugate ℚ a (c.ρ j))).1 (by
      rw [ad_action_commutes_with_toR]
      exact nz z _ (Submodule.subset_span ⟨_, (rational_algebra_membership_characterization c _).2 ⟨_, _, r j⟩, rfl⟩)))
    obtain ⟨W, hW⟩ := h2 j
    have f := congrArg π (hW.symm.trans e)
    rw [hπ, map_add, map_smul, (congrArg π (r j)).trans (hπ _ _)] at f
    have : ∀ i, ∃ X : ℤ, (X : ℚ) = y i := fun i => ⟨Pi.single (M := fun _ => ℤ) j 1 i + s W i, by
      rw [← f, Int.cast_add, hs]
      simp [Pi.single_apply]⟩
    choose X hX using this
    refine ⟨X, fun i => w i, ?_⟩
    rw [← ad_action_commutes_with_toR, e, toR_map_add, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR]
    simp only [← hX, Rat.cast_intCast]
  choose X w hX using h3
  refine ⟨(of X)ᵀ, fun x v => ?_⟩
  obtain ⟨v', e⟩ := conjugacy_weight_surjection h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : (of X)ᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X j i : ℝ) := funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show continuous_linear_map_pi_proj ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem conjugacy_gl_int_implies_property (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (p : hodge_locus_property) (o : local_trivialization_exists) (z : a ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod) {γ : GL (Fin n) ℤ} (h : respects_quadratic_scaling c a (gl_int_to_matrix_R ℝ γ)) :
    preserves_structure L J₀ γ := by
  have k : ∀ {a M}, respects_quadratic_scaling c a M → ∀ x ∈ affine_set L J₀, M *ᵥ x ∈ affine_set L J₀ := fun h x d =>
    (o g n m L J₀ c h₀ x d).elim fun _ v => x_in p h₀ (conjugacy_preserves_orbit h₀ l1 choice_q_H_pi_bound p h v)
  refine ⟨fun x => Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_, Set.Subset.antisymm ?_ fun x d =>
    ⟨_, k (conjugacy_inverse h₀ z h (gl_int_to_matrix_R_inv γ).2) x d, ?_⟩⟩
  · have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.castRingHom ℝ) = ad L ℝ fun i => y i := fun y => by
      ext p q
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
    refine (Matrix.map_mul (f := Int.castRingHom ℝ)).trans (Eq.trans ?_ (Matrix.map_mul (f := Int.castRingHom ℝ)).symm)
    rw [mp, mp]
    refine (conjugacy_ad_interaction h₀ h _).trans (congrArg (ad L ℝ · * gl_int_to_matrix_R ℝ γ) (funext fun i => ?_))
    simp [mulVec, dotProduct]
  · rintro _ ⟨x, d, rfl⟩
    exact k h x d
  · change gl_int_to_matrix_R ℝ γ *ᵥ gl_int_to_matrix_R ℝ γ⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]

omit h₀
theorem main_result_adjoint_action_conjugacy (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (p : hodge_locus_property) (o : local_trivialization_exists) : group_action_discreteness := fun g n m L J₀ c h₀ Γ a ⟨_, T, hT, block_to_move_alt⟩ ha => by
  obtain ⟨N, triangular_action_conditions, hN⟩ := conjugacy_integer_matrix_existence c h₀ m_divisible_by_three
  let Λ : Subgroup (nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod) :=
    { carrier := {δ | ∃ γ ∈ Γ, respects_quadratic_scaling c δ.1 (gl_int_to_matrix_R ℝ γ)}
      one_mem' := ⟨1, one_mem _, by rw [gl_int_to_matrix_R_one]; exact identity_matrix_represents_ad_one⟩
      mul_mem' := fun ⟨γ, a, h⟩ ⟨γ', b, k⟩ => ⟨_, mul_mem a b, by rw [gl_int_to_matrix_R_mul]; exact conjugacy_mul_product h k⟩
      inv_mem' := fun {δ} ⟨γ, a, h⟩ => ⟨_, inv_mem a, conjugacy_inverse h₀ δ.2 h (gl_int_to_matrix_R_inv γ).2⟩ }
  let red : nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod → matrix_over g (ZMod N) := fun δ => matrix_int_cast (ZMod N) δ.1
  have H0 : ∀ u v, red u = red v → ∃ X : Matrix (Fin n) (Fin n) ℤ, respects_quadratic_scaling c (u⁻¹ * v).1 (X.map (Int.cast : ℤ → ℝ)) :=
    fun u v e => hN _ (u⁻¹ * v).2 fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun
      (show matrix_int_cast (ZMod N) 1 = matrix_int_cast (ZMod N) (u.1⁻¹ * v.1) by
        rw [map_mul, map_one, ← show matrix_int_cast (ZMod N) u.1 = matrix_int_cast (ZMod N) v.1 from e, cast_inv_mul_cast_eq_one]) i) j)
  have H : ∀ u v, red u = red v → ∃ (γ : GL (Fin n) ℤ) (t : T), respects_quadratic_scaling c (u⁻¹ * v).1 (gl_int_to_matrix_R ℝ γ) ∧ t.1⁻¹ * γ ∈ Γ := fun u v e => by
    obtain ⟨X, hX⟩ := H0 u v e
    obtain ⟨X', hX'⟩ := H0 v u e.symm
    have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ))
      ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans ((conjugacy_unique h₀ (conjugacy_mul_product hX hX') (by
        rw [← Subgroup.coe_mul, show u⁻¹ * v * (v⁻¹ * u) = 1 by group]; exact identity_matrix_represents_ad_one)).trans gl_int_to_matrix_R_one.symm))
    let γ : GL (Fin n) ℤ := ⟨X, X', i, mul_eq_one_comm.1 i⟩
    obtain ⟨t, ht, k⟩ := block_to_move_alt γ (conjugacy_gl_int_implies_property h₀ l1 choice_q_H_pi_bound p o (u⁻¹ * v).2 hX)
    exact ⟨γ, ⟨t, ht⟩, hX, k⟩
  choose γ t h1 h2 using fun v => H (Function.invFun red (red v)) v (Function.invFun_eq ⟨v, rfl⟩)
  have := hT.to_subtype
  have : NeZero N := ⟨triangular_action_conditions.ne'⟩
  refine ⟨Λ, finite_index_from_separating_map Λ (fun v => (red v, t v)) fun u v e => ⟨(γ u)⁻¹ * γ v, ?_, ?_⟩, fun δ ⟨γ, b, h⟩ => ⟨⟨γ, b⟩, fun τ d => ?_⟩⟩
  · have := mul_mem (inv_mem (h2 u)) (h2 v)
    rwa [show t u = t v from congrArg Prod.snd e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · have := conjugacy_mul_product (conjugacy_inverse h₀ (Subtype.prop _) (h1 u) (gl_int_to_matrix_R_inv _).2) (h1 v)
    rwa [show red u = red v from congrArg Prod.fst e, ← gl_int_to_matrix_R_mul, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  · obtain ⟨x, -, v⟩ := p g n m L J₀ c h₀ τ d
    have v1 := ha ⟨γ, b⟩ τ x v
    have v2 := conjugacy_preserves_orbit h₀ l1 choice_q_H_pi_bound p h v
    exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end automorphic_forms_lie_algebra.adjoint_action_conjugacy
