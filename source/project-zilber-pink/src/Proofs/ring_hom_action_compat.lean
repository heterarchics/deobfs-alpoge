import Proofs.automorphic_transfer_framework
import Proofs.rational_span_characterization
import Proofs.separation_minimal_condition

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set
open automorphic_forms.complex_factorization (separation_iff_pointwise group_action_separation_structure)
open matrix_quadratic_form_bounds.F (theta_image_set)

variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ s : vec_2 n ℂ} {Γ Λ : Subgroup (gl_int n)} {γ : gl_int n} {W : Set (vec_2 n ℂ)} {U : nat_le_mul_class n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : structure_alt_jac n} {g : sq_matrix n R}
theorem map_ad_map (x : vec_2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem phi_mul_vec_compat (g : sq_matrix n R) (x : vec_2 n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem weight_condition_ring_map (i : Function.Injective φ) (h : parabolic_automorphism_structure L (g.map φ)) : parabolic_automorphism_structure L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, map_ad_map, phi_mul_vec_compat]; exact h _)
theorem invertible_map (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, map_ad_map, phi_mul_vec_compat] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev fixed_weight_structure : Prop := preserves_structure D μ₀ (gl_int_to_matrix_R ℝ γ)
def ac (γ : gl_int n) (μ : vec_2 n ℂ) : vec_2 n ℂ := gl_int_to_matrix_R ℂ γ *ᵥ μ
theorem real_complex_map_coe (γ : gl_int n) : (gl_int_to_matrix_R ℝ γ).map ofReal = gl_int_to_matrix_R ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem ac_mul (γ δ : gl_int n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, gl_int_to_matrix_R_mul, ← mulVec_mulVec]; rfl
theorem ac_one (μ : vec_2 n ℂ) : ac 1 μ = μ := by rw [ac, gl_int_to_matrix_R_one, one_mulVec]
theorem ac_inv (γ : gl_int n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← ac_mul, inv_mul_cancel, ac_one]
theorem ad_mul_v_coe_real_compat (x y : vec_2 n ℚ) : ad D.L ℂ (bounded_of_le ℂ x) *ᵥ bounded_of_le ℂ y = bounded_of_le ℂ (ad D.L ℚ x *ᵥ y) :=
  ((phi_mul_vec_compat (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (map_ad_map _ x))).symm
theorem gl_embedding_compatibility (x : vec_2 n ℚ) : gl_int_to_matrix_R ℂ γ *ᵥ bounded_of_le ℂ x = bounded_of_le ℂ (gl_int_to_matrix_R ℚ γ *ᵥ x) :=
  ((phi_mul_vec_compat (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem u_in (u : s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))) : s ∈ to_onnf_abbrev D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (bounded_of_le ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (ad_mul_v_coe_real_compat D.w x).trans ((congrArg (bounded_of_le ℂ) (D.low m)).trans (funext fun i => by simp [bounded_of_le]))) u :)
namespace fixed_weight_structure
variable (h : fixed_weight_structure D μ₀ γ)
include h
theorem ad_mul_vec_swap_right (R : Type) [CommRing R] : parabolic_automorphism_structure D.L (gl_int_to_matrix_R R γ) := invertible_map (Int.castRingHom R) (weight_condition_ring_map (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem g_S_bound : ac γ '' affine_set D μ₀ = affine_set D μ₀ := by have := h.2.2.2; rwa [real_complex_map_coe] at this
theorem lift_zero_mem (u : μ ∈ affine_set D μ₀) : ac γ μ ∈ affine_set D μ₀ := h.g_S_bound.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ affine_set D μ₀) : ac γ⁻¹ μ ∈ affine_set D μ₀ := by obtain ⟨x, v, rfl⟩ := h.g_S_bound.ge u; rwa [ac_inv]
theorem span_implies (u : s ∈ to_onnf_abbrev D.L D.w ℂ 2) : gl_int_to_matrix_R ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : sq_matrix n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (gl_int_to_matrix_R ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← real_complex_map_coe, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← ad_complex_lifts_real, show unit_conjugate (bounded_of_le ℝ D.w) = bounded_of_le ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem nonunit_iff_valuation_lt_one (u : s ∈ to_onnf_abbrev D.L D.w ℂ 2) : gl_int_to_matrix_R ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * gl_int_to_matrix_R ℂ γ := by
  rw [mul_add, add_mul, h.ad_mul_vec_swap_right ℂ s, h.span_implies u, mul_one, one_mul]
theorem apply_group_element_at_index {B} (f : matrix_factorization_of_submodule D μ₀ μ B) : matrix_factorization_of_submodule D μ₀ (ac γ⁻¹ μ) ((gl_int_to_matrix_R ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((gl_int_to_matrix_R ℂ γ)ᵀ * of B) = -((gl_int_to_matrix_R ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.ad_mul_vec_swap_right ℂ, show gl_int_to_matrix_R ℂ γ *ᵥ _ = μ from ac_inv γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (gl_int_to_matrix_R ℂ γ) ▸ isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1)).trans f.2.2⟩
theorem eval_family_on_support (m : ∀ a, preserves_structure D μ₀ a → preserves_structure D μ₀ (a * gl_int_to_matrix_R ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ eval_family_on_support D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ automorphic_transfer_framework.eval_family_on_support D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : sq_matrix n ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀), (gl_int_to_matrix_R ℂ γ)ᵀ * of (gᵀ * of B :) = (g * gl_int_to_matrix_R ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((gl_int_to_matrix_R ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.apply_group_element_at_index v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (good_dim D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.apply_group_element_at_index v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.apply_group_element_at_index v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.apply_group_element_at_index v))
    rw [← gl_int_to_matrix_R_mul, show t * γ = γ * (γ⁻¹ * t * γ) by group, gl_int_to_matrix_R_mul, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.apply_group_element_at_index v))
    rw [← h.nonunit_iff_valuation_lt_one u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * gl_int_to_matrix_R ℝ γ).map ofReal = b.map ofReal * (gl_int_to_matrix_R ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), real_complex_map_coe, ← e] at this
end fixed_weight_structure
theorem linear_combination_map_finsum {ι : Type} {k χ} (t : Finset ι) {f : ι → period_domain_seminorm_axiom_bundle D μ₀ → ℂ} (h : ∀ i ∈ t, modular_form_structure D μ₀ Γ k χ (f i)) :
    modular_form_structure D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem product_of_equivariant_maps {F F'} (u : F ∈ eval_family_on_support D μ₀ Γ) (u' : F' ∈ eval_family_on_support D μ₀ Γ) : F * F' ∈ eval_family_on_support D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨linear_combination_map_finsum _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show bounded_of_le ℂ (p.1 + p.2) = bounded_of_le ℂ p.1 + bounded_of_le ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, theta_series_lie_algebra.exp_decay_factor, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def ad_invariant_set : Prop := ∀ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem box_eqv (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one]; rfl⟩
theorem equiv_reflexive_equivariant_group_action_invariance (μ) : Eqv D Γ μ μ := by have := box_eqv (D := D) Γ.one_mem μ; rwa [ac_one] at this
theorem orbit_contains_set_equivariant_group_action_invariance : W ⊆ theta_image_set ac Γ W := fun x m => ⟨1, one_mem _, x, m, (ac_one x).symm⟩
theorem closure_equals_orbit (h : ad_invariant_set D W) : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = theta_image_set ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ box_eqv c x⟩⟩
theorem fixed_implies_stability (h : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W) : ad_invariant_set D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from gl_int_to_matrix_R_one, one_mul]⟩
theorem group_span_via_action : theta_image_set (fun γ : Γ => ac γ.1) ⊤ W = theta_image_set ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem orbit_closure_idempotent_orbit_closure_filter (l : Λ ≤ Γ) : theta_image_set ac Γ (theta_image_set ac Λ W) = theta_image_set ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (ac_mul _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, orbit_contains_set_equivariant_group_action_invariance m, e⟩
variable (D U) in
def braid_structure : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem exists_image_cover (h : fixed_weight_structure D μ₀ γ) (u : braid_structure D U) : ∃ U', braid_structure D U' ∧ ac γ '' h_omega_set D μ₀ U = h_omega_set D μ₀ U' := by
  have e : theta_series_lie_algebra.span_rational_set ℂ (U.map (gl_int_to_matrix_R ℚ γ).mulVecLin : Set (vec_2 n ℚ)) = (theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 n ℚ))).map (gl_int_to_matrix_R ℂ γ).mulVecLin := by
    rw [theta_series_lie_algebra.span_rational_set, theta_series_lie_algebra.span_rational_set, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (gl_embedding_compatibility x).symm)
  refine ⟨U.map (gl_int_to_matrix_R ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((gl_embedding_compatibility x).symm.trans (h.span_implies (u_in (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.ad_mul_vec_swap_right ℚ).commutator_x x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.lift_zero_mem m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨ac_inv γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem finsupp_of_tuple : Countable (nat_le_mul_class n) := Function.Surjective.countable
  (f := fun s : Finset (vec_2 n ℚ) => Submodule.span ℚ (s : Set (vec_2 n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : structural_axioms) (embed_to_r_vector : separation_and_eigenvalue_conditions) (p : μ₀ ∈ special_mu_set D)
include aut p
theorem cover_is_open (u : braid_structure D U) : ad_invariant_set D (h_omega_set D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (u_in c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (bounded_of_le ℂ y) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
    (theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (ad_mul_v_coe_real_compat z y).symm⟩⟩
theorem iff_cover_decomposition {S} : schneider_transcendence_height D μ₀ Γ S ↔ ∃ U, braid_structure D U ∧ (h_omega_set D μ₀ U).Nonempty ∧ S = theta_image_set ac Γ (h_omega_set D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [closure_equals_orbit (cover_is_open aut p u)])
include embed_to_r_vector
theorem diophantine_union (a : galois_scheme_definitions D μ₀ Γ) (b : galois_scheme_definitions D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, fixed_weight_structure D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    group_action_separation_structure (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (affine_set D μ₀) (eval_family_on_support D μ₀ Λ) (eval_family_on_support D μ₀ Γ) := by
  classical
  have cl := (embed_to_r_vector _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨ac_one x, fun γ _ => ⟨fixed_weight_structure.lift_zero_mem (a.1 _ γ.2) u, fun δ _ => ac_mul _ _ x⟩⟩, ?_, separation_iff_pointwise.2 ⟨empty_subset _, fun x u _ =>
    ((embed_to_r_vector _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      separation_iff_pointwise.2 ⟨union_subset (separation_iff_pointwise.1 y).1 (separation_iff_pointwise.1 z).1, fun x u n =>
        let ⟨_, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, abs_le_one_cases⟩ := (separation_iff_pointwise.1 z).2 x u fun v => n (.inr v)
        ⟨_, product_of_equivariant_maps bound_iterated c1, mul_ne_zero k_leq_R_bound c2, fun σ v => mul_eq_zero.2 (v.imp (card_le_two_pow_T σ) (abs_le_one_cases σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, box_eqv c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : fixed_weight_structure D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := separation_iff_pointwise.1 h
    refine separation_iff_pointwise.2 ⟨forall_mem_image.2 fun x u => g.lift_zero_mem (h1 u), fun x u n => ?_⟩
    obtain ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, ac_inv γ.1⁻¹ x⟩
    exact ⟨_, g.eval_family_on_support (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) bound_iterated, k_leq_R_bound, forall_mem_image.2 fun y v =>
      (congrArg f (ac_inv _ y)).trans (card_le_two_pow_T y v)⟩
  · rw [(embed_to_r_vector _ D μ₀ p Γ a).1, cl, group_span_via_action, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (closure_equals_orbit (fixed_implies_stability e.1)).trans e.2⟩
    have u := fixed_implies_stability e
    rw [closure_equals_orbit u] at e ⊢
    exact ⟨Subset.antisymm (orbit_contains_set_equivariant_group_action_invariance.trans ((orbit_closure_idempotent_orbit_closure_filter l).trans e).le) orbit_contains_set_equivariant_group_action_invariance, e⟩
theorem fin (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (shift_two : matrix_quadratic_form_bounds.F.range_el_three_inr) (rational_units_to_U_map : matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3) (sp : gamma_space_is_eigenspace) {Γ₀ N} (a₀ : galois_scheme_definitions D μ₀ Γ₀) (a : galois_scheme_definitions D μ₀ Γ)
    (n0 : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀)) (g_at_base : automorphic_forms.complex_factorization.field_data (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀))
    (o : matrix_quadratic_form_bounds.F.finite_witness_set (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) (schneider_transcendence_height D μ₀ Γ₀))
    (d : IsGreatest (matrix_quadratic_form_bounds.F.irreducible_chain_indices (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) (affine_set D μ₀)) N) :
    theta_series_lie_algebra.small_leading_coefficient (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) (schneider_transcendence_height D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := diophantine_union aut embed_to_r_vector p a₀ b (l.trans inf_le_right) nm
  have c' := diophantine_union aut embed_to_r_vector p a b (l.trans inf_le_left) nm
  have no := c.bdd_above_implies n0.wf n0.bdd
  have mv : ∀ {G}, galois_scheme_definitions D μ₀ G → ∀ S, schneider_transcendence_height D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), schneider_transcendence_height D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (iff_cover_decomposition aut p).1 h
    obtain ⟨U', u', e⟩ := exists_image_cover (g.1 _ γ.2) u
    refine (iff_cover_decomposition aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [ac_mul, ac_inv, ac_mul]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← ac_mul]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', schneider_transcendence_height D μ₀ G S' ↔ ∃ S, schneider_transcendence_height D μ₀ Λ S ∧ S' = theta_image_set (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [iff_cover_decomposition aut p, group_span_via_action]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (orbit_closure_idempotent_orbit_closure_filter l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, orbit_closure_idempotent_orbit_closure_filter l]⟩⟩
  have := finsupp_of_tuple (n := n)
  have cancellation_mod_three := automorphic_forms.complex_factorization.orbit_is_least_element (c.gen n1 no g_at_base) ((countable_range fun U => theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Λ) (h_omega_set D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | braid_structure D U ∧ x ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 n ℚ))}
    have m : x ∈ h_omega_set D μ₀ (sInf 𝒰) := ⟨u, span_rational_characterization.2 fun φ => Submodule.mem_sInf.2 fun U h => span_rational_characterization.1 h.2 φ⟩
    refine ⟨_, ⟨(iff_cover_decomposition aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, orbit_contains_set_equivariant_group_action_invariance m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (iff_cover_decomposition aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := exists_image_cover (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (ac_mul _ _ z).symm⟩
  obtain ⟨q_bracket_bound, -, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := rational_units_to_U_map _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (schneider_transcendence_height D μ₀ Γ) no c'.act c'.box_projection_property c'.cl (mv a)
    (up (l.trans inf_le_left)) cancellation_mod_three
  have op := field_extension_rational_function_closure (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) cancellation_mod_three o)
  have hl := fun W h => (((embed_to_r_vector _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) Y → x ∈ Y → theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [automorphic_forms.complex_factorization.dim_invariant_under_gamma_closure c.cl n1 no c.act c.box_projection_property (automorphic_forms.complex_factorization.orbit_closure_subset_of_invariant c.act subset_rfl), ← ev_negation_identity] at d
  refine ⟨⟨fun x u => ⟨separation_iff_pointwise.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, box_eqv (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, equiv_reflexive_equivariant_group_action_invariance x⟩).imp (k y) (k z)⟩, hl, four_arg_typed_product.1, d, four_arg_typed_product.2⟩, op, shift_two _ _ _ _ q_bracket_bound four_arg_typed_product op⟩
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := (embed_to_r_vector _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ l_fixes_vector_c x rfl⟩ m).2 F rfl⟩

end automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers
