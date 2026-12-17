import Proofs.nondegenerate_polynomial
import Proofs.nilpotent_theta_ideal
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace
namespace derivation_frame_existence.spectral_sl2_analytic
namespace analytic_diophantine_approximation
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {h : cone_polynomial_data S} {r : ℕ} {b : Fin r → S}

theorem sum_product_algebra_identity {u : S} (hu : h.D u = 0) : u = h.H u + h.D (h.D' (h.G u)) := by
  have c : Commute h.D (h.D * h.D' + h.D' * h.D) := by
    show h.D * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D
    rw [mul_add, add_mul, ← mul_assoc, h.sq, mul_assoc h.D', h.sq, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have g : h.D (h.G u) = h.G (h.D u) := LinearMap.congr_fun (h.comm _ c).2 u
  have e : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  rw [g, hu, map_zero, map_zero, add_zero] at e
  exact e.symm

theorem holds_operator_norm_indicator_properties (f : matrix_submodule_retraction h b) (j : Fin r) : h.H (b j) = b j := by
  simp only [f.2, orthonormal_iff_ite.1 f.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mk_word (f : matrix_submodule_retraction h b) (j : Fin r) : h.D (b j) = 0 := by rw [← holds_operator_norm_indicator_properties f j]; exact LinearMap.congr_fun h.d_h_eq_zero _

theorem D_orthogonal_to_basis (f : matrix_submodule_retraction h b) (i : Fin r) (u : S) : ⟪b i, h.D u⟫_ℂ = 0 := by
  rw [← holds_operator_norm_indicator_properties f i, h.weight_split_5, show h.H (h.D u) = 0 from LinearMap.congr_fun h.HD u, inner_zero_right]

theorem zero_section_properties (f : matrix_submodule_retraction h b) {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) (i : Fin r) : ⟪b i, x u⟫_ℂ = ∑ k, matrix_of_D_r_w b x i k * ⟪b k, u⟫_ℂ := by
  have e : ∀ v, x (h.D v) = h.D (x v) := fun v => (LinearMap.congr_fun c v).symm
  rw [congrArg x (sum_product_algebra_identity hu), map_add, e, inner_add_right, D_orthogonal_to_basis f, add_zero, f.2, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem orbit_set_is_closed {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) : h.D (x u) = 0 := by
  have e : h.D (x u) = x (h.D u) := LinearMap.congr_fun c u
  rw [e, hu, map_zero]

theorem hom (f : matrix_submodule_retraction h b) {A : Type} [CommRing A] [Algebra ℂ A] (m : A →ₐ[ℂ] Module.End ℂ S) (c : ∀ ξ, Commute h.D (m ξ)) :
    ∃ θ : A →+* Matrix (Fin r) (Fin r) ℂ, ∀ ξ, matrix_of_D_r_w b (m ξ) = θ ξ := by
  have ap : ∀ (x : Module.End ℂ S) i j, matrix_of_D_r_w b x i j = ⟪b i, x (b j)⟫_ℂ := fun _ _ _ => rfl
  refine ⟨⟨⟨⟨fun ξ => matrix_of_D_r_w b (m ξ), Matrix.ext fun i j => ?_⟩, fun ξ η => Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, fun ξ η => Matrix.ext fun i j => ?_⟩, fun _ => rfl⟩
  · rw [ap, map_one, Module.End.one_apply, orthonormal_iff_ite.1 f.1, Matrix.one_apply]
  · simp only [Matrix.mul_apply, map_mul, ap (m η), ap (m ξ * m η), Module.End.mul_apply]
    exact zero_section_properties f (c ξ) (orbit_set_is_closed (c η) (mk_word f j)) i
  · simp only [ap, map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.zero_apply]
  · simp only [ap, map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply]

theorem derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance (f : matrix_submodule_retraction h b) (y : Module.End ℂ S) : matrix_of_D_r_w b (h.D * y + y * h.D) = 0 := Matrix.ext fun i j => by
  show ⟪b i, h.D (y (b j)) + y (h.D (b j))⟫_ℂ = 0
  rw [mk_word f, map_zero, add_zero, D_orthogonal_to_basis f]

theorem algebraic_element_in_some_Kn (f : matrix_submodule_retraction h b) {x : Module.End ℂ S} (c : Commute h.D x) (h0 : matrix_of_D_r_w b x = 0) {u : S} (hu : h.D u = 0) : ∃ v, x u = h.D v := by
  have a : h.H (x u) = 0 := by
    rw [f.2]
    exact Finset.sum_eq_zero fun i _ => by simp only [zero_section_properties f c hu i, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul]
  have := sum_product_algebra_identity (orbit_set_is_closed c hu)
  rw [a, zero_add] at this
  exact ⟨_, this⟩
end analytic_diophantine_approximation

theorem main_implication_from_models_and_conditions : nonvanishing_conjecture → nondegenerate_implies_isolated_zero → ring_like_structure_on_relation → V_sum := by
  intro sh sum_is_type_fn cl n S _ _ M d r F h b d1 hF hD f
  have c : ∀ ξ, Commute h.D (M.m ξ) := fun ξ => by rw [hD]; exact (sh n S M F ξ).1.formal_derivative_coefficientwise
  obtain ⟨θ, hθ⟩ := analytic_diophantine_approximation.hom f M.m c
  obtain ⟨-, -, -, s1, s2⟩ := sh n S M F 0
  obtain ⟨main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := sum_is_type_fn n d F d1 hF.1
  have k : ∀ i, θ (pderiv i F) = 0 := fun i => by rw [← hθ, s1 i, ← hD, analytic_diophantine_approximation.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance f]
  refine ⟨fun ξ η => ?_, fun ξ hξ => ⟨?_, fun h0 => by_contra fun natural_transform_pullback_morphism => ?_, fun ht => ?_⟩⟩
  · rw [hθ, hθ]
    exact (Commute.all ξ η).map θ
  · rw [hθ]
    exact analytic_diophantine_approximation.nil_list θ k d1 (main_theorem_chain_3_main_implication_chains (main_theorem_chain_2_main_implication_chains.1 hF.2)) hξ
  · obtain ⟨u, u0, u1⟩ := cl n S M d F ξ d1 hF.1 hξ natural_transform_pullback_morphism
    rw [← hD] at u0 s2
    obtain ⟨v, ratio_le_sum_cross⟩ := analytic_diophantine_approximation.algebraic_element_in_some_Kn f (c ξ) h0 u0
    rw [ratio_le_sum_cross, s2] at u1
    exact zero_ne_one u1
  rw [hθ]
  exact analytic_diophantine_approximation.theta_eq_zero_on_span θ k ht
end derivation_frame_existence.spectral_sl2_analytic
