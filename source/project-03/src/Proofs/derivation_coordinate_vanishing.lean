module
public import Proofs.evaluation_linear_map
public import Proofs.frobenius_lifting_instances

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

private theorem localization_away_equality {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u w : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ w) :
    u = w :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem invertible_matrix_trivial_kernel {C ι : Type} [CommRing C] [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι C} (hN : IsUnit N.det) {w : ι → C} (h : N *ᵥ w = 0) : w = 0 := by
  have := congrArg (fun u => N⁻¹ *ᵥ u) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN] using this

private theorem two_is_unit_in_odd_char {C : Type} [CommRing C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]
    (hp2 : p ≠ 2) : IsUnit (2 : C) := by
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2
  have h : ((p : ℕ) : C) = 0 := CharP.cast_eq_zero C p
  rw [hm] at h
  push_cast at h
  have h1 : (2 : C) * ((m : C) + 1) = 1 := by linear_combination h
  exact ⟨⟨2, (m : C) + 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

variable {p : ℕ} [hp : Fact p.Prime] {k E Θ : Type} [Field k] [CharP k p] [Fintype E]
  [DecidableEq E] [Fintype Θ] {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮} {Λ : lambda_data 𝒮.Base E Θ 𝒮.dim}

private theorem frobenius_twist_vanishing (hH : derivation_transfer_property) (η : admissible_structure_admissible_structure_main_existence 𝒜 Λ) (hp2 : p ≠ 2)
    {P₀ : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : algebra_has_derivations η p P₀ P) {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A)
    (boolean_component_weight : ∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) (θ : Θ) (f : 𝒮.Frame)
    (I : Fin 𝒮.dim → E) (hunit : IsUnit (x (𝒮.red (Λ.t θ * 𝒮.jacobian f * Λ.D I))))
    (z : E → A) (hz : ∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R θ e e' c)) * v (Λ.t c) = 0)
    (l : rational_approximation_data 𝒮) {C : Type} [CommRing C] [CharP C p] (j : A →+* C) (α : 𝒜.Index)
    [CharP (𝒜.Loc α) p] (y : 𝒜.Loc α →+* C) (hy : ∀ w, y ((𝒜.loc α).coord w) = j (x w)) :
    j (∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p) = 0 := by
  have : CharP (𝒜.loc α).Total p := charP_of_injective_ringHom (𝒜.loc α).polynomial_dual_number_geometry.injective p
  have := (𝒜.loc α).formally_smooth_2
  simp only [map_mul, IsUnit.mul_iff] at hunit
  obtain ⟨⟨ht, -⟩, h_mem_ideal_3⟩ := hunit
  obtain ⟨δ₀, chosen_elem, ϖ, hδ₀, hF, hcol⟩ := hD.2 α
  obtain ⟨χ, hχ⟩ := hH p _ _ _ _ _ _ _ _ (𝒜.loc α).polynomial_dual_number_geometry (η.loc α).ℓ (η.loc α).sub_mem
  have fiber_sign_card_bound : ∀ i, ∃ V : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) (𝒜.loc α).poly_system_type,
      (∀ a, build_triple (𝒜.loc α) l (ϖ f i a) =
        ∑ b, (𝒜.loc α).polynomial_dual_number_geometry.base (V a b) ^ p * build_triple (𝒜.loc α) l (χ b)) ∧
      ∀ e e', 2 ^ 𝒮.dim * algebraMap _ (𝒜.loc α).poly_system_type (Λ.t θ) ^ 2 *
          ((η.loc α).η e ⬝ᵥ V *ᵥ (η.loc α).η e') =
        ∑ c, algebraMap _ _ (Λ.R θ e e' c) *
          ((𝒜.loc α).comm_ring_polynomial_derivative_structure f).part i (algebraMap _ _ (Λ.t c)) := by
    intro i
    obtain ⟨V, d, h₁, h₂, h₃, hrel⟩ := (η.loc α).frame_derivation_id f i
    refine ⟨V, fun a => ?_, hrel θ⟩
    obtain ⟨w, hw⟩ := descent_data_frobenius_lifting.almost_everywhere_diophantine_approximation p _ _ _ _ _ _ _ _ _ _ _ _ Unit (𝒜.loc α).polynomial_dual_number_geometry
      (𝒜.loc α).polynomial_dual_number_geometry (geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl _) (fun _ => 0)
      (fun _ => ((𝒜.loc α).comm_ring_polynomial_derivative_structure f).frobenius_part_power p (𝒜.loc α).polynomial_dual_number_geometry.base i)
      (fun _ a' => ∑ b, (𝒜.loc α).polynomial_dual_number_geometry.base (V a' b) ^ p • χ b) 0
      (((𝒜.loc α).comm_ring_polynomial_derivative_structure f).frobenius_part_power p (𝒜.loc α).polynomial_dual_number_geometry.base i) (ϖ f i) (fun _ => 1) 1
      (fun _ => hχ _ V d h₁ h₂ h₃) ((hF f).2 i).Le_refl (by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl])
      (fun _ => by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl]) a
    have hm : (geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl (𝒜.loc α).polynomial_dual_number_geometry).matrix = 1 := rfl
    simp only [hm, one_smul, Matrix.one_apply, ite_pow, one_pow, zero_pow hp.out.ne_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.univ_unique,
      Finset.sum_singleton, geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules] at hw
    rw [hw, additive_constant_substitution_determinant_identities, vanishes_on_special_element, add_zero, ← evaluation_linear_map_coeq, map_sum]
    simp only [map_smul, evaluation_linear_map_coeq, smul_eq_mul]
  choose V hV hrel using fiber_sign_card_bound
  obtain ⟨Δ, hΔ, h_lifting_property⟩ := descent_data_frobenius_lifting.lifting_property_formally_smooth_instance p 𝒮.Base (𝒜.loc α).poly_system_type C
    (y.comp (𝒜.loc α).polynomial_dual_number_geometry.base) 0 (fun t => j (v t) ^ p)
    ⟨fun a b => by simp [add_pow_char], fun a b => by
      simp only [RingHom.comp_apply, (𝒜.loc α).base_eq_coord, hy, boolean_component_weight, map_add, map_mul,
        add_pow_char, mul_pow]⟩
  have h_frame_nonvanishing_2 := (descent_data_frobenius_lifting.frobenius_splitting_identities_instance p _ _ _ _ _ ((𝒜.loc α).comm_ring_polynomial_derivative_structure f) (𝒜.loc α).polynomial_dual_number_geometry.base δ₀
    hδ₀).2.2.2.2 C y 0 Δ hΔ
  have h_extra_hypothesis_4 : ∀ c, ∑ i, j (v (𝒮.frame f i)) ^ p *
      y ((𝒜.loc α).polynomial_dual_number_geometry.base (((𝒜.loc α).comm_ring_polynomial_derivative_structure f).part i (algebraMap _ _ (Λ.t c)))) ^ p =
      j (x (𝒮.red (𝒮.jacobian f))) ^ p * j (v (Λ.t c)) ^ p := fun c => by
    have h := h_frame_nonvanishing_2 (algebraMap _ _ (Λ.t c))
    simp only [zero_mul, zero_add, h_lifting_property, kaehler_derivation_splitting.frobenius_part_power, map_pow,
      (𝒜.loc α).base_eq_coord, hy] at h
    exact h.symm
  obtain ⟨Y, hY⟩ : ∃ Y : E → Fin 𝒮.dim → C,
      ∀ e b, Y e b = y ((𝒜.loc α).polynomial_dual_number_geometry.base ((η.loc α).η e b)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : 𝒮.Coord → E → Fin 𝒮.dim → C,
      ∀ i e b, T i e b = ∑ a, Y e a * y ((𝒜.loc α).polynomial_dual_number_geometry.base (V i a b)) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 𝒮.dim → C,
      ∀ b, κ b = ∑ e, ∑ i, j (z e) * j (v (𝒮.frame f i)) * T i e b := ⟨_, fun _ => rfl⟩
  have key : ∀ e i, j (x (P l f e i)) = ∑ b, T i e b ^ p * y (build_triple (𝒜.loc α) l (χ b)) := by
    intro e i
    have h := (hcol l f e).2 i
    simp only at h
    rw [← hy, h, weighted_determinant_sum, map_sum]
    simp only [hV, hT, hY, map_mul, map_pow, map_sum, sum_pow_char, mul_pow, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hG : j (∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p) =
      ∑ b, y (build_triple (𝒜.loc α) l (χ b)) * κ b ^ p := by
    simp only [map_sum, map_mul, map_pow, key, hκ, sum_pow_char, mul_pow, Finset.mul_sum,
      Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hswap : ∀ e', ∑ b, Y e' b * κ b =
      ∑ e, ∑ i, j (z e) * j (v (𝒮.frame f i)) * ∑ b, T i e b * Y e' b := fun e' => by
    simp only [hκ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have psi_single_dot_v_eq_psi_v : ∀ i e e', ∑ b, T i e b * Y e' b =
      y ((𝒜.loc α).polynomial_dual_number_geometry.base ((η.loc α).η e ⬝ᵥ V i *ᵥ (η.loc α).η e')) := fun i e e' => by
    simp only [hT, hY, dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_dim_bound_2 : ∀ i e e', 2 ^ 𝒮.dim * j (x (𝒮.red (Λ.t θ))) ^ 2 *
      y ((𝒜.loc α).polynomial_dual_number_geometry.base ((η.loc α).η e ⬝ᵥ V i *ᵥ (η.loc α).η e')) =
      ∑ c, j (x (𝒮.red (Λ.R θ e e' c))) *
        y ((𝒜.loc α).polynomial_dual_number_geometry.base (((𝒜.loc α).comm_ring_polynomial_derivative_structure f).part i (algebraMap _ _ (Λ.t c)))) :=
    fun i e e' => by
      have h := congrArg (y.comp (𝒜.loc α).polynomial_dual_number_geometry.base) (hrel i e e')
      simpa only [RingHom.comp_apply, map_mul, map_pow, map_ofNat, map_sum,
        (𝒜.loc α).base_eq_coord, hy] using h
  have hQ : ∀ e', (∑ b, Y e' b * κ b) ^ p = 0 := fun e' => by
    have hU : IsUnit ((2 ^ 𝒮.dim * j (x (𝒮.red (Λ.t θ))) ^ 2) ^ p) :=
      (((two_is_unit_in_odd_char hp2).pow _).mul ((ht.map j).pow 2)).pow p
    refine hU.mul_right_eq_zero.1 ?_
    have h1 : 2 ^ 𝒮.dim * j (x (𝒮.red (Λ.t θ))) ^ 2 * ∑ b, Y e' b * κ b =
        ∑ e, ∑ i, j (z e) * j (v (𝒮.frame f i)) * ∑ c, j (x (𝒮.red (Λ.R θ e e' c))) *
          y ((𝒜.loc α).polynomial_dual_number_geometry.base (((𝒜.loc α).comm_ring_polynomial_derivative_structure f).part i
            (algebraMap _ _ (Λ.t c)))) := by
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h_dim_bound_2, ← psi_single_dot_v_eq_psi_v]
      ring
    have h2 : j (∑ e, z e * ∑ c, x (𝒮.red (Λ.R θ e e' c)) * v (Λ.t c)) = 0 := by
      rw [hz, map_zero]
    rw [← mul_pow, h1]
    calc _ = ∑ e, j (z e) ^ p * ∑ c, j (x (𝒮.red (Λ.R θ e e' c))) ^ p *
          ∑ i, j (v (𝒮.frame f i)) ^ p * y ((𝒜.loc α).polynomial_dual_number_geometry.base
            (((𝒜.loc α).comm_ring_polynomial_derivative_structure f).part i (algebraMap _ _ (Λ.t c)))) ^ p := by
          simp only [sum_pow_char, mul_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = j (x (𝒮.red (𝒮.jacobian f))) ^ p *
          j (∑ e, z e * ∑ c, x (𝒮.red (Λ.R θ e e' c)) * v (Λ.t c)) ^ p := by
          simp only [h_extra_hypothesis_4, map_sum, map_mul, sum_pow_char, mul_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h2, zero_pow hp.out.ne_zero, mul_zero]
  have det_bound_divisibility : IsUnit (Matrix.of fun (i : Fin 𝒮.dim) b => Y (I i) b ^ p).det := by
    have h : (Matrix.of fun (i : Fin 𝒮.dim) b => Y (I i) b ^ p) =
        ((frobenius C p).comp (y.comp (𝒜.loc α).polynomial_dual_number_geometry.base)).mapMatrix
          (Matrix.of fun i => (η.loc α).η (I i)) := by
      ext i b
      simp [hY, frobenius_def]
    rw [h, ← RingHom.map_det, (η.loc α).det_eq]
    simpa only [RingHom.comp_apply, (𝒜.loc α).base_eq_coord, hy, frobenius_def] using
      (h_mem_ideal_3.map j).pow p
  have h_nonneg_expression : (fun b => κ b ^ p) = 0 := invertible_matrix_trivial_kernel det_bound_divisibility <| funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hQ (I i), sum_pow_char]
    simp only [mul_pow]
  rw [hG]
  exact Finset.sum_eq_zero fun b _ => by rw [congrFun h_nonneg_expression b, Pi.zero_apply, mul_zero]

public theorem derivation_implies_coordinate_property_admissible_structure_main_existence_3 : derivation_implies_coordinate_property_admissible_structure_main_existence_2 := by
  intro hH p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η hp2 P₀ P hD A _ x v ⟨s, hs, hc⟩ boolean_component_weight θ f I hunit z hz l
  refine localization_away_equality hs fun c hcs => ?_
  rw [map_zero]
  obtain ⟨α, y, hy⟩ := hc c hcs
  rcases subsingleton_or_nontrivial (Localization.Away c) with hC | hC
  · exact Subsingleton.elim _ _
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc α) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero (Fact.out :
    p.Prime)).2 <| by rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  exact frobenius_twist_vanishing hH η hp2 hD x v boolean_component_weight θ f I hunit z hz l (algebraMap A _) α y hy

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
